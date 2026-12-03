# Load/store pipeline

The load/store (LS) pipeline (ls_pipeline) executes every instruction that
reaches memory or the CSR file:

- loads and stores, including the capability loads and stores CLC and CSC;
- LR and SC, and the memory accesses of AMOs (sequenced by the complex unit);
- CSR instructions and CSpecialRW (SCR accesses).

It is the only execution pipeline that can report an exception after issue,
and it accepts at most one instruction per cycle (from either IR slot).

## Structure

```mermaid
flowchart LR
  ISS[Issuer] -->|IR slot A or B| DEC[EX1<br/>decode and<br/>address generation]
  CX[Complex unit<br/>AMO] --> DEC
  DEC --> IF[lsu_if<br/>request staging]
  IF --> LSU[load_store_unit]
  LSU <-->|data bus| MEM[(Data memory)]
  LSU <-->|CSR port| CSR[(CSR file)]
  LSU --> WB[wb_fifo]
  WB --> CMT[Committer]
  WAW[waw_fifo] -.->|wrsv| CMT
  DC[dcache] -.->|snoops requests and responses| LSU
  DC -.->|forwarding| ISS
  CMT -.->|committed capability loads| TRVK[cheri_trvk_stage]
  TRVK <-->|TSMAP port| TS[(TSMAP)]
  TRVK -.->|clear tag| RF[(Register file)]
```

| Component | Function |
|---|---|
| [EX1 decode](#ex1-decode-and-address-generation) | Builds the request (address, data, type, CHERIoT context) for the selected instruction |
| [lsu_if](#lsu_if-request-staging) | Delays normal requests by one stage for the CHERIoT checks; sends early loads and CSR accesses straight through |
| [load_store_unit](#load_store_unit) | Drives the data bus and the CSR port; aligns data; runs the response-side checks; builds the result and error |
| [wb_fifo](#wb_fifo) | Holds results until the committer accepts them |
| [waw_fifo](#waw_fifo) | Tracks, per LS instruction, whether it still owns its destination-register reservation |
| [dcache](#dcache) | Optional (**DCacheEn**) 4-word cache used only to forward load data early |
| [cheri_trvk_stage](#cheri_trvk_stage) | CHERIoT only (**LoadFiltEn**): revocation check on committed capability loads |

## Request timing

Times assume a zero-wait-state memory (grant in the request cycle, response
the next cycle).

| Request type | Bus or CSR request | Response, to wb_fifo and commit | CHERIoT checks |
|---|---|---|---|
| Normal load or store | EX2 | WB (one cycle after EX2) | Before the request (EX2), repeated on the response |
| Early load | EX1 | EX2 | On the response only |
| CSR or SCR access | EX1 (to load_store_unit) | Next cycle: the CSR is read and written, and the result returned | Not applicable; CSR permission checks on the response |

The wb_fifo is write-through, so a response can be committed in the cycle it
arrives.

## EX1: decode and address generation

In the issue cycle the pipeline selects IR slot A or B (**sel_ira**) and
builds an lsu_req_info record:

- **Address**: rs1 + the 12-bit I- or S-type immediate. LR and SC use rs1
  without an offset.
- **Access type**: is_load, is_cap (CLC/CSC), data_type (byte, halfword,
  word), sign extension, amo_flag (LR, SC, AMO read, AMO write).
- **Store data**: rs2, or the memory format of the capability for CSC.
- **CHERIoT context**: the authorising capability cs1, the tag and permissions
  of cs2 (for the store-local check), the PCC with the instruction's PC, and the
  load-permission masks applied to a loaded capability (clrperm, from cs1's
  LG, LM and MC permissions).
- **Early load**: set when **EarlyLoad** = 1 and the instruction is a plain
  load (not LR) to the early-load region (currently 0x80xx_xxxx).
- **cache_ok**: set for addresses in the dcache region (currently 0x80xx_xxxx),
  except for LR and SC.
- **mie**: mstatus.MIE at issue time.

A request from the complex unit (AMO) takes priority and replaces the decoded
instruction. CSR instructions are marked as "early" so that lsu_if passes them
straight through; the CSR access itself happens on the response side.

The address-region decoders can be replaced by defining
KUDU_CUSTOM_ADDR_DECODE and supplying kudu_custom_addr_decode.sv.

## lsu_if: request staging

lsu_if decides when each request reaches load_store_unit. It has two
registers:

- **req_dly** adds one stage (EX1 to EX2) to normal requests. The CHERIoT
  load/store check runs on this register, so a failing request never reaches
  the bus. For CSC, a store-local violation clears the tag of the stored data
  instead of faulting.
- **req_hold** keeps a request stable while it waits for load_store_unit to
  accept it.

| State | Meaning | Accepts a new instruction |
|---|---|---|
| IDLE | Nothing pending | Yes. An early request goes to load_store_unit in the same cycle; a normal one moves to DLY1. |
| DLY1 | A normal request is in req_dly and is sent this cycle | Yes, back to back. A new request always takes the delayed path here, even an early load. |
| DLY0_WGNT | An early request was not accepted; it waits in req_hold | No |
| DLY1_WGNT | A delayed request was not accepted; it waits in req_hold | No |

An early load is therefore issued early only when lsu_if is idle. While lsu_if
is in either WGNT state the LS pipeline is not ready and the issuer cannot
issue to it.

## load_store_unit

Derived from the Ibex LSU, extended for capabilities, CSR accesses and
atomics.

### Data bus

- One outstanding access at a time. A new request can go out in the same
  cycle as the previous response, so a zero-wait-state memory sustains one
  access per cycle.
- The address on the bus is always word aligned; data_be selects the bytes.
  In CHERIoT builds the data path is 65 bits wide, so a capability (64 bits
  plus tag) moves in a single access, flagged by data_is_cap.
- data_amo_flag tells the memory which accesses are LR, SC, AMO read or AMO
  write. SC success or failure comes back on data_sc_fail and is returned as
  rd = 0 or 1.
- Requests are accepted only when the wb_fifo has room for two more entries
  (one may already be in flight) and no error is pending.

### Misaligned accesses

Integer word or halfword accesses that cross a word boundary are split into
two word accesses. The second is issued after the first response. The two
halves of a load are merged and sign- or zero-extended. Misaligned accesses
are not atomic, and the reported mtval is the address of the failing part.
Capability accesses, LR, SC and AMOs must be naturally aligned (see
[Errors](#errors)).

### CHERIoT checks

check_ls_err runs before the request for normal accesses (in lsu_if) and
again on the response for every access; the two results are combined. For
early loads only the response-side check applies, so the memory has already
been read when a violation is found.

| Check | Applies to |
|---|---|
| Tag | All accesses: cs1 must be tagged |
| Seal | All accesses: cs1 must be unsealed |
| Permission | LD for loads, SD for stores (both for AMOs); MC for CSC of a tagged capability |
| Bounds | Address to address + size must lie in [base, top). CLC/CSC check 8 bytes. |
| Alignment | CLC/CSC need 8-byte alignment; LR/SC/AMO need 4-byte alignment |
| Store local | CSC of a non-global capability through cs1 without SL: tag cleared, no exception |

The checks are skipped in RV32 mode (cheri_pmode = 0) and in debug mode,
except the LR/SC/AMO alignment check, which always applies. A loaded
capability has its permissions reduced by clrperm, and its tag cleared if
cs1 lacks MC.

### CSR and SCR accesses

A CSR instruction drives the CSR port in the cycle after load_store_unit
accepts it: csr_op_en writes the CSR, and the old value is returned as the
result. Because only the LS pipeline can fault after issue, and it stops
issuing after an error, a CSR write here never follows a faulting older
instruction. Reads of mstatus return the MIE value captured at issue.
Accesses to mstatus, mie and cpu_ctrl are additionally serialised by the
issuer (see [Special cases](issuer.md#special-cases)).

In CHERIoT mode the access needs the ASR permission in PCC, except for
read-only accesses to the counter CSRs, and except in debug mode. SCR accesses
(CSpecialRW) always need ASR.

In CHERIoT mode every completed store, including CSC but not a failed SC,
also reports its address to the stack high-water-mark logic (csr_lsu_wr_req).

### Errors

| Condition | mcause | mtval |
|---|---|---|
| Misaligned CLC/CSC/LR/SC/AMO, with no other CHERIoT violation | Load or store address misaligned | Access address |
| CHERIoT violation | CHERI fault | rs1 index and the violation code (priority: tag, seal, permission, bounds) |
| Bus error (data_err) | Load or store access fault | Address of the failing access |
| Nonexistent CSR | Illegal instruction | 0 in CHERIoT mode, the instruction otherwise |
| CSR or SCR access without ASR | CHERI fault | ASR violation code; the SCR number for SCR accesses |

AMO accesses report store causes. A failing request never reaches the bus;
its error response is generated one cycle later.

## wb_fifo

A 4-entry write-through FIFO between load_store_unit and the committer. It
decouples the bus response from commit back-pressure. load_store_unit sees it
as ready only while at least two entries are free.

After a response with an error the pipeline stops sending requests to
load_store_unit until the error has been committed and the pipeline flushed.
This keeps every younger LS instruction (including CSR writes) from taking
effect.

## waw_fifo

An 8-entry FIFO with one record per issued LS instruction: its rd and a
reservation bit. When the issuer issues a younger instruction that writes the
same register (a WAW, see [WAW](issuer.md#waw-write-after-write)), the bit is
cleared. At commit, the bit becomes the wrsv flag: the register's issue-side
reservation is released only if no younger writer is pending. AMO accesses
from the complex unit do not write this FIFO; they are serialised, so this is
harmless.

## dcache

An optional (**DCacheEn**) inline cache that lets a dependent instruction get
load data before the load commits. The LS pipeline otherwise does not forward,
so without a hit a dependent instruction waits for the register-file write.

| Property | Value |
|---|---|
| Organisation | 4 fully-associative lines of one 32-bit word; tag = address[31:2] |
| Cached | Integer accesses to the dcache region (cache_ok), not LR/SC or capabilities |
| Write policy | Write-through; aligned full-word stores allocate, partial-word stores update a hit line only |
| Replacement | Pseudo-random (two small LFSRs) |
| Run-time enable | cpu_ctrl.dcache_en; clearing it invalidates all lines ([cpu_ctrl CSR](../config/cpu-ctrl.md)) |

**Hit.** An aligned integer load to a cache_ok address that matches a valid
line, or that matches an aligned full-word store still in flight
(store-to-load bypass). It is not a hit while an outstanding capability,
misaligned or SC access might still invalidate the line.

**Forwarding.** The dcache does not stop the memory access; the register file
is still written from the memory response. On a hit it presents the extended
load data as a forwarding source from the cycle after the request is
accepted, until the next LS request. A small 4-entry WAW tracker cancels the
forwarding if a younger writer to the same register has been issued.

**Update.** Lines are allocated or updated when a response returns without
error. A line is invalidated by an error response to it, a capability access
overlapping it, an access to it that is not cache_ok, or an SC to it. Any
misaligned access invalidates all lines.

## cheri_trvk_stage

Present when **CHERIoTEn** and **LoadFiltEn** are set. When a tagged,
error-free capability load commits with cpu_ctrl.tsafe_en set, the stage
checks the loaded capability against the revocation map:

1. Register the capability.
2. Compute the TSMAP word and bit from (base − HeapBase) >> 3 and read the
   TSMAP word.
3. If the bit is set, clear the tag of the destination register (trvk_clrtag).

Capabilities outside the TSMAP range (**TSMapSize**) and sealing capabilities
are not checked. The issuer holds a reservation on the destination register
of each capability load until the check finishes, and waits for outstanding
checks (trvk_outstanding) before a special case. See
[TSMAP interaction](../cheriot/cheriot-support.md#tsmap-interaction).

## Atomic accesses

- **LR/SC** are normal LS instructions. They use the delayed path, are never
  cached, and carry their LR/SC flag to the memory, which keeps the
  reservation.
- **AMOs** are special cases handled by the complex unit after the pipeline has
  drained. The unit issues a read through the LS pipeline. When the read
  commits, the unit computes the new value and issues a write. The write
  returns the saved read value to rd, so rd is written only if both accesses
  succeed. A read error ends the AMO.
