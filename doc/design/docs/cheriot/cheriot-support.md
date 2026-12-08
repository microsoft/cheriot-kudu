# CHERIoT support

This page describes how the Kudu core implements CHERIoT capability
functionality. The core executes both:

- RV32 integer instructions, and
- CHERIoT capability instructions.

Setting the [**cheri_pmode_i**](../config/static-inputs.md#cheri_pmode_i) input to 0 disables all CHERIoT
behaviour and gives a backward-compatible RV32 core.

In CHERIoT mode the integer base is RV32E, as the CHERIoT specification
requires: misa.E is set and misa.I is clear, and an instruction that reads or
writes x16 to x31 is illegal (ir_decoder.sv, illegal_reg_cheri). In RV32
mode all 32 registers are available and misa.I is set.

## Capability representation

Capabilities stored in the register file use a compressed format
(**reg_cap_t**). Execution units operate on **expanded capabilities**
(**op_cap_t** and **full_cap_t**).

Capability processing follows three steps:

```mermaid
flowchart LR
  E[expand] --> O[operate] --> C["compress<br/>(mostly truncating MSBs)"]
```

Expansion happens when a capability is read from the register file and when
resolved operands are passed to the EX pipelines. Compression happens when
the result is written back to the register file.

## Capability pipeline behaviour

Many CHERIoT instructions behave like integer instructions and execute in a
single ALU stage. Some need multiple cycles.

| Instruction type | Pipeline |
|---|---|
| Simple capability operations (CIncAddr, CSetAddr, CAndPerm, CGet*, ...) | ALU pipelines |
| CSetBounds* | MULT pipeline (two cycles) |
| CJALR | Branch unit (target check at issue) and MULT pipeline (link capability and PCC update) |
| CLC / CSC, CSpecialRW | LS pipeline |

## Capability forwarding

Forwarded capability values use the **partially expanded representation**
(**op_cap_t**). This lets capability checks and arithmetic proceed without
repeated expansion.

## Capability load filtering

Capability loads need additional processing:

1. Load the capability data.
2. Validate the tag.
3. Check revocation status using the TSMAP.
4. Update the register file.

Because the revocation check finishes after the load writes the register
file, the issuer keeps a separate reservation for capability-load
destination registers, in addition to the normal register reservation.
Later instructions that read or write such a register wait until its
revocation check is done.

## TSMAP interaction

The revocation map (TSMAP) has one bit per 8 bytes of heap. The check
(cheri_trvk_stage) starts when a tagged capability load commits, and takes
three cycles:

1. Compute the capability's **base** address and its TSMAP bit:
   (base − HeapBase) >> 3.
2. Read the TSMAP word through the dedicated TSMAP port.
3. If the bit is set, clear the tag of the destination register.

The tag is cleared in the register file and in any forwarded copy. No
exception is raised. Capabilities whose base is outside the TSMAP range
(**TSMapSize**), and sealing capabilities, are not checked. Before entering a
special case, the issuer waits for outstanding checks to finish.

Revocation checking (temporal safety) can be switched off at run time with
the **tsafe_en** bit of the [cpu_ctrl CSR](../config/cpu-ctrl.md).

## Capability exceptions

CHERIoT instructions may raise exceptions for:

- tag violations (untagged capability),
- seal violations,
- permission violations,
- bounds violations, and
- access-system-registers (ASR) violations, for CSR/SCR access or MRET
  without the SR permission in PCC.

PCC (fetch) and CJALR faults are raised at issue. Load/store and CSR faults
are raised by the LS pipeline at commit. A revoked capability does not cause
an exception: its tag is simply cleared.

## Special CHERIoT instructions

Some instructions and events modify system capability state (PCC, MEPCC):

- Taking exceptions or interrupts, and MRET, are
  [special cases](../backend/issuer.md#special-cases). The issuer drains the
  pipeline before handling them.
- CJALR is **not** a special case, but it is single-issued in CHERIoT mode
  (the instruction after it is not issued in the same cycle).

## Security guarantees

CHERIoT capability enforcement ensures:

- spatial memory safety,
- controlled propagation of authority, and
- protection against pointer corruption.

Kudu maintains these guarantees while allowing dual-issue execution.
