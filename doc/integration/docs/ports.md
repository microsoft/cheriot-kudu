# Top-level ports

All ports of **kudu_top**
([rtl/kudu_top.sv](https://github.com/microsoft/cheriot-kudu/blob/main/rtl/kudu_top.sv)).
**MemW** is 65 when the CHERIoT define is set and 32 otherwise (see
[Configuration](config.md#top-level-parameters)).

## Clock, reset and static inputs

| Port | Dir | Width | Description |
|---|---|---|---|
| **clk_i** | in | 1 | Core clock. Every port is synchronous to its rising edge. |
| **rst_ni** | in | 1 | Active-low asynchronous reset. Release it synchronously to clk_i. |
| **cheri_pmode_i** | in | 1 | 1 = CHERIoT mode, 0 = RV32 mode. Ignored when CHERIoTEn = 0. Normally static; software can switch it at run time (see [Switching cheri_pmode_i at run time](clock-reset.md#pmode-switch)). |
| **hart_id_i** | in | 32 | Value of the mhartid CSR. Static. |
| **boot_addr_i** | in | 32 | First fetch at {boot_addr_i[31:8], 0x80}; reset value of mtvec. Static. |

See [Clock, reset and static inputs](clock-reset.md).

## Instruction fetch interface

| Port | Dir | Width | Description |
|---|---|---|---|
| **instr_req_o** | out | 1 | Fetch request. Held, with a stable address, until granted. |
| **instr_gnt_i** | in | 1 | Request accepted in this cycle. |
| **instr_addr_o** | out | 32 | Fetch address, 8-byte aligned. |
| **instr_rvalid_i** | in | 1 | Response valid: instr_rdata_i and instr_err_i are valid. |
| **instr_rdata_i** | in | 64 | Two instruction words; [31:0] is the word at the lower address. |
| **instr_err_i** | in | 1 | Bus error for this response. Must be 0 when instr_rvalid_i is 0. |

See [Instruction fetch interface](interfaces/fetch.md).

## Data interface

| Port | Dir | Width | Description |
|---|---|---|---|
| **data_req_o** | out | 1 | Data request. Held, with stable attributes, until granted. |
| **data_gnt_i** | in | 1 | Request accepted in this cycle. |
| **data_we_o** | out | 1 | 1 = write, 0 = read. |
| **data_addr_o** | out | 32 | Word-aligned address. |
| **data_be_o** | out | 4 | Byte enables, for reads and writes. |
| **data_is_cap_o** | out | 1 | Capability access: 8-byte aligned, 65-bit data. CHERIoT builds only. |
| **data_amo_flag_o** | out | 4 | Atomic access type: bit 0 LR, bit 1 SC, bit 2 AMO read, bit 3 AMO write. |
| **data_wdata_o** | out | MemW | Write data, rotated to the byte lanes. [64] is the tag. |
| **data_rvalid_i** | in | 1 | Response valid. |
| **data_rdata_i** | in | MemW | Read data (full word; the core extracts bytes). [64] is the tag. |
| **data_err_i** | in | 1 | Bus error for this response. Must be 0 when data_rvalid_i is 0. |
| **data_sc_fail_i** | in | 1 | SC response: 1 = the store was not performed. Must be 0 when data_rvalid_i is 0. |

See [Data interface](interfaces/data.md).

## Revocation map interface

| Port | Dir | Width | Description |
|---|---|---|---|
| **tsmap_cs_o** | out | 1 | Read enable. |
| **tsmap_addr_o** | out | 16 | 32-bit word index into the revocation map. |
| **tsmap_rdata_i** | in | 32 | Map word, sampled one cycle after tsmap_cs_o. |

The outputs are tied to 0 when CHERIoTEn = 0; tie tsmap_rdata_i to 0 in
that case. See [Revocation map interface](interfaces/tsmap.md).

## Status output

| Port | Dir | Width | Description |
|---|---|---|---|
| **cheri_fatal_err_o** | out | 1 | Sticky until reset. Set when, in CHERIoT mode, a trap is taken while MTCC (the trap vector capability) is not a valid executable target. |

cheri_fatal_err_o
([rtl/cs_registers.sv](https://github.com/microsoft/cheriot-kudu/blob/main/rtl/cs_registers.sv),
search for cheri_fatal_err_q) flags a core that cannot take traps any more:
MTCC is untagged, sealed, out of bounds, or lacks the EX, LD or MC
permission, so every trap faults again. The core then loops; only a reset or
a debug request gets it out. Use the output to trigger a watchdog reset or to
log the event. It is informational: other dead loops, such as an MTCC whose
address is just below its top, are not detected.

## Interrupts and debug

| Port | Dir | Width | Description |
|---|---|---|---|
| **irq_software_i** | in | 1 | Machine software interrupt (mip.MSIP, mcause 3). Level. |
| **irq_timer_i** | in | 1 | Machine timer interrupt (mip.MTIP, mcause 7). Level. |
| **irq_external_i** | in | 1 | Machine external interrupt (mip.MEIP, mcause 11). Level. |
| **irq_fast_i** | in | 15 | Fast interrupts: bit i is mip/mie bit 16+i, mcause 16+i. Level. |
| **debug_req_i** | in | 1 | Debug halt request. Level. |

See [Interrupts and debug](irq-debug.md).

## Ports that do not exist

Integrators coming from Ibex-style cores should note that kudu_top has:

- no core-sleep or WFI output (WFI only stalls the core internally), and no
  clock-gating enable;
- no fetch-enable input: the core starts fetching as soon as reset is
  released;
- no NMI input;
- no PMP: there is no PMP error path on either bus;
- no scan or test-mode ports.
