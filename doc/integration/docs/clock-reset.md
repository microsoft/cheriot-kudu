# Clock, reset and static inputs

## Clock

The core has one clock, **clk_i**. Every port is synchronous to its rising
edge, and the core has no internal clock gating, no clock-enable input and
no clock-domain crossings. Connect buses and interrupt sources in other clock
domains through synchronisers or asynchronous bridges outside the core.

## Reset

**rst_ni** is an active-low reset. Every flip-flop in the core is reset
asynchronously by it.

- Assert rst_ni asynchronously if needed, but release it synchronously to
  clk_i. The core does not contain a reset synchroniser; provide one in the
  SoC.
- While rst_ni is low, all outputs are inactive: instr_req_o, data_req_o and
  tsmap_cs_o are 0, and cheri_fatal_err_o is cleared.
- The first fetch request can come in the first cycle after reset release;
  there is no fetch-enable input. Make sure the boot memory answers by then,
  or hold the core in reset until it does.
- After reset, every general-purpose register is 0 (NULL). In a CHERIoT
  build, PCC, MTCC and MEPCC hold the executable root capability, MTDC the
  memory root and MScratchC the sealing root
  ([rtl/cs_registers.sv](https://github.com/microsoft/cheriot-kudu/blob/main/rtl/cs_registers.sv),
  the *_RESET_VAL constants). Boot code derives all other capabilities from
  these.

## Static inputs

**cheri_pmode_i**, **boot_addr_i** and **hart_id_i** configure the core.
They are not sampled into configuration registers. Tie boot_addr_i and
hart_id_i off, or change them only while rst_ni is low. cheri_pmode_i is
normally tied off too, but software can also switch it at run time with
the protocol in [Switching cheri_pmode_i at run time](#pmode-switch).
Their behaviour is described in the design document,
[Static inputs](https://microsoft.github.io/cheriot-kudu/design/config/static-inputs/).

| Input | Integration rule |
|---|---|
| **boot_addr_i** | The first fetch is at {boot_addr_i[31:8], 0x80}, and mtvec resets to {boot_addr_i[31:2], 2'b00}. Bits [7:0] do not affect the reset PC. Place the boot code at offset 0x80 of a 256-byte-aligned block. |
| **hart_id_i** | Only read back through mhartid. Tie it to a unique constant per core. |
| **cheri_pmode_i** | 1 for a CHERIoT system, 0 to run plain RV32 software on a CHERIoT build. Has no effect when CHERIoTEn = 0. Tie it off, or switch it at run time as described below. |

### Switching cheri_pmode_i at run time { #pmode-switch }

cheri_pmode_i can be changed while the core runs. The usual use is a
system that boots in RV32 mode and switches to CHERIoT mode once: RV32
boot or initialisation code runs first with cheri_pmode_i = 0, then
switches to 1 and starts the CHERIoT software. Switching back from CHERIoT
to RV32 mode also works, but is rarely needed (see the security note
below).

The core does not synchronise a change of cheri_pmode_i with its pipeline:
an instruction that is already fetched or decoded sees the new mode from
the cycle in which the input changes. A switch is therefore a protocol
between the SoC hardware and the software.

**Hardware**

- Drive cheri_pmode_i from a flip-flop clocked by clk_i, set by a store
  over the data bus (a control register in the SoC). Reset it to the mode
  the boot code is written for, normally 0.
- Change cheri_pmode_i no earlier than the cycle after the response
  (data_rvalid_i) of the store that requests the switch. The LS pipeline
  still checks the store when its response returns; if the mode changes
  earlier, the store can be checked under the new mode and trap. The
  testbench register at 0x8380_0180 (+PMODE=2) captures the write with the
  response and changes its output one cycle later.
- cheri_pmode_i is then an ordinary single-cycle path: it reaches the
  decoders, CSRs and LS pipeline through combinational logic. Remove its
  false path from **syn/kudu_false_path.sdc**.
- **Security.** RV32 mode applies no capability checks, so whoever can
  clear cheri_pmode_i can bypass CHERIoT protection. If the system never
  returns to RV32 mode, make the control register set-only (it stays 1
  until reset). Otherwise, give a capability to it only to trusted code.

**Software sequence**

1. Disable interrupts (mstatus.MIE = 0), and do not switch in debug mode.
   A trap taken during the switch would run its handler in the wrong mode.
2. Store the new value to the control register: an RV32 store for 0 to 1,
   a capability store (csw through a capability that covers the register)
   for 1 to 0.
3. Poll **misa** until bit 23 (X) shows the new mode: 1 in CHERIoT mode,
   0 in RV32 mode. misa.X, misa.E and misa.I follow cheri_pmode_i directly.
4. Execute **fence.i**. This discards the instructions fetched and decoded
   under the old mode.
5. Continue in the new mode.

The instructions between the store and the fence.i can execute in either
mode. Use only instructions that mean the same in both: integer ALU
instructions, CSR reads and conditional branches, on x1 to x15 (x16 to x31
are illegal in CHERIoT mode, which is RV32E-based). Do not use auipc (it is
auipcc in CHERIoT mode), jumps that write a link register, or loads and
stores. The SW_TO1 and SW_TO0 macros in
[sim/tests_2/rtl_cov_pmode_switch/test.S](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tests_2/rtl_cov_pmode_switch/test.S)
implement both sequences.

**State after switching from RV32 to CHERIoT mode**

If RV32 code has run since reset, the CHERIoT software can start as if
from reset:

- **PCC** is still the executable root. In RV32 mode, jumps and traps
  change only its address.
- **MTCC** and **MEPCC** keep the executable-root metadata. RV32 writes to
  mtvec and mepc, and RV32 traps, change only their addresses. The
  exception is an RV32 write of mtvec with nonzero mode bits [1:0]: it clears
  the MTCC tag, so the first trap after the switch sets cheri_fatal_err_o.
  RV32 boot code must use direct mode.
- **MTDC** (memory root) and **MScratchC** (sealing root) cannot be
  accessed in RV32 mode and still hold their reset values. mscratch in RV32
  mode is a separate register.
- General-purpose registers written in RV32 mode hold untagged integers;
  the others are still NULL.
- Memory written in RV32 mode is untagged: every RV32 store clears the tag
  of the capability slot it writes. The revocation map (tsmap) is not
  accessed in RV32 mode.

CHERIoT boot code then derives its capabilities from PCC, MTDC and
MScratchC, and sets MTCC, as it would after reset.

**State after switching from CHERIoT to RV32 mode**

Capability metadata stays in the registers, SCRs and memory, but RV32 code
sees and uses only the addresses. Each RV32 register write and store
clears the tag of what it writes; everything else keeps its capability.
PCC keeps the metadata it had in CHERIoT mode, so before switching back to
CHERIoT mode, software must make sure the code it then runs is within
PCC's bounds and permissions.

## cpu_ctrl reset value

The **cpu_ctrl** CSR (0x7C0) enables the data cache, branch prediction,
temporal safety and other features at run time. Its reset value follows the
build configuration, so the integration does not need to set it; boot
software may change it. See
[cpu_ctrl CSR](https://microsoft.github.io/cheriot-kudu/design/config/cpu-ctrl/).
