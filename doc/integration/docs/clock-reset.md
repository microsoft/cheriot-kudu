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
They are not sampled into configuration registers, so tie them off, or
change them only while rst_ni is low. Their behaviour is described in the
design document,
[Static inputs](https://microsoft.github.io/cheriot-kudu/design/config/static-inputs/).

| Input | Integration rule |
|---|---|
| **boot_addr_i** | The first fetch is at {boot_addr_i[31:8], 0x80}, and mtvec resets to {boot_addr_i[31:2], 2'b00}. Bits [7:0] do not affect the reset PC. Place the boot code at offset 0x80 of a 256-byte-aligned block. |
| **hart_id_i** | Only read back through mhartid. Tie it to a unique constant per core. |
| **cheri_pmode_i** | 1 for a CHERIoT system, 0 to run plain RV32 software on a CHERIoT build. Has no effect when CHERIoTEn = 0. |

### Changing cheri_pmode_i at run time

!!! warning "Not a supported integration mode"
    The core does not synchronise a change of cheri_pmode_i with the
    instruction stream: instructions already in the pipeline see the new mode
    as soon as the input changes. Tie cheri_pmode_i off, or change it only in
    reset. The testbench can switch it through a memory-mapped register
    (+PMODE=2), and only directed tests use that.

If an SoC nevertheless lets software switch modes through a memory-mapped
register, the switch has to be done as follows. Both sequences have been
tried only in directed simulation, not in the regression.

- **RV32 to CHERIoT (0 to 1).** The store that sets the bit is itself checked
  under the new mode and faults: a CHERI tag violation, mcause 0x1C, mtval
  0xA2. Software must expect this trap and treat it as the mode boundary; the
  trap handler then runs in CHERIoT mode.
- **CHERIoT to RV32 (1 to 0).** Do the write with a capability store (CSW
  through a valid capability), then execute **fence** and **fence.i** before
  any RV32 code, so that no instruction decoded in CHERIoT mode remains in
  the pipeline.

In both directions, the register file and CSRs keep their contents across
the switch; software must set them up for the new mode.

## cpu_ctrl reset value

The **cpu_ctrl** CSR (0x7C0) enables the data cache, branch prediction,
temporal safety and other features at run time. Its reset value follows the
build configuration, so the integration does not need to set it; boot
software may change it. See
[cpu_ctrl CSR](https://microsoft.github.io/cheriot-kudu/design/config/cpu-ctrl/).
