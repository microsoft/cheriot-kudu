# Interrupts and debug

## Interrupt inputs

| Port | mip / mie bit | mcause |
|---|---|---|
| **irq_software_i** | 3 (MSI) | 0x8000_0003 |
| **irq_timer_i** | 7 (MTI) | 0x8000_0007 |
| **irq_external_i** | 11 (MEI) | 0x8000_000B |
| **irq_fast_i[i]**, i = 0..14 | 16 + i | 0x8000_0010 + i |

- All lines are **level-sensitive** and active high. The core does not
  latch them: mip reads the inputs directly, and an interrupt is taken while
  its line is high, its mie bit is set and mstatus.MIE is set.
- The lines are sampled on clk_i. Synchronise asynchronous sources outside
  the core.
- When several interrupts are pending and enabled, the core takes the
  lowest-numbered fast interrupt first, then external, then software, then
  timer.
- There is no NMI input. Interrupts are always taken in machine mode.
- mtvec supports **direct mode only**: every trap and interrupt jumps to
  the mtvec base, and mtvec[1:0] always reads 0. Vectored mode is not
  supported. Write mtvec (or MTCC) with bits [1:0] = 0: a nonzero value
  also clears the MTCC tag, and a later trap in CHERIoT mode then sets
  cheri_fatal_err_o.
- Fifteen fast interrupts are usually enough to connect peripherals
  directly. With more sources, put an interrupt controller (for example a
  PLIC) in front of irq_external_i.

### INT-1: hold interrupt lines until acknowledged

!!! warning "Requirement INT-1"
    An interrupt line must stay asserted until software acknowledges the
    interrupt at its source (in the peripheral or interrupt controller).

If a line drops without an acknowledgement, the core may still take the
interrupt that it had already decided to take, but reports it with
mcause = 0x8000_0007 (machine timer), even if the timer interrupt is
disabled. mepc is still correct. Ordinary level-triggered peripherals meet
this requirement; edge-triggered or pulsed sources must be latched in an
interrupt controller first. See
[Integration issues](https://microsoft.github.io/cheriot-kudu/dv/bugs/integration/)
in the verification document (KUDU-072).

## Debug

The core implements the RISC-V debug specification's core-side support:
debug mode, the dcsr, dpc and dscratch CSRs, and (with DbgTriggerEn)
hardware breakpoint triggers. It has no debug module; connect an
execution-based debug module (such as the PULP riscv-dbg module) that
provides a debug ROM and a halt request.

| Item | Integration rule |
|---|---|
| **debug_req_i** | Halt request from the debug module. Level-sensitive, synchronous to clk_i. |
| **DmHaltAddr** (CFG) | Where the core jumps on entering debug mode. Default 0x8400_0000. Must be fetchable on the instruction bus. |
| **DmExcAddr** (CFG) | Where the core jumps on an exception in debug mode. Default 0x8400_0008. Must be fetchable. |
| Debug module memory | The debug ROM and its data area must be reachable on both the instruction and the data bus, since the debug program loads and stores to it. |
| **DbgTriggerEn**, **BrkptNum** (CFG) | Number of hardware breakpoints (tdata1/2 triggers); see [Configuration](config.md#debug). |

In debug mode the core bypasses the CHERIoT load/store checks, so the debug
program can access all memory without capabilities.

### INT-2: hold debug_req_i until the hart has halted

!!! warning "Requirement INT-2"
    debug_req_i must stay asserted until the debug module sees the hart
    halted.

If debug_req_i drops in the two cycles after the core decides to halt, the
core still enters debug mode, but reports the reserved dcsr.cause = 0 (or
STEP when dcsr.step = 1). dpc is still correct. Debug modules that follow
the RISC-V debug specification (haltreq stays set until the hart reports
halted) meet this requirement. See KUDU-073 in
[Integration issues](https://microsoft.github.io/cheriot-kudu/dv/bugs/integration/).

## WFI

WFI stops instruction fetch until an interrupt is pending and enabled in
mie (whatever the value of mstatus.MIE), or a debug request arrives. The core has no sleep output, so the SoC cannot see
that the core is idle and cannot gate its clock on WFI. Use a system-level
low-power controller with a software handshake if clock gating is needed.
