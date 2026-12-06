# Known gaps and next steps

Open work as of **2026-12-04**. See [Current status](index.md) for the
results these items build on.

## Simulation and coverage

- Close the remaining coverage holes, mainly toggle and FSM code coverage
  and the x_ir_special_ex context cross (irq/debug in EX, JAL/JALR in IR,
  AMO resident in LSU).
- Run the regression and coverage campaigns on the other pipeline
  configurations (KuduCfg2, KuduCfg3) and the DesignWare multiplier build.
- Add regression tests for the +PMODE=2 and +BOOT_ADDR testbench options.
- Review the sign-off gates in the test plan (§3.3) and record exclusions.

## Formal

- Finish round c3 (stage 3 with E2E_IERR; rerun of stages 2 and 3).
- Extend the invariants to the data-bus-error and revocation models, so
  they are proven by induction rather than bounded checking.
- Open harness gaps from the two reviews: an end-to-end memory model,
  longer bus delays, reset-value comparison, out-of-scope CSRs and debug
  mode.
- Other configurations, the dcache in the end-to-end harness, and
  CHERIoT-capable hardware run in RV32 mode.

## System

- FPGA/emulation campaigns on CHERIoT-SAFE (planned, test plan §1.3).

## Scope

- PMP is not implemented, and the load/store pipeline does not apply
  privilege (MPRV) to data accesses; see the design document's
  [Unsupported features](https://microsoft.github.io/cheriot-kudu/design/architecture/unsupported/).
