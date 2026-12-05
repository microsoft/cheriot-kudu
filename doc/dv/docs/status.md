# Status and next steps

Snapshot as of **2026-12-04**. The dated sections of the source documents
are authoritative; this page summarises them.

## Simulation

Full regression (run_full_regression.py, KuduCfg1, mini + riscv + bug
suites):

| Runs | PASS | XFAIL | DEFER | FAIL |
|---|---|---|---|---|
| 345 | 338 | 7 | 0 | 0 |

The XFAIL runs are expected: rtl_bug_csr_mtval_mstatush (5 runs, open bug
KUDU-042, two of them also hit deferred KUDU-043) and
rtl_bug_minstret_write_order (2 runs, open bug KUDU-019).

The new testbench options +BOOT_ADDR and +PMODE=2 (run-time pmode switching
through the MMIO register at 0x8380_0180) have been checked with ad-hoc
tests; these are not yet part of the regression.

## Coverage

Latest merged campaign (KuduCfg1, 2026-11-28): score 92.14, line 97.00,
condition 90.55, toggle 79.92, FSM 84.62, branch 93.88, assertion 99.78,
group 99.23. See [Coverage](coverage/index.md).

## Formal

| Flow | Status |
|---|---|
| fv1 fcov SVAs | All proven on KuduCfg1, both pmodes, except the waived INT-3 CEX |
| fv2 stages 1–3 | Closed for KuduCfg1 in CHERIoT mode under the §4.4 assumptions; RV32 build closed 2026-12-04 |
| fv2 in progress | Round c3: stage 3 with instruction-bus errors (E2E_IERR), and stages 2 and 3 of the default build on the current harness |

## Bugs

68 of 77 KUDU bugs fixed; 2 open (KUDU-019, KUDU-042), 3 deferred, 3 waived,
1 not a bug. See [Bugs and issues](bugs/index.md).

## Known gaps and next steps

Simulation and coverage:

- Close the remaining coverage holes, mainly toggle and FSM code coverage
  and the x_ir_special_ex context cross (irq/debug in EX, JAL/JALR in IR,
  AMO resident in LSU).
- Run the regression and coverage campaigns on the other pipeline
  configurations (KuduCfg2, KuduCfg3) and the DesignWare multiplier build.
- Add regression tests for the +PMODE=2 and +BOOT_ADDR testbench options.
- Review the sign-off gates in the test plan (§3.3) and record exclusions.

Formal:

- Finish round c3 (stage 3 with E2E_IERR; rerun of stages 2 and 3).
- Extend the invariants to the data-bus-error and revocation models, so
  they are proven by induction rather than bounded checking.
- Open harness gaps from the two reviews: an end-to-end memory model,
  longer bus delays, reset-value comparison, out-of-scope CSRs and debug
  mode.
- Other configurations, the dcache in the end-to-end harness, and
  CHERIoT-capable hardware run in RV32 mode.

System:

- FPGA/emulation campaigns on CHERIoT-SAFE (planned, test plan §1.3).

Scope:

- PMP is not implemented, and the load/store pipeline does not apply
  privilege (MPRV) to data accesses; see the design document's
  [Unsupported features](https://microsoft.github.io/cheriot-kudu/design/architecture/unsupported/).
