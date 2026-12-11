# Current status

Snapshot as of **2026-12-10** (coverage campaigns); the regression, formal
and bug sections are as of 2026-12-04. The dated sections of the source
documents are authoritative; this page summarises them. The open work is listed in
[Known gaps and next steps](next-steps.md).

## Summary

| Item | Status |
|---|---|
| Per-mode coverage campaigns | KuduCfg1, KuduCfg2 and KuduCfg3 complete (p1, p0, rv32); group score 98.5–99.0 on KuduCfg1/3, 96.4–97.1 on KuduCfg2 |
| Full regression (345 runs) | 338 PASS, 7 XFAIL (open or deferred bugs), 0 FAIL |
| Bugs KUDU-001 to KUDU-077 | 68 fixed, 2 open, 3 deferred, 3 waived, 1 not a bug |
| fcov SVAs (fv1) | All proven on KuduCfg1, both pmodes, except one waived CEX (INT-3) |
| End-to-end FV (fv2) | Stages 1–3 closed for KuduCfg1 under stated assumptions; RV32 build closed; round c3 in progress |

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

Per-mode campaigns of 2026-12-08 to 2026-12-10 (TestRIG templates, stress and
directed tests; one database per mode). Details, verdicts and the gap breakdown
are in
[TestRIG.md §5.1](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/TestRIG.md).

| Config | p1 group | p0 group | rv32 group | p1 line | p1 FSM |
|---|---|---|---|---|---|
| KuduCfg1 | 99.04 | 98.54 | 98.46 | 95.73 | 84.62 |
| KuduCfg2 | 97.12 | 96.50 | 96.44 | 95.14 | 84.62 |
| KuduCfg3 | 99.00 | 98.57 | 98.49 | 95.69 | 84.62 |

* KuduCfg2's lower score comes from alternate-path and RA-prediction items
  that are unreachable in that configuration but still weighted (about 1.9
  points).
* No new RTL failure was found:
  * every directed, bug, TestRIG p1/rv32 and checksummed stress run matches;
  * the 2 p0 TestRIG FAILs per configuration are generator address
    wrap-around;
  * the only SVA failures come from a stale stress program.
* Remaining loss on KuduCfg1/3: x_ir_special_ex (0.4–0.8 points),
  cg_isa_operands crosses (about 0.4), testbench knobs in p0/rv32 (about
  0.2) and single holes (0.1–0.2).

## Formal

| Flow | Status |
|---|---|
| fv1 fcov SVAs | All proven on KuduCfg1, both pmodes, except the waived INT-3 CEX |
| fv2 stages 1–3 | Closed for KuduCfg1 in CHERIoT mode under the fv2/METHOD.md §1 assumptions; RV32 build closed 2026-12-04 |
| fv2 in progress | Round c3: stage 3 with instruction-bus errors (E2E_IERR), and stages 2 and 3 of the default build on the current harness |

## Bugs

68 of 77 KUDU bugs fixed; 2 open (KUDU-019, KUDU-042), 3 deferred, 3 waived,
1 not a bug. See [Bugs and issues](../bugs/index.md).
