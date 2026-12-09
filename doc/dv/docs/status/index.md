# Current status

Snapshot as of **2026-12-04**. The dated sections of the source documents
are authoritative; this page summarises them. The open work is listed in
[Known gaps and next steps](next-steps.md).

## Summary

| Item | Status |
|---|---|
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

Latest merged campaign (KuduCfg1, 2026-11-28): score 92.14, line 97.00,
condition 90.55, toggle 79.92, FSM 84.62, branch 93.88, assertion 99.78,
group 99.23. See [Coverage](../coverage/index.md).

## Formal

| Flow | Status |
|---|---|
| fv1 fcov SVAs | All proven on KuduCfg1, both pmodes, except the waived INT-3 CEX |
| fv2 stages 1–3 | Closed for KuduCfg1 in CHERIoT mode under the fv2/METHOD.md §1 assumptions; RV32 build closed 2026-12-04 |
| fv2 in progress | Round c3: stage 3 with instruction-bus errors (E2E_IERR), and stages 2 and 3 of the default build on the current harness |

## Bugs

68 of 77 KUDU bugs fixed; 2 open (KUDU-019, KUDU-042), 3 deferred, 3 waived,
1 not a bug. See [Bugs and issues](../bugs/index.md).
