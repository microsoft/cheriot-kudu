# Coverage

Coverage is collected only in VCS builds compiled with -cov. It has two
independent parts that are reported separately:

| Kind | Source | Scope |
|---|---|---|
| Code coverage | VCS line, condition, toggle, FSM, branch and assertion coverage | Restricted to tb_kudu_top.dut by [cm_hier.cfg](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run/cm_hier.cfg) |
| Functional coverage | Bind-based covergroups and SVAs in [sim/fcov](https://github.com/microsoft/cheriot-kudu/tree/main/sim/fcov) | Bound into the DUT; unaffected by cm_hier.cfg |

The coverage goals, the campaign matrix and the closure process are in §3
and §4 of the
[test plan](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/README.md).
The model is described on the [Functional coverage model](fcov.md) page.

## How coverage is accumulated

| Flow | Database | Inputs |
|---|---|---|
| [run_cov_regression.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run/run_cov_regression.py) | cov_kudu_regr_{p0,p1,p2,rv32}.vdb (work directory) | Mini and riscv suites |
| [run_dii_rvfi.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run_dii/run_dii_rvfi.py) | cov_kudu_{p0,p1,rv32}.vdb (sim/run_dii) | Archived TestRIG ELFs |
| TestRIG campaigns | Campaign databases, merged from raw inputs | TestRIG templates, directed and stress tests |

Coverage is kept in one database per operating mode: p0 (simv +PMODE=0),
p1 (simv +PMODE=1), p2 (simv +PMODE=2, mode-switch tests) and rv32 (simv32).
Each mode ignores the bins that are meaningless in it at run time (CHERIoT-only
bins in p0/rv32, RV32-only bins in p1), so the modes never merge; see
sim/fcov/README.md, "Operating modes and per-mode coverage". The results
below use this scheme.

Each flow merges with urg into a persistent database, using the build's
simv.vdb or simv32.vdb as the first design base. A database carries the design data of
the build it was created from, so after an RTL or coverage-model change a
fresh database must be started. Merging databases from different
elaborations can append duplicate module shapes and lower the scores; after
any merge, compare the per-bin hole list with the previous database
(TestRIG.md §5).

## Latest results

Per-mode campaigns of 2026-12-08 to 2026-12-10 (TestRIG templates, stress and
directed tests), one database per mode and pipeline configuration. Group is
the mean of covergroup scores; the code metrics are from the merged database.
Details are in
[TestRIG.md §5.1](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/TestRIG.md).

| Config | Mode | Group | Line | Cond | Toggle | FSM | Branch | Assert |
|---|---|---|---|---|---|---|---|---|
| KuduCfg1 | p1 | 99.04 | 95.73 | 82.56 | 78.78 | 84.62 | 91.43 | 99.56 |
| KuduCfg1 | p0 | 98.54 | 91.63 | 82.73 | 60.09 | 84.62 | 87.91 | 88.67 |
| KuduCfg1 | rv32 | 98.46 | 92.90 | 85.77 | 69.82 | 84.62 | 89.41 | 95.18 |
| KuduCfg2 | p1 | 97.12 | 95.14 | 80.91 | 75.26 | 84.62 | 90.14 | 98.86 |
| KuduCfg2 | p0 | 96.50 | 91.05 | 80.52 | 59.27 | 84.62 | 86.53 | 87.70 |
| KuduCfg2 | rv32 | 96.44 | 92.29 | 83.65 | 66.82 | 84.62 | 88.04 | 94.44 |
| KuduCfg3 | p1 | 99.00 | 95.69 | 82.41 | 78.79 | 84.62 | 91.34 | 99.56 |
| KuduCfg3 | p0 | 98.57 | 91.48 | 81.54 | 59.89 | 84.62 | 87.58 | 88.67 |
| KuduCfg3 | rv32 | 98.49 | 92.05 | 84.17 | 69.65 | 84.62 | 88.46 | 95.18 |

The remaining holes and the plan to close them are in
[Known gaps and next steps](../status/next-steps.md).

The earlier single-database result (KuduCfg1, 2026-11-28, before the
per-mode split) was: score 92.14, line 97.00, condition 90.55, toggle 79.92,
FSM 84.62, branch 93.88, assertion 99.78, group 99.23. It is not comparable
with the per-mode numbers.

## Illegal bins

Every illegal_bins in the model encodes a structural invariant of the
design and is paired with an equivalent SVA in the same file. A hit is a
fatal error in VCS by default. The SVAs are also proven formally (see
[fv1 property flows](../formal/fv1.md)).
