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
| [run_cov_regression.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run/run_cov_regression.py) | cov_kudu_regr.vdb (sim/run) | Mini and riscv suites |
| [run_dii_rvfi.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run_dii/run_dii_rvfi.py) | cov_kudu.vdb (sim/run_dii) | Archived TestRIG ELFs |
| TestRIG campaigns | Campaign databases, merged from raw inputs | TestRIG templates, directed and stress tests |

Each flow merges with urg into a persistent database, using the build's
simv.vdb as the first design base. A database carries the design data of
the build it was created from, so after an RTL or coverage-model change a
fresh database must be started. Merging databases from different
elaborations can append duplicate module shapes and lower the scores; after
any merge, compare the per-bin hole list with the previous database
(TestRIG.md §5).

## Latest merged results

KuduCfg1, campaign of 2026-11-26 plus the rv32ctxmix and ctxwin runs of
2026-11-27/28 (from
[TestRIG.md §5](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/TestRIG.md)):

| Score | Line | Cond | Toggle | FSM | Branch | Assert | Group |
|---|---|---|---|---|---|---|---|
| 92.14 | 97.00 | 90.55 | 79.92 | 84.62 | 93.88 | 99.78 | 99.23 |

The coverage tests added later (rtl_cov_step_trap, rtl_cov_misc_holes and
rtl_cov_hr_holes, see [Directed tests](../tests/directed.md)) target the
holes left by this campaign.

## Illegal bins

Every illegal_bins in the model encodes a structural invariant of the
design and is paired with an equivalent SVA in the same file. A hit is a
fatal error in VCS by default. The SVAs are also proven formally (see
[fv1 property flows](../formal/fv1.md)).
