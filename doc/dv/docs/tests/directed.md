# Directed tests

[sim/tests_2](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests_2)
holds one self-checking directed test for every RTL bug in the bug logs that
can be reproduced by simulation, lint or a flow check, plus a few coverage
tests. The plan, the harness, the test index and the per-test descriptions
are in
[sim/testplan/direct_tests.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/direct_tests.md).

| Kind | Directories | Purpose |
|---|---|---|
| rtl_bug_* | 60 | Reproduce one or more KUDU bugs (or a Sail divergence) |
| rtl_cov_* | 3 (step_trap, misc_holes, hr_holes) | Close coverage holes; not tied to a bug |
| common/ | 1 | Shared harness: kudu_test.py, run_all.py, build_prog.sh, startup code, linker scripts, testbench patches |

## How a test decides its verdict

A test checks the architecturally required behaviour, so on fixed RTL it
prints its pass line. Each failing check line is mapped to the KUDU id it
reproduces, and the harness
([kudu_test.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tests_2/common/kudu_test.py))
looks up that bug's status in the bug-log summary tables:

```mermaid
flowchart TD
  R[Run finished] --> P{Pass line and<br/>no failing check?}
  P -- yes --> PASS[PASS]
  P -- no --> M{Every failing check<br/>mapped to a KUDU id?}
  M -- no --> FAIL[FAIL]
  M -- yes --> S{Status of those bugs}
  S -- any Fixed --> FAIL
  S -- Open --> XFAIL[XFAIL]
  S -- Deferred / Waived only --> DEFER[DEFER]
```

So changing a bug's status in the logs changes the expected verdict without
touching the test, and a fixed bug that comes back is reported as FAIL.

## Running

```
cd sim/tests_2/rtl_bug_csr_rmw
./run.py --build <stock build dir>                     # one test
../common/run_all.py --build <stock build dir>         # every test
../common/run_all.py --list
```

Tests that need only the stock testbench (marked regr in the index) also run
in the bug suite of the [full regression](../env/regressions.md). Tests that
patch the testbench, bind a checker, run block-level or post-process their
output run only through run.py and run_all.py.

## Test areas

The descriptions in direct_tests.md §4 are grouped as follows:

| § | Area |
|---|---|
| 4.1 | CSR, trap and privilege |
| 4.2 | Debug and single step |
| 4.3 | Interrupts |
| 4.4 | Fetch, branch prediction and ALT |
| 4.5 | Load/store unit, atomics and data cache |
| 4.6 | CHERIoT capabilities, MSHWM and revocation |
| 4.7 | Tracer and RVFI |
| 4.8 | Build flow and lint |
| 4.9 | Sail divergences (not KUDU bugs) |

Bugs that have no runnable test are listed in direct_tests.md §5, and the
history of results on HEAD in §6.
