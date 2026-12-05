# Regressions

All regression drivers live in
[sim/run](https://github.com/microsoft/cheriot-kudu/tree/main/sim/run). They
compile into their own output directory and run the simulations on the LSF
farm in batches of similar estimated run time.

## Full regression

[run_full_regression.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run/run_full_regression.py)
is the main functional regression, without coverage. It runs three suites
against one fresh build of the current RTL:

| Suite | Content | Check |
|---|---|---|
| mini | The run_mini_regression tests plus the directed CSR and dcache tests, with and without memory wait states | Exit code, and trace match against the cheriot-ibex golden where one exists |
| riscv | riscv-tests rv32ui, zba, zbb, zbc, zbs and ua | Self-checking through tohost |
| bug | The sim/tests_2 reproducers that run on the stock testbench, plus sim/tests/step_exec | The test's own checks, mapped to KUDU ids |

```
./run_full_regression.py                       # everything, 10 LSF jobs
./run_full_regression.py --suite bug --lsf_jobs 4
./run_full_regression.py --conf 2              # another pipeline configuration
./run_full_regression.py --list --only isa_test
```

Verdicts:

| Verdict | Meaning |
|---|---|
| PASS | The test passed (and matched its golden trace, if any) |
| XFAIL | Every failing check belongs to a known bug, at least one of them Open |
| DEFER | Every failing check belongs to a Deferred or Waived bug |
| FAIL | Anything else, including a failing check of a bug listed as Fixed |

Bug status is read from the summary tables of the three bug logs, so a
status change in the logs changes the expected verdict without editing the
tests.

## Coverage regression

[run_cov_regression.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run/run_cov_regression.py)
runs the mini and riscv suites on a -cov build and accumulates their
coverage into one persistent database with urg. A failing test never aborts
the run or discards coverage already collected. An illegal_bins hit is fatal
by default; --continue_on_illegal_bin demotes it to a warning.

## Mini regression and diff

run_mini_regression, run_riscv_tests and run_mini_diff are the original
zsh flows; the Python drivers above supersede them for routine use.

## Stress tests

The generators in
[sim/tests/stress_rand](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests/stress_rand)
(gen_stress.py, gen_stress_rv32.py) build self-checking random programs that
run with random interrupts, debug requests, wait states and bus errors, which
the Sail-based flow cannot model. Each program is run under several stimulus
mixes and must print the same STRESS_CHK signature every time.
