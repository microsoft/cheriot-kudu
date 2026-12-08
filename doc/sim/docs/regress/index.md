# Regressions

| Script | Directory | Tests | Coverage | Checks |
|---|---|---|---|---|
| **run_full_regression.py** | sim/run | mini, riscv-tests, directed (bug) | No | UART verdicts, tohost, golden trace comparison, bug-log status |
| **run_cov_regression.py** | sim/run | mini, riscv-tests | Yes | UART verdicts and tohost (no trace comparison) |
| **run_dii_rvfi.py** | sim/run_dii | archived DII programs (TestRIG) | Yes | None; RVFI logs are compared separately |
| run_mini_regression, run_riscv_tests, run_mini_diff | sim/run | mini, riscv-tests | No | Legacy zsh flows |

Use **run_full_regression.py** to check a change, and the coverage scripts
when coverage is wanted (see [Coverage](coverage.md)). Coverage slows the
simulations considerably.

## Full regression

```
cd sim/run
source ../run_dii/load_module_vcs
./run_full_regression.py --work_dir /scratch/me/regr_1
```

The script runs on the login host and sends the heavy work to the LSF
farm with **submit -i**:

1. It compiles a fresh simv and simv32 (vcscomp -nowave -outdir=...) into
   the work directory, and builds the directed test programs there with
   sim/tests_2/common/build_prog.sh. sim/run/bin and sim/tests/work are
   not written.
2. It packs the simulations into **--lsf_jobs** batches (default 10) of
   similar estimated run time (longest first) and submits them all at once.
   Each batch runs its simulations back to back, so the LSF dispatch
   overhead is paid once per batch rather than once per test.
3. It checks each run's verdict, compares the trace of the mini tests that
   have a cheriot-ibex golden, and writes a summary.

### Suites

| Suite | Contents | Images |
|---|---|---|
| mini | The run_mini_regression programs (CoreMark RV32 and CHERIoT, isa_test1, isa_test1a, isa_test2, isa_test2a, dbg_test1) and the directed CSR and dcache tests (isa_test_csr, rv32_test_csr, rv32_test_dcache), with default and delayed memory | sim/run/mini_bin (checked in), sim/run/bin |
| riscv | The riscv-tests (rv32ui, rv32ua, zba, zbb, zbc, zbs), self-checking through tohost | sim/run/bin |
| bug | The directed tests in sim/tests_2 that run on the stock testbench, and sim/tests/step_exec | built into the work directory |

RV32 programs run on simv32 and on simv with +PMODE=0; CHERIoT programs
run on simv. A missing image stops the script before it compiles.

### Options

| Option | Meaning |
|---|---|
| --suite all\|mini\|riscv\|bug ... | Suites to run (default all) |
| --build all\|cheriot\|rv32 | Hardware builds to exercise (default all) |
| --only &lt;regex&gt;, --skip &lt;regex&gt; | Select runs by label |
| --list | List the selected runs and exit |
| --work_dir &lt;dir&gt; | New output directory (default sim/run/temp_full_regression/run_&lt;timestamp&gt;). Put it on a scratch disk |
| --lsf_jobs &lt;n&gt; | Number of LSF batches (default 10) |
| --times_from &lt;old work dir&gt; | Balance the batches with the CPU times measured in an earlier run |
| --conf 0..3 | Pipeline configuration (vcscomp -conf&lt;N&gt;) |
| --simv_dir &lt;dir&gt; | Reuse an existing build holding simv and simv32 instead of compiling |
| --riscv_timeout &lt;cycles&gt; | +TIMEOUT for the riscv-tests (default 10000) |
| --keep_traces | Keep the trace and RVFI logs of passing runs (those of failing runs are always kept) |

```
./run_full_regression.py --list --only isa_test
./run_full_regression.py --suite bug --lsf_jobs 4 --work_dir /scratch/me/regr_bug
./run_full_regression.py --conf 2 --work_dir /scratch/me/regr_conf2
```

### Verdicts

| Verdict | Meaning |
|---|---|
| PASS | The run passed; mini tests with a golden trace also match it |
| XFAIL | Every failing check belongs to a known bug, at least one of them Open |
| DEFER | Every failing check belongs to a bug that is Deferred or Waived |
| FAIL | Anything else: a wrong result, timeout, crash, trace mismatch, or a failing check of a bug the bug logs list as Fixed |

Bug status comes from the summary tables of sim/testplan/bug_logs_1.md to
bug_logs_3.md. A NOTE is printed when a check for an Open or Deferred bug
passes, which usually means the bug log needs updating. The script exits 1
if any run fails. The summary is printed and also written to
**results.txt** in the work directory; each run's log is in
runs/&lt;label&gt;/sim.log.

### Golden comparison

CoreMark (RV32 and CHERIoT), isa_test1, isa_test1a and isa_test2 are
compared with the cheriot-ibex traces in sim/run_ibex, using clean_trace.pl
and diff_files.py --ignore-extra-lines 5 (see
[Comparing traces](../run/vcs.md#comparing-traces)). isa_test2a and
dbg_test1 have no usable golden, because their interrupt and debug timing
differs from cheriot-ibex. A trace mismatch is a FAIL, and the diff is kept
in trace_diff.txt in the run directory.

### Load on the login host

Only the simulations run on the farm. The trace comparisons run locally
and can use a few GB of memory for CoreMark, so run one regression driver
at a time on a shared login host; run several configurations one after
another rather than in parallel.

## Directed-test runner

The directed tests in sim/tests_2 also have their own runner,
sim/tests_2/common/run_all.py, which also runs the tests that need a
modified testbench or post-processing. See
[Directed tests](../tests/directed.md).

## Legacy zsh flows

The original flows are still in sim/run:

| Script | Does |
|---|---|
| **run_mini_regression** | Compiles simv and simv32 (no waves) into temp_regression/ and runs the mini tests with default and delayed memory, renaming each trace to trace.&lt;test&gt;.&lt;variant&gt;.log and .clog |
| **run_mini_diff** | A Tk window listing the trace pairs; each entry opens tkdiff on a run and its cheriot-ibex golden, and the diff_files.py result is printed |
| **run_riscv_tests** | Compiles simv_riscv_test into temp_riscv_test/ and runs the riscv-tests with +RISCV_TEST_SUITE +TIMEOUT=10000 |

They write into sim/run and empty their directory first; they are kept for
reference, and run_full_regression.py covers the same tests.
