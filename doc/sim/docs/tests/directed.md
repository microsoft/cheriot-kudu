# Directed test harness

[sim/tests_2](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests_2)
holds one self-checking directed test for every reproducible RTL bug in the
bug logs, plus tests written to close coverage holes. A Python harness
builds each test's programs, compiles the simulators it needs, runs all the
variants on the LSF farm in a few batches, and gives each run a verdict.

The full reference, including the index of every test, is
[sim/testplan/direct_tests.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/direct_tests.md);
the verification document summarises it under
[Directed tests](https://microsoft.github.io/cheriot-kudu/dv/tests/directed/).
This page covers what you need to write and run one.

## Running

```
cd sim/run
submit -i ./vcscomp -nowave -outdir=/scratch/me/stock   # optional: a shared stock build

cd ../tests_2/rtl_bug_csr_rmw
./run.py --build /scratch/me/stock                  # one test
../common/run_all.py --build /scratch/me/stock      # every test
../common/run_all.py --tests rtl_bug_csr_rmw,rtl_bug_irq_withdraw
../common/run_all.py --list                         # list the runs only
```

| Option | Meaning |
|---|---|
| --build DIR | Existing stock build (simv and simv32 from **vcscomp -nowave -outdir=DIR**). Without it, the harness compiles one into the work directory |
| --work DIR | New output directory (must not exist). Default: **$KUDU_SCRATCH/tests_2_&lt;timestamp&gt;**; KUDU_SCRATCH defaults to a site scratch path set in kudu_test.py |
| --conf 0-3 | Pipeline configuration of the stock build |
| --only REGEX | Run only runs whose label &lt;test&gt;.&lt;variant&gt; matches |
| --jobs N | Number of farm batches (default 10) |
| --keep_traces | Keep the traces of passing runs |
| --tests a,b | (run_all.py only) Test directories to run |

Nothing is written into the repository: programs, builds, batch scripts and
run directories all go to the work directory, and each run's verdict is in
**results.txt** there.

## Verdicts

| Verdict | Meaning |
|---|---|
| PASS | The pass line was printed and no check failed |
| XFAIL | Every failing check maps to a bug whose status is Open |
| DEFER | Every failing check maps to a Deferred or Waived bug, or a waived Sail divergence |
| FAIL | Anything else: wrong result, timeout, crash, an unmapped failure line, or a failing check of a Fixed bug (a regression) |

Bug status is read from the summary tables of the bug logs in
**sim/testplan**, so marking a bug Fixed there turns its test's XFAIL into a
required PASS. Exit status: 0 if all runs pass, 1 if the only failures are
XFAIL or DEFER, 2 otherwise.

## Writing a directed test

Create **sim/tests_2/rtl_bug_&lt;name&gt;/** (or **rtl_cov_&lt;name&gt;** for a
coverage test) with the program sources and a **run.py**:

```
#!/usr/bin/env python3
"""rtl_bug_alt_err directed test.

Reproduces KUDU-013: Fetch bus error on the second fetch word is imprecise or lost

Expected on HEAD: PASS (bug fixed).
"""
import sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "common"))
from kudu_test import Run, Test, DLY_SLOT1, HW_BOTH, main

TEST = Test(
    "rtl_bug_alt_err", ["KUDU-013"],                      # name, bug ids
    [Run(hw + "_" + v, sim, "rv32",                       # variant, simulator, flavour
         ["+PMODE=0", "+INSTR_ERR_ADDR=80010100"] + d,    # plusargs
         est=70)                                          # CPU seconds, for batching
     for hw, sim in HW_BOTH                               # ("rv32", simv32), ("cheriot", simv)
     for v, d in (("default", []), ("delayed", DLY_SLOT1))],
    r"ALTERR PASS failures=0x0+\b",                       # pass regex
    [(r"^ALTERR FAIL KUDU013 ", "KUDU-013")])             # failure line -> bug id

if __name__ == "__main__":
    sys.exit(main([TEST]))
```

- **Run(variant, simv, flavour, plusargs, script=None, est=5)**: simv is
  "simv" or "simv32". The harness adds +TEST=&lt;test name&gt; and
  +ntb_random_seed=1 unless the plusargs set them. A **script** run executes
  a script in the test directory instead of a simulation (block-level
  testbenches, lint and flow checks).
- **Program flavours** (built by **common/build_prog.sh** from the test
  directory):

    | Flavour | Build |
    |---|---|
    | cheri | CHERIoT clang, like build_test.sh: test_main.c + cheri_atest.S + common/csrc_cheri |
    | rv32 | riscv-gnu gcc, like build_test_rv32.sh: test_main.c + rv32_atest.S + common/csrc_rv32 |
    | dbg | CHERIoT clang with the debug options, like build_dbg_test.sh |
    | asm | A bare **test.S**, gcc -march=rv32imac_zicsr -nostdlib |
    | casm | A bare CHERIoT **test.S** assembled with llvm-mc, linked with the test's own link_test.ld |

    A **+DEF=VAL** suffix on the flavour adds a define (for example
    "cheri+AMO_SWEEP=2"), so one source can build several programs. A local
    link_test.ld overrides the common one, and a local debug_rom.S is built
    as debug_rom.vhx for +DBGROM=debug_rom.

- **Pass and failure lines**: the program prints one pass line when every
  check passed, and one failure line per failing check, with a tag that the
  Test maps to the bug it reproduces. Any failure line the Test does not
  map is a FAIL.
- **Optional arguments of Test**: **shadow=Shadow(patches=[...],
  extra=[...])** builds a private copy of rtl/ and sim/tb/ with testbench
  patches and extra checker files (for example bound SVA monitors);
  **conf=n** fixes the pipeline configuration; **post=fn(run_dir)** is a
  Python hook that checks traces or logs after the run and prints its own
  PASS/FAIL lines.
- **Helpers in kudu_test.py**: HW_BOTH, the (label, simulator) pairs for
  running an RV32 program on both simv32 and simv (the run must then pass
  +PMODE=0 itself), and wait-state presets such as DLY_DATA, DLY_ALL3,
  DLY_DBG and DLY_SLOT1.

Start the docstring with the title and the bug ids, end it with an
"Expected on HEAD" line, and add the test to direct_tests.md.

## In the regression

Tests that need only the stock testbench and a test program are also part
of the full regression's **bug** suite (see
[Regressions](../regress/index.md)). Shadow-testbench, script and
post-processed tests run only through run.py and run_all.py.
