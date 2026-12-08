# Random tests and TestRIG

Two random flows complement each other:

| | stress_rand | TestRIG |
|---|---|---|
| Generator | Python scripts in **sim/tests/stress_rand** | QuickCheck VEngine (QCVEngine) templates in the TestRIG repository |
| Reference | None: the program checks itself with a checksum | The cheriot-sail (or sail-riscv) model; RVFI streams compared packet by packet |
| Testbench mode | Plain | DII |
| Interrupts, debug requests, bus errors | Yes: that is its purpose | No (Sail does not model them) |
| Checks | Only that the final checksum is the same with and without stimulus | Every retired instruction |

## stress_rand

**gen_stress.py** (CHERIoT) and **gen_stress_rv32.py** (RV32, run with
+PMODE=0 on simv or on simv32) generate a random assembly program from a
seed. The program mixes every instruction category the coverage model
classifies (ALU, multiply/divide, loads and stores, AMOs, CSRs, capability
instructions, branches and jumps, illegal instructions, and optionally WFI),
loops over the body a few times, and prints a checksum line, **STRESS_CHK**,
on the UART.

The trap handler and the debug ROM are transparent: bus errors are retried,
interrupts and debug requests are acknowledged and resumed, and any other
exception skips the faulting instruction. So the checksum must be the same
for every stimulus setting. The handler lives in the 4 KB page that is
exempt from random bus errors; the body starts at 0x8000_1000.

### Building

```
cd sim/tests/stress_rand
./build_stress.sh <outdir> 100 101 102                  # CHERIoT: <outdir>/bin/stress_<seed>.*
GEN=rv32 ./build_stress.sh <outdir> 200 201             # RV32:    <outdir>/bin/stress32_<seed>.*
GEN_OPTS="--weight ctxwin=60" ./build_stress.sh <outdir> 9100
```

build_stress.sh writes nothing into the repository: the programs (.vhx,
.elf, .dis) and the debug ROM image (**stress_dbgrom.vhx** or
**stress32_dbgrom.vhx**, linked at 0x8400_0000) go to **&lt;outdir&gt;/bin**.
Generator options are passed through GEN_OPTS:

| Option | Meaning |
|---|---|
| --items N | Number of generated operations in the body (default 3000) |
| --iters N | Loop iterations over the body (default 4 for CHERIoT, 2 for RV32) |
| --wfi | Include WFI (needs +INTR_RATE, or the program waits until +TIMEOUT) |
| --weight CAT=W | Change the weight of an instruction category (repeatable). ctxwin, short windows aimed at the pipeline-context coverage crosses, has weight 0 unless set |

gen_stress_rv32.py has a few more knobs (--sweeps, --wild, --waw, --retp);
see its --help.

### Running and checking

The debug ROM image is always read from **./bin** (+BINDIR applies only to the test image), so run from **&lt;outdir&gt;**:

```
cd <outdir>
<build>/simv +TEST=stress_100 +PMODE=1 +ntb_random_seed=1 > quiet.log
<build>/simv +TEST=stress_100 +PMODE=1 +DBGROM=stress_dbgrom \
    +INTR_RATE=4 +DBG_REQ_RATE=3 +INSTR_ERR_RATE=4 +DATA_ERR_RATE=4 \
    +INSTR_GNT_WMAX=3 +INSTR_RESP_WMAX=3 +DATA_GNT_WMAX=3 +DATA_RESP_WMAX=3 \
    +ntb_random_seed_automatic > stress.log
grep STRESS_CHK quiet.log stress.log
```

A run passes when the simulator exits normally, does not time out, and
prints the same STRESS_CHK line as the quiet run. Vary the seed and the
stimulus mix across runs. Because the check is only a checksum, a run whose
cycle count is far above the quiet run's deserves a look at its trace.

For many programs, pack the runs into about ten farm jobs, as the regression
scripts do (see [Regressions](../regress/index.md)).

## TestRIG

[TestRIG](https://github.com/CHERIoT-Platform/TestRIG/tree/dii-read-from-file)
is maintained in its own repository; use its **dii-read-from-file** branch.
Its harness generates random instruction sequences, runs them on the Sail
model (phase 1), builds an ELF and the reference RVFI stream from that run,
replays the ELF on a Kudu DII build (phase 2), and compares the two RVFI
streams. How to install and run it, and its options, are documented in the
TestRIG repository.

On the Kudu side:

- TestRIG compiles and runs the DII testbench itself, either with Verilator
  (default) or with VCS in **sim/run_dii** (its --vcs option), so you do not
  normally build or run anything here by hand.
- The templates used for Kudu, their limitations, the relaxed comparison
  rules and the coverage campaigns are in
  [sim/testplan/TestRIG.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/TestRIG.md),
  and summarised in the verification document under
  [Random tests (TestRIG)](https://microsoft.github.io/cheriot-kudu/dv/tests/testrig/).
- Archived TestRIG ELFs can be replayed with coverage without TestRIG, by
  **sim/run_dii/run_dii_rvfi.py** (see [Coverage](../regress/coverage.md#dii-coverage)).
- To replay one ELF by hand, compile with **-dii** and run
  **simv +BINDIR=&lt;dir&gt; +TEST=&lt;name&gt; +RVFI_MAX=&lt;n&gt;**, then compare
  **rvfi_kudu_core.log** with the reference. The ELF must leave room for the
  [DII start state](../tb/modes.md#dii-mode-sparse-memory).
- **sim/scripts/elf2dii.py** converts an ELF to the older
  mem[X,addr] -&gt; word text format, and **sim/scripts/check_dii_inputs.py**
  flags duplicate addresses in such a file.
