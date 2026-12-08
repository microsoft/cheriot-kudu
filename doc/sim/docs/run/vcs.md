# Building and running with VCS

## Environment

VCS, Verdi and urg are loaded with environment modules; the reference list
is [sim/run_dii/load_module_vcs](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run_dii/load_module_vcs):

```
module load tools/synopsys/vcs/Y-2026.03-SP1
module load tools/python/python3/3.9.2
module load tools/gnu/gcc/13.2.0
module load lsf
```

Python 3.9 or later is needed by the regression scripts, and a C++
compiler by the DPI files (sparse memory, C tracer).

!!! note "Licences and the LSF farm"
    At the original site, Synopsys licences are reachable only from the LSF
    farm, so every vcs, simv, simv32, urg and verdi command is prefixed
    with **submit -i** (the site's interactive LSF wrapper). It accepts
    **-m &lt;GB&gt;** for memory and **-t &lt;minutes&gt;** for a time limit. The
    regression scripts call it themselves. Drop the prefix where the tools
    run locally.

## Compile { #compile }

```
cd sim/run
./vcscomp [options]
```

**vcscomp** always builds both simulators: **simv32** without and **simv**
with the CHERIoT define. Options can be combined:

| Option | Effect |
|---|---|
| (none) | Pipeline configuration 1, plain mode, FSDB dumping, SystemVerilog tracer |
| -conf1, -conf2, -conf3 | Pipeline configuration (KUDU_PPL_CFG) |
| -dii | DII mode (DII_SIM): sparse memory, ELF loading, RVFI log |
| -nowave | No FSDB dumping (NO_FSDB). Use for regressions; dumping slows simulation |
| -trace_dpi | C++ trace formatter (TraceDPI) |
| -dw | DesignWare multiplier; uses **kudu_dw.vcs.f** and needs the DesignWare models in **dw/** |
| -cov | Adds the functional coverage model and code coverage (line, cond, tgl, fsm, branch, assert), restricted to the DUT by **cm_hier.cfg** |
| -outdir=&lt;dir&gt; | Build into &lt;dir&gt; instead of the current directory |

VCS options used: -full64 -sverilog -timescale=1ns/1ps -debug_acc+all,
plus +lint=TFIPC-L and -xlrm uniq_prior_final.

**Use -outdir for anything but quick interactive work.** Without it, the
build writes **simv**, **simv32**, **csrc/**, **simv.daidir/** and the
coverage database **simv.vdb/** into **sim/run**, replacing the previous
build. With -outdir, the build directory gets its own **csrc**, **csrc32**,
**compile_cheriot.log** and **compile_rv32.log**, and several builds (for
example one per configuration) can coexist. Put build directories on a
scratch disk; a build with coverage takes a few hundred MB.

```
./vcscomp -conf2 -nowave -outdir=/scratch/me/kudu_conf2
```

**sim/run_dii** has its own copy of vcscomp and the file list, used by the
DII coverage flow; it takes the same options.

## Run

Run the simulator from a directory that contains (or links to) a **bin/**
directory with the test images, or point +BINDIR at the image directory.
Debug ROM images (+DBGROM) are always read from **./bin**.

```
cd sim/run
./simv +TEST=isa_test1                              # CHERIoT test
./simv32 +TEST=hello_world                          # RV32 test on the RV32 core
./simv +TEST=hello_world +PMODE=0                   # RV32 test on the CHERIoT core
./simv +TEST=dbg_test1 +DBGROM=debug_rom            # debug test
./simv32 +TEST=rv32ui-p-add +RISCV_TEST_SUITE       # riscv-test
./simv +TEST=isa_test1 +INSTR_GNT_WMAX=3 +INSTR_RESP_WMAX=3 \
       +DATA_GNT_WMAX=3 +DATA_RESP_WMAX=3 +ntb_random_seed_automatic
```

To run a build made with -outdir, run its simv from a separate run
directory:

```
mkdir /scratch/me/run1 && cd /scratch/me/run1
/scratch/me/kudu_conf2/simv +TEST=isa_test1 +BINDIR=$HOME/cheriot-kudu/sim/run/bin > sim.log
```

Link **bin** instead (ln -s ~/cheriot-kudu/sim/run/bin bin) for tests that
also load a debug ROM.

A DII build reads ELF files, also from +BINDIR:

```
cd sim/run_dii
./vcscomp -dii -nowave
./simv +BINDIR=/path/to/elfs +TEST=case_0001 +RVFI_MAX=5000
```

The plusargs are listed in [Defines and plusargs](../tb/control.md), the
output files in [Outputs and end of test](../tb/outputs.md).

## Comparing traces { #comparing-traces }

The hand-written tests are checked against cheriot-ibex: the same program
run on both cores must retire the same instruction sequence with the same
register and memory values.

```
sim/scripts/clean_trace.pl trace_kudu_core.log         # writes trace_kudu_core.clog
sim/scripts/diff_files.py --ignore-extra-lines 5 trace_kudu_core.clog \
    sim/run_ibex/trace.isa_test1.clog
```

| Tool | Use |
|---|---|
| **clean_trace.pl &lt;file&gt;.log** | Strips the time and cycle columns, writing &lt;file&gt;.clog |
| **diff_files.py a.clog b.clog** | Diff that masks known benign differences (annotations on trapped loads and stores, the rs1 report of c.addi x0, ...). Options: --ignore-extra-lines N (tolerate up to N extra lines at the end), --keep-whitespace, --tkdiff (show the normalised files in tkdiff), --isa-test1-clc-tag (one known isa_test1 difference) |
| **compare_trace.py kudu_trace sail_trace** | Compares a Kudu trace with a cheriot-sail log, expanding capability fields. -k skips ISR code in the Kudu trace |
| **rvfi_gdiff.py left right** | Normalises two RVFI logs and opens a GUI diff (--tool tkdiff, meld, ...). --rd64, --mem32 and --irs relax the comparison |

When a difference is an architecturally legal equivalence rather than a
bug, add a masking rule to diff_files.py or compare_trace.py rather than
editing logs by hand.

### Golden traces

**sim/run_ibex** holds the cheriot-ibex golden traces
(**trace.&lt;test&gt;.clog**) for CoreMark and the ISA tests. To make new ones,
build cheriot-ibex into the same testbench with **vcsibex** (CHERIoT) or
**vcsibex32** (RV32), link **sim/run_ibex/bin** to ../run/bin, and run the
test there with ./simv or ./simv32. The scripts point rtlRoot at a
local cheriot-ibex checkout; edit that path first.

The mini regression (**run_mini_regression** then **run_mini_diff**) and
the full regression's mini suite run this comparison automatically; see
[Regressions](../regress/index.md).
