# Building and running tests

VCS, Verdi and urg come from environment modules (see
[sim/run_dii/load_module_vcs](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run_dii/load_module_vcs)).
Run every script from its own directory; the file lists use paths relative
to it.

## Compiling the testbench

From sim/run,
[vcscomp](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run/vcscomp)
builds both simv (CHERIoT define, CHERIoTEn = 1) and simv32 (plain RV32
hardware). Flags can be combined:

| Flag | Effect |
|---|---|
| (none) | KUDU_PPL_CFG = 1 |
| -conf1, -conf2, -conf3 | Pipeline configuration KuduCfg1, KuduCfg2 or KuduCfg3 (see the design document) |
| -cov | Add the functional coverage model and line, cond, tgl, fsm, branch and assert coverage, restricted to the DUT by cm_hier.cfg |
| -dii | DII mode: ELF loaded into sparse memory |
| -dw | DesignWare multiplier |
| -nowave | No FSDB dumping |
| -trace_dpi | C-based tracer |
| -outdir=dir | Build into dir instead of the current directory |

The Verilator flow in
[sim/verilator](https://github.com/microsoft/cheriot-kudu/tree/main/sim/verilator)
mirrors the same options, without coverage.

## Building test programs

From sim/tests, the scripts in
[sim/scripts](https://github.com/microsoft/cheriot-kudu/tree/main/sim/scripts)
build a program and copy its .vhx and .elf into sim/run/bin:

| Script | Program type |
|---|---|
| build_test.sh name | CHERIoT test (CHERIoT LLVM) |
| build_test_rv32.sh name | Plain RV32 test (riscv-gnu GCC) |
| build_coremark.sh, build_coremark_rv32.sh | CoreMark |
| build_dbg_test.sh | Debug test with debug ROM |

Directed RTL-bug tests in sim/tests_2 build their programs into their own
work directory instead; see [Directed tests](../tests/directed.md).

## Running a single test

```
cd sim/run
./simv +TEST=isa_test1
./simv32 +TEST=coremark.rv32o3
./simv +TEST=dbg_test1 +DBGROM=debug_rom
```

Each run writes trace_kudu_core.log and rvfi_kudu_core.log in the current
directory.

## Comparing traces

| Tool | Use |
|---|---|
| clean_trace.pl | Convert a trace .log into the comparable .clog form |
| diff_files.py | Compare two .clog files, masking known benign differences |
| compare_trace.py | Compare a Kudu trace with a cheriot-sail trace |
| rvfi_gdiff.py | RVFI-level comparison |
| elf2dii.py, check_dii_inputs.py | Convert an ELF to DII input; check DII input for duplicate addresses |

When a difference is a legitimate architectural equivalence, the masking
rule is added to diff_files.py or compare_trace.py rather than editing logs.
