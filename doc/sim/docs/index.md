# CHERIoT-Kudu simulation environment

This document is the user guide for the CHERIoT-Kudu simulation environment
under [sim/](https://github.com/microsoft/cheriot-kudu/tree/main/sim): the
testbench, how to write and build test programs, how to compile and run
simulations with VCS or Verilator, how to debug with Verdi, and how to run
regressions and collect coverage.

The other CHERIoT-Kudu documents cover the rest:

| Document | Content |
|---|---|
| [Design document](https://microsoft.github.io/cheriot-kudu/design/) | Micro-architecture of the core |
| [Integration guide](https://microsoft.github.io/cheriot-kudu/integration/) | Ports, bus protocols, memory-map requirements and configuration of kudu_top |
| [Verification document](https://microsoft.github.io/cheriot-kudu/dv/) | Verification strategy, test plans, coverage model, formal flows, bug logs and status |

## Testbench at a glance

![Testbench block diagram](img/tb.svg)

**tb_kudu_top** instantiates the core (**kudu_top**) and a single memory
model (**data_mem_model**) that serves both bus interfaces, the revocation
map port, the memory-mapped test registers and the UART. The core's
**tracer** writes an instruction trace of every run; verification works by
comparing that trace (or the RVFI stream) against a golden model. See
[Testbench design](tb/index.md).

## Directory map

| Path | Contents |
|---|---|
| [sim/tb](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tb) | Testbench: top level, memory and bus models, sparse memory, statistics |
| [sim/run](https://github.com/microsoft/cheriot-kudu/tree/main/sim/run) | Main VCS area: **vcscomp**, file lists, **runverdi**, regression drivers, test images in **bin/** and **mini_bin/** |
| [sim/run_dii](https://github.com/microsoft/cheriot-kudu/tree/main/sim/run_dii) | DII runs of archived TestRIG ELFs, with accumulated coverage |
| [sim/run_ibex](https://github.com/microsoft/cheriot-kudu/tree/main/sim/run_ibex) | cheriot-ibex build of the same testbench, and its golden traces |
| [sim/verilator](https://github.com/microsoft/cheriot-kudu/tree/main/sim/verilator) | Verilator flow |
| [sim/fcov](https://github.com/microsoft/cheriot-kudu/tree/main/sim/fcov) | Functional coverage model (bind-based covergroups and assertions) |
| [sim/tests](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests) | Hand-written test programs, start-up code, linker scripts, random stress generators |
| [sim/tests_2](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests_2) | Directed RTL-bug tests and their Python harness |
| [sim/scripts](https://github.com/microsoft/cheriot-kudu/tree/main/sim/scripts) | Test build scripts and trace-comparison tools |
| [sim/testplan](https://github.com/microsoft/cheriot-kudu/tree/main/sim/testplan) | Test plans and bug logs (summarised in the verification document) |

## Quick start

```
# Build a test program (copies bin/isa_test1.vhx and .elf into sim/run/bin)
cd sim/tests
../scripts/build_test.sh isa_test1

# Compile the testbench (builds ./simv and ./simv32) and run the test
cd ../run
./vcscomp
./simv +TEST=isa_test1
```

The run prints the test's UART output and ends with
"TB> Simulation stopped by UART request". The instruction trace is in
**trace_kudu_core.log** and the waveform in **tb_kudu_top.fsdb**.

!!! note "Site setup"
    Tool and compiler paths are site-specific. Compiler locations are set in
    [sim/scripts/common_setup.sh](https://github.com/microsoft/cheriot-kudu/blob/main/sim/scripts/common_setup.sh),
    and the VCS, Verdi and urg versions in
    [sim/run_dii/load_module_vcs](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run_dii/load_module_vcs).
    The regression drivers dispatch their compile and simulation jobs through
    the site's **submit -i** LSF wrapper; change that call to run them
    elsewhere.

## Pages

- [Testbench design](tb/index.md): structure, [simulation modes](tb/modes.md),
  [address map](tb/address-map.md),
  [defines and plusargs](tb/control.md),
  [outputs and end of test](tb/outputs.md).
- [Writing tests](tests/index.md): [hand-written tests](tests/manual.md),
  the [directed test harness](tests/directed.md),
  [random tests and TestRIG](tests/random.md).
- [Building and running](run/index.md) with [VCS](run/vcs.md) or
  [Verilator](run/verilator.md).
- [Debugging with Verdi](debug.md).
- [Regressions and coverage](regress/index.md).
