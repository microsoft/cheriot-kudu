# Simulation environment

All simulation collateral lives under
[sim/](https://github.com/microsoft/cheriot-kudu/tree/main/sim). The short
user guide is
[sim/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/README.md);
§2 of the
[DV test plan](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/README.md)
describes the testbench organisation and the comparison flow in more detail.

## Directory map

| Path | Contents |
|---|---|
| [sim/tb](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tb) | Testbench: top level, memory models, statistics and branch logging |
| [sim/run](https://github.com/microsoft/cheriot-kudu/tree/main/sim/run) | Main VCS area: compile script, file lists, regression drivers |
| [sim/run_dii](https://github.com/microsoft/cheriot-kudu/tree/main/sim/run_dii) | DII (direct instruction injection) runs of archived ELFs, with accumulated coverage |
| [sim/run_ibex](https://github.com/microsoft/cheriot-kudu/tree/main/sim/run_ibex) | cheriot-ibex build and the golden traces used by the mini regression |
| [sim/verilator](https://github.com/microsoft/cheriot-kudu/tree/main/sim/verilator) | Verilator flow (no coverage) |
| [sim/fcov](https://github.com/microsoft/cheriot-kudu/tree/main/sim/fcov) | Functional coverage model (bind-based covergroups and SVAs) |
| [sim/tests](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests) | Test program sources, linker scripts and the stress generators |
| [sim/tests_2](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests_2) | Directed RTL-bug tests, one directory per test, and their shared harness |
| [sim/scripts](https://github.com/microsoft/cheriot-kudu/tree/main/sim/scripts) | Test build scripts and trace-comparison tools |
| [sim/testplan](https://github.com/microsoft/cheriot-kudu/tree/main/sim/testplan) | Test plan, directed-test plan, TestRIG plan, bug logs and integration issues |

## Simulation modes

| Mode | Memory model | Test image | Outputs |
|---|---|---|---|
| Plain | Verilog memory, 256 KB at 0x8000_0000 | .vhx | Instruction trace |
| DII (-dii) | Sparse C++ memory covering the full address space | .elf | Instruction trace and RVFI stream; stops after +RVFI_MAX packets |

## Pages in this section

- [Testbench](testbench.md): structure, memory map and plusargs.
- [Building and running tests](build-run.md): compile flags, test programs
  and trace comparison.
- [Regressions](regressions.md): the full, coverage and mini regressions.
- [DII and TestRIG flow](dii.md): replaying generated ELFs and comparing
  with Sail.
