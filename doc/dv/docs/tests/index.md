# Test plan

The test plan is
[sim/testplan/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/README.md).
It defines the strategy (§1), the TestRIG and testbench organisation (§2),
the coverage plan, campaign matrix and feature-to-evidence plan (§3), the
organisation and detailed goals of the functional coverage model (§4) and
the release evidence package (§5).

## Test sources

| Source | Location | Checking | Plan |
|---|---|---|---|
| ISA and CHERIoT directed programs (isa_test1/1a/2/2a/3, cheri_test1, rv32_test1, hello_world, dbg_test1) | [sim/tests](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests) | Trace match against cheriot-ibex golden traces | Test plan §2.2 |
| CSR architectural tests (isa_test_csr, rv32_test_csr) | [sim/tests/isa_test_csr](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests/isa_test_csr) | Self-checking UART verdict | [README](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tests/isa_test_csr/README.md) |
| Data-cache test (rv32_test_dcache) and step_exec | [sim/tests](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests) | Self-checking | Test plan §2.2 |
| CoreMark (CHERIoT and RV32) | [sim/tests/coremark](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests/coremark) | Trace match against cheriot-ibex | Test plan §2.2 |
| riscv-tests (rv32ui, zba, zbb, zbc, zbs, ua) | converted by sim/scripts/conv_riscv_test.sh | Self-checking through tohost | Test plan §2.2 |
| Directed RTL-bug and coverage tests | [sim/tests_2](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests_2) | Self-checking, mapped to KUDU ids | [Directed tests](directed.md) |
| Self-checking random stress (stress_rand) | [sim/tests/stress_rand](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests/stress_rand) | Checksum invariant under irq, debug, wait states and bus errors | [TestRIG.md §4.2](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/TestRIG.md) |
| TestRIG random programs | TestRIG repository, replayed in [sim/run_dii](https://github.com/microsoft/cheriot-kudu/tree/main/sim/run_dii) | RVFI comparison with the Sail model | [Random tests (TestRIG)](testrig.md) |

## Which test covers what

The feature-to-evidence matrix (test plan §3.2) maps each feature area to
its simulation, coverage and formal evidence. In short:

- **Architectural correctness of generated code**: TestRIG against Sail.
- **Asynchronous events** (interrupts, debug requests, bus errors), which
  Sail cannot model: stress_rand and the directed tests.
- **Every reproducible bug**: a directed test in sim/tests_2, kept in the
  bug regression.
- **Coverage holes** left by the campaigns: the rtl_cov_* directed tests and
  the context-cross tests (TestRIG.md §4).
