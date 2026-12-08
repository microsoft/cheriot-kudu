# Writing tests

The environment runs four kinds of test program:

| Kind | Where | Checked by | Page |
|---|---|---|---|
| Hand-written tests (ISA tests, CSR tests, debug tests, CoreMark, hello_world) | [sim/tests](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests) | Self-checking UART output, and a trace diff against cheriot-ibex | [Hand-written tests](manual.md) |
| riscv-tests (rv32ui, zba, zbb, zbc, zbs, ua) | Pre-built images in **sim/run/bin**, converted by **sim/scripts/conv_riscv_test.sh** | tohost pass/fail | [Hand-written tests](manual.md#riscv-tests) |
| Directed RTL-bug and coverage tests | [sim/tests_2](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests_2) | Self-checking; failing checks are mapped to bug ids | [Directed test harness](directed.md) |
| Random tests: stress_rand and TestRIG | [sim/tests/stress_rand](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests/stress_rand); TestRIG repository | Checksum invariant (stress_rand); RVFI comparison with Sail (TestRIG) | [Random tests and TestRIG](random.md) |

What each kind is for, and how they cover the design between them, is in
the verification document's
[Test plan](https://microsoft.github.io/cheriot-kudu/dv/tests/).

## Choosing where to put a new test

- **A quick experiment or a new feature test** that you will check by eye
  or against cheriot-ibex: a hand-written test in **sim/tests**.
- **A test for an RTL bug or a coverage hole** that must be self-checking
  and stay in the regression: a directed test in **sim/tests_2**. The
  harness builds it, runs it in several configurations and gives a verdict.
- **Random instruction coverage** against the reference model: TestRIG.
- **Random asynchronous stimulus** (interrupts, debug requests, bus
  errors), which the Sail model cannot check: stress_rand.

## Toolchains

| Program type | Compiler | Set in |
|---|---|---|
| CHERIoT | CHERIoT LLVM clang (-mcpu=cheriot -mabi=cheriot) | LLVM_HOME in [sim/scripts/common_setup.sh](https://github.com/microsoft/cheriot-kudu/blob/main/sim/scripts/common_setup.sh) |
| RV32 | riscv-gnu gcc (riscv64-unknown-elf-gcc, -march=rv32imac_zicsr) | GCC_HOME in the same file |

objcopy and objdump come from the GCC installation for both. Edit
common_setup.sh to point at your own installations; the CHERIoT LLVM
toolchain is available from the
[CHERIoT-Platform](https://github.com/CHERIoT-Platform/llvm-project)
project.

**bin2vhx64.pl** converts the raw binary to the .vhx format the testbench
loads: one 64-bit hexadecimal word per line, starting at 0x8000_0000.
