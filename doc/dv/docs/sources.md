# Source document index

Every verification document in the repository, with a one-line summary.
Paths are relative to the repository root.

## Plans

| Document | Summary |
|---|---|
| [sim/testplan/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/README.md) | DV test plan: strategy, testbench organisation, coverage plan and goals, functional coverage organisation, release evidence |
| [sim/testplan/direct_tests.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/direct_tests.md) | Directed RTL-bug tests in sim/tests_2: harness, index, descriptions, results |
| [sim/testplan/TestRIG.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/TestRIG.md) | TestRIG templates, limitations, context-cross tests and coverage results |
| [sim/tests/isa_test_csr/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tests/isa_test_csr/README.md) | CSR architectural tests for both pmodes |

## Environment

| Document | Summary |
|---|---|
| [sim/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/README.md) | Pointer to the [testbench and simulation guide](https://microsoft.github.io/cheriot-kudu/sim/) |
| [sim/run/run_full_regression.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run/run_full_regression.py) | Full functional regression (docstring) |
| [sim/run/run_cov_regression.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run/run_cov_regression.py) | Coverage regression (docstring) |
| [sim/run_dii/run_dii_rvfi.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/run_dii/run_dii_rvfi.py) | DII replay of archived ELFs with coverage (docstring) |
| [sim/tests_2/common/kudu_test.py](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tests_2/common/kudu_test.py) | Directed-test harness and verdict classification |

## Coverage

| Document | Summary |
|---|---|
| [sim/fcov/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/fcov/README.md) | Functional coverage model: groups, sampling, checks, illegal bins, bug-driven coverage |
| [sim/fcov/COVERAGE_CHANGES.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/fcov/COVERAGE_CHANGES.md) | Record of coverage-model corrections and the instruction-context crosses |
| [sim/testplan/fcov_bug_crosscheck.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/fcov_bug_crosscheck.md) | Cross-check of every bug against the coverage model, and the resulting additions |

## Formal

| Document | Summary |
|---|---|
| [fv1/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv1/README.md) | JasperGold property flows: design assertions, fcov SVAs, FIFO blocks; results and limits |
| [fv2/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/README.md) | End-to-end Sail-to-Kudu proof: goal, harness, assumptions, stages, soundness and limitations (entry point) |
| [fv2/METHOD.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/METHOD.md) | fv2 method details: environment assumptions, fetch model, arithmetic lemmas, stage 2, mutation testing and stage 3 methods |
| [fv2/SPEC.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/SPEC.md) | fv2 toolchain and Sail spec: deviations, known issues, change log, building |
| [fv2/VARIANTS.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/VARIANTS.md) | fv2 build variants (bus timing, bus errors, revocation, RV32, pmode 0, KuduCfg2/3) |
| [fv2/RESULTS.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/RESULTS.md) | Dated fv2 results per configuration and stage, mutation tables |
| [fv2/RUNNING.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/RUNNING.md) | Running the fv2 flow: run directories, templates, job sizes |
| [fv2/CEX_TRIAGE.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/CEX_TRIAGE.md) | Status of every formal counterexample |
| [fv2/fv_review_1.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/fv_review_1.md), [fv2/fv_review_2.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/fv_review_2.md) | Gap reviews of the fv2 harness |
| [fv2/dcache/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/dcache/README.md) | Data-cache block proofs |
| [fv2/mult/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/mult/README.md) | Multiplier lemma proofs (LEC and JasperGold) |
| [fv2/mut/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/mut/README.md) | RTL mutation batches |
| [fv2/spec_build/PORT_REPORT.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/spec_build/PORT_REPORT.md) | Historical record of porting the Sail spec to SystemVerilog |

## Bugs and issues

| Document | Summary |
|---|---|
| [sim/testplan/bug_logs_1.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/bug_logs_1.md) | KUDU-001 – 050 |
| [sim/testplan/bug_logs_2.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/bug_logs_2.md) | KUDU-051 – 069 |
| [sim/testplan/bug_logs_3.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/bug_logs_3.md) | KUDU-070 – 077 and the debug-spec 1.0 findings |
| [sim/testplan/integration_issues.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/integration_issues.md) | Waived behaviour that the SoC integration must allow for |
