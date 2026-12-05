# CHERIoT-Kudu verification

This document is the entry point to the design verification (DV) of
CHERIoT-Kudu. It summarises the strategy, the environments, the test and
coverage plans, the formal work, the bug records and the current status, and
links to the detailed source documents in the repository. The source
documents remain authoritative; these pages are an index and a summary.

The micro-architecture is described in the companion
[CHERIoT-Kudu design document](https://microsoft.github.io/cheriot-kudu/design/).

## Verification at a glance

| Method | What it gives | Where |
|---|---|---|
| Differential simulation | Kudu traces compared with cheriot-ibex golden traces and the CHERIoT Sail model (TestRIG) | [Simulation environment](env/index.md), [Test plan](tests/index.md) |
| Directed RTL-bug tests | One self-checking test per reproducible bug, kept as regression | [Directed tests](tests/directed.md) |
| Functional and code coverage | Bind-based covergroups and SVAs, VCS code coverage on the DUT | [Coverage](coverage/index.md) |
| Formal property verification | JasperGold proofs of the design assertions and every coverage-model SVA | [fv1 property flows](formal/fv1.md) |
| End-to-end formal | Sail-to-Kudu trace equivalence, bounded, inductive and liveness stages | [fv2 end-to-end proof](formal/fv2.md) |
| FPGA/emulation | System software on CHERIoT-SAFE (planned) | [Verification strategy](strategy.md) |

## Current status

Snapshot as of 2026-12-04; see [Status and next steps](status.md) for details.

| Item | Status |
|---|---|
| Full regression (345 runs) | 338 PASS, 7 XFAIL (open or deferred bugs), 0 FAIL |
| Bugs KUDU-001 to KUDU-077 | 68 fixed, 2 open, 3 deferred, 3 waived, 1 not a bug |
| fcov SVAs (fv1) | All proven on KuduCfg1, both pmodes, except one waived CEX (INT-3) |
| End-to-end FV (fv2) | Stages 1–3 closed for KuduCfg1 under stated assumptions; RV32 build closed; round c3 in progress |

## How this document is organised

- **Verification strategy**: the three complementary methods and the draft
  sign-off gates.
- **Simulation environment**: the testbench, building and running tests,
  regressions and the DII/TestRIG flow.
- **Test plan**: directed tests and TestRIG random tests.
- **Coverage**: the functional coverage model and how coverage is collected.
- **Formal verification**: the fv1 property flows, the fv2 end-to-end proof,
  block proofs, mutation testing, counterexample triage and the FV reviews.
- **Bugs and issues**: the bug logs and the integration issues.
- **Status and next steps**: the current results and the open work.
- **Source document index**: every source document, with a one-line summary.

## Related resources

- Design document: [microsoft.github.io/cheriot-kudu/design](https://microsoft.github.io/cheriot-kudu/design/)
- Repository: [github.com/microsoft/cheriot-kudu](https://github.com/microsoft/cheriot-kudu)
- CHERIoT Sail model: [CHERIoT-Platform/cheriot-sail](https://github.com/CHERIoT-Platform/cheriot-sail)
- TestRIG: [CHERIoT-Platform/TestRIG](https://github.com/CHERIoT-Platform/TestRIG/tree/dii-read-from-file)
- FPGA platform: [cheriot-safe](https://github.com/CHERIoT-Platform/cheriot-safe)
