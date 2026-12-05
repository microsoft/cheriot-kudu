# Bugs and issues

Every RTL bug found is recorded with an id (KUDU-nnn), status, severity,
location, analysis against the specification and a reproducer. The status
in the summary table of each log is read by the test harness to classify
results (see [Directed tests](../tests/directed.md)).

## Bug logs

| Log | Ids | Source of the bugs |
|---|---|---|
| [bug_logs_1.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/bug_logs_1.md) | KUDU-001 – 050 | RTL review, 2026-10-12 to 2026-10-26 |
| [bug_logs_2.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/bug_logs_2.md) | KUDU-051 – 069 | Review rounds 2 and 3, tracer consistency |
| [bug_logs_3.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/bug_logs_3.md) | KUDU-070 – 077, DS10-1 – 3 | Asynchronous stress rounds 4–6, FPV of the fcov SVAs, debug-spec 1.0 review (round 10) |

From KUDU-010 onwards the reference is the CHERIoT Sail model
(cheriot-sail, branch dii-read-from-file); cheriot-ibex is secondary
evidence. RV32-mode behaviour is judged against the base sail-riscv model.

## Status

Snapshot of KUDU-001 to KUDU-077 as of 2026-12-04:

| Status | Count | Ids |
|---|---|---|
| Fixed | 68 | |
| Open | 2 | KUDU-019 (minstret never increments), KUDU-042 (mstatush not implemented) |
| Deferred | 3 | KUDU-043 (CDBG_CTRL has no effect), KUDU-045 (alt_err_event unused), KUDU-063 (TB memory model writes the tag on a failed SC.W) |
| Waived | 3 | KUDU-062 (trap MEPCC loses upper bits at PCC exponent ≥ 24), KUDU-072 (withdrawn interrupt still taken), KUDU-073 (withdrawn debug request still halts) |
| Not a bug | 1 | KUDU-060 (by design) |

The debug-spec 1.0 findings DS10-1 (dret leaves MPRV set) and DS10-2
(dcsr.ebreaks writable without S-mode) are fixed; DS10-3 (tinfo not
implemented) is a note only.

## Bug status lifecycle

```mermaid
stateDiagram-v2
  [*] --> Open: reproduced
  Open --> Fixed: RTL fix + test passes
  Open --> Deferred: fix postponed
  Open --> Waived: accepted behaviour / integration rule
  Open --> NotABug: by design
  Fixed --> [*]
```

A fixed bug keeps its directed test in the regression; if the test fails
again it is reported as FAIL, not XFAIL.

## Related records

- [fcov_bug_crosscheck.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/fcov_bug_crosscheck.md):
  for every bug, whether the coverage model would have exposed the scenario,
  and the coverage added as a result.
- [Integration issues](integration.md): rules the SoC integration must
  follow; two of them are the basis of the KUDU-072/073 waivers.
- Formal counterexamples: [Counterexamples and reviews](../formal/triage.md).
