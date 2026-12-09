# Counterexamples and reviews

## Counterexample triage

[fv2/CEX_TRIAGE.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/CEX_TRIAGE.md)
tracks every counterexample from the fv2 end-to-end runs and the clean fcov
(fv1) runs. Each CEX gets one status:

| Status | Meaning |
|---|---|
| divergence | A real Kudu/Sail difference, accepted by decision; the comparison is relaxed (fv2/SPEC.md §4) |
| spec bug, fix pending | Kudu is correct and the Sail model is wrong; not yet fixed (fv2/SPEC.md §5) |
| fixed (spec deviation) | Kudu is correct and the spec was changed to match (fv2/SPEC.md §4) |
| fixed | A harness or spec bug, fixed |
| fixed, unverified | Fixed but not yet re-run |

Real RTL bugs found by formal are recorded in the bug logs (see
[Bugs and issues](../bugs/index.md)).

## Independent reviews of the FV environment

| Review | Date | Findings | Document |
|---|---|---|---|
| Review 1 | 2026-11-25 | 4 High, 4 Medium, 4 Low | [fv_review_1.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/fv_review_1.md) |
| Review 2 | 2026-11-26 | 1 High, 4 Medium, 3 Low | [fv_review_2.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/fv_review_2.md) |

The reviews audit assumptions, abstractions and vacuity. Their open gaps
are referenced from the limitation tables in fv2/README.md §6.1 (for
example "review 1 gap 5": no end-to-end memory model).
