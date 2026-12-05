# Formal verification

Formal work is split into two independent areas, both using Cadence
JasperGold:

| Area | Directory | What it proves | Status |
|---|---|---|---|
| fv1: property flows | [fv1](https://github.com/microsoft/cheriot-kudu/tree/main/fv1) | Design assertions and every SVA of the functional coverage model, on kudu_top; FIFO block proofs | All asserts proven except one waived CEX (INT-3) |
| fv2: end-to-end | [fv2](https://github.com/microsoft/cheriot-kudu/tree/main/fv2) | Trace equivalence of kudu_top with the cheriot-sail model, plus block proofs of the dcache, multiplier and divider | Stages 1–3 closed under stated assumptions; work in progress |

```mermaid
flowchart TB
  subgraph fv1[fv1: FPV]
    A1[fv_kudu.tcl<br/>design assertion groups]
    A2[fv_kudu_fcov.tcl<br/>fcov SVAs + helper lemmas]
    A3[FIFO block proofs]
  end
  subgraph fv2[fv2: end-to-end]
    S0[Sail spec to SV<br/>spec_build] --> S1[Stage 1<br/>bounded]
    S1 --> S2[Stage 2<br/>induction]
    S2 --> S3[Stage 3<br/>liveness]
    L[Block lemmas:<br/>mult, div, dcache] --> S2
    M[Mutation batches] -.checks.-> S1
  end
  fv1 --> BUGS[Bug logs]
  fv2 --> CEX[CEX_TRIAGE.md] --> BUGS
```

Neither area is part of the simulation regression.

## Pages in this section

- [fv1 property flows](fv1.md)
- [fv2 end-to-end proof](fv2.md)
- [Block proofs and mutation](blocks.md)
- [Counterexamples and reviews](triage.md)
