# Verification strategy

The strategy is defined in §1 and §3 of the
[DV test plan](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/README.md).
It combines three complementary methods; none replaces the others.

```mermaid
flowchart LR
  subgraph SIM[Coverage-driven differential simulation]
    D[Directed tests<br/>sim/tests, sim/tests_2]
    R[TestRIG random tests]
    S[Stress tests<br/>irq, debug, bus errors]
  end
  subgraph FV[Formal verification]
    F1[fv1: design and fcov SVAs]
    F2[fv2: Sail-to-Kudu<br/>trace equivalence]
  end
  P[FPGA / emulation<br/>CHERIoT-SAFE]
  SIM --> C[(Coverage database)]
  SIM --> B[Bug logs]
  FV --> B
  P --> B
  B --> T[Directed regression test<br/>per reproducible bug]
  T --> SIM
```

| Method | Primary purpose | Evidence required |
|---|---|---|
| Functional-coverage-driven simulation with TestRIG and Sail | Explore architectural behaviour and implementation scenarios with directed and generated programs | Matching architectural traces, checked termination, no unexpected assertion or illegal-bin hits, reproducible coverage |
| End-to-end FV: Sail/RTL architectural trace equivalence | Show that the RTL refines the ISA model for all executions within explicit assumptions | Reviewed correspondence, assumptions and proof decomposition; completed obligations; no unexplained inconclusive results |
| FPGA/emulation with CHERIoT-SAFE | Run complete systems and realistic software over long runs with Kudu or Ibex | Repeatable boot, software and peripheral tests; investigated discrepancies |

## Simulation loop

1. Derive tests and generator constraints from architectural requirements and
   uncovered functional scenarios.
2. Run the same architectural stimulus on Kudu and on the reference (the
   CHERIoT Sail model, or cheriot-ibex golden traces).
3. Compare ordered architectural observations, not cycle timing.
4. Diagnose mismatches and assertion failures; keep and reduce the
   reproducer.
5. Review coverage holes; add stimulus or justify an exclusion. Keep every
   resolved bug as a regression test.

Sail is the architectural reference. cheriot-ibex comparisons are useful
additional evidence but not an independent specification.

## Formal verification

- **fv1**: JasperGold FPV of the design assertions and of every SVA in the
  functional coverage model. See [fv1 property flows](formal/fv1.md).
- **fv2**: end-to-end Sail-to-Kudu trace equivalence, adapted from the
  CHERIoT-Ibex formal flow to Kudu's dual-issue, scoreboarded pipeline. See
  [fv2 end-to-end proof](formal/fv2.md).

Assertion proofs (fv1) are complementary evidence; they are not trace
equivalence.

## FPGA and system software

[CHERIoT-SAFE](https://github.com/CHERIoT-Platform/cheriot-safe) can be built
with either Kudu or Ibex (its -conf2 selector picks Kudu with a 65-bit data
interface). The planned system campaigns cover boot and reset, CHERIoT RTOS
applications, compartment transitions and capability faults,
allocation/revocation stress, interrupt-heavy workloads, debug, peripheral
I/O and long runs. FPGA results are recorded separately from simulation
coverage.

## Draft sign-off gates

From §3.3 of the test plan (proposed, for review):

| Area | Goal |
|---|---|
| Architectural comparison | Zero unexplained mismatches; non-empty traces over the agreed interval |
| Functional coverage | 100 % of applicable legal bins and required crosses per build and configuration, after reviewed exclusions |
| Code coverage | 100 % of reachable line, branch and FSM; every residual condition/toggle hole justified |
| Assertions and illegal bins | Zero unexplained failures; activation (non-vacuity) shown for required checks |
| Formal | All release-required obligations proved within reviewed assumptions; bounded or inconclusive results reported separately |
| System/FPGA | Required software and platform campaigns pass on the declared configurations |
| Reproducibility | Every failure reproducible from preserved artifacts; fixed bugs kept in the regression |
| Exceptions | Every exclusion has a rationale, evidence, owner and review record |

Features that Kudu does not implement (for example PMP) are scoped out
explicitly; see the design document's
[Unsupported features](https://microsoft.github.io/cheriot-kudu/design/architecture/unsupported/) page.
