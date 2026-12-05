# fv2 end-to-end proof

Documented in
[fv2/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/README.md).
The goal is to prove that kudu_top (KuduCfg1, CHERIoTEn = 1,
cheri_pmode_i = 1) is observationally (trace) equivalent to the serial
machine defined by cheriot-sail. The method follows the CHERIoT-Ibex formal
flow, adapted to Kudu's dual-issue, scoreboarded pipeline.

## Method

| Part | README § | Content |
|---|---|---|
| Toolchain and spec | §1, §8.1, [spec_build](https://github.com/microsoft/cheriot-kudu/tree/main/fv2/spec_build) | Sail model translated to SystemVerilog; deliberate deviations (§1.1), known Sail issues (§1.2), spec change log (§1.3); port history in [PORT_REPORT.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/spec_build/PORT_REPORT.md) |
| Spec interface | §2 | The sail_ibexspec module |
| Harness | §3, §4 | Micro-architecture facts used, abstraction function, follower and checks, environment assumptions (§4.4) |
| Stages | §5 | Bounded, inductive and liveness proofs; mutation testing |
| Soundness | §6 | Checklist and limitations (§6.1) |
| Running | §7, §8 | Layout and flow scripts (fv2/flow, fv2/check) |

## Stages

| Stage | Scope | Status |
|---|---|---|
| 1 | Bounded per-instruction checks (ALU, branch, jump, CJALR, load/store, CSR, mult/div, single and dual issue) | Done 2026-11-18; re-closed 2026-11-27 on the reviewed harness |
| 2 | Unbounded: invariants and step-ordered induction | Done 2026-11-24; re-closed 2026-11-27; re-closed at 2-cycle bus responses and with instruction-bus errors (E2E_IERR) 2026-12-02 |
| 3 | Liveness: no deadlock or livelock, interrupts taken, WFI wakes | Done 2026-11-28 (open items in §5.3); rerun with E2E_IERR in progress (round c3) |
| RV32 | CHERIoTEn = 0 build against the plain RV32 spec, stages 1–3 | Closed 2026-12-04 |
| Data-bus errors, revocation | E2E_DERR and E2E_REVOKE models | Bounded checking only (2026-11-30) |

## What the proof does not establish

From §6.1 (see the README for the full tables):

- CHERIoT mode only on the CHERIoT build; KuduCfg1 only, with the dcache and
  DesignWare multiplier disabled.
- No debug mode, dret, dcsr/dpc or triggers.
- Several CSRs out of scope (mtvec/mepc access divergence, mip, mstatush,
  counters, trigger/debug/PMP CSRs, cpuctrl).
- Fixed bus timing bounds per proof; no self-modifying code.
- Interrupt lines held until taken (matching integration issue INT-1).
- No memory model: store-to-load data flow is not checked end to end.
- Data-bus errors and revocation are only bounded-checked.
- Divider and multiplier datapaths are assumed inside the harness and proven
  separately ([Block proofs](blocks.md)).

Every result holds only under these assumptions.
