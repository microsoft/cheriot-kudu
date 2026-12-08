# fv2 end-to-end proof

Documented in
[fv2/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/README.md).
The goal is to prove that kudu_top (KuduCfg1, CHERIoTEn = 1,
cheri_pmode_i = 1; also KuduCfg2, KuduCfg3 and the CHERIoTEn = 0
build) is observationally (trace) equivalent to the serial machine defined by cheriot-sail. The method follows the CHERIoT-Ibex formal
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

## Status

This is the only place where the fv2 status is kept. The README records the
results behind each entry (§4.4 variants, §5 stage results, §6.1 scope).
Every result holds only under the assumptions and limitations of README §4.4
and §6.1. "Closed" means no counterexample: every assertion proven, or
undetermined at the required depth, with every cover hit.

Last updated 2026-12-08.

| Configuration / build | Stage 1 (bounded) | Stage 2 (induction) | Stage 3 (liveness) |
|---|---|---|---|
| KuduCfg1, default | Closed 2026-11-18; re-closed 2026-11-27 on the reviewed harness | Closed 2026-11-24; re-closed 2026-11-27 (round r10) and on the current harness in round c3 (2026-12-04..06) | Closed 2026-11-28; re-closed in round c3 (3a clean, 3b all lemmas, 3c 4/4 mutants killed) |
| KuduCfg1, E2E_IERR (instruction-bus errors) | Closed 2026-12-02 | Closed 2026-12-02 at 2-cycle bus responses, re-confirmed at 1-cycle responses | Closed in round c3 (2026-12-04..06) |
| KuduCfg1, CHERIoTEn = 0 (plain RV32 spec) | Closed 2026-12-04 | Closed 2026-12-04 | Closed 2026-12-04 |
| KuduCfg2 (E2E_CFG2), default and E2E_IERR | Closed 2026-12-06 (covers 48/48) | Closed 2026-12-07 | Closed 2026-12-08 |
| KuduCfg3 (E2E_CFG3), default | Closed 2026-12-08 (covers 48/48) | Closed 2026-12-08 | In progress: step and 3a clean; 3b and 3c running |
| KuduCfg3 (E2E_CFG3), E2E_IERR | Closed 2026-12-08 (covers 48/48) | In progress: no counterexample so far | Not started |
| Data-bus errors (E2E_DERR), revocation (E2E_REVOKE) | Bounded checking only (2026-11-30) | Deferred | Deferred |

Other milestones:

| Date | Item |
|---|---|
| 2026-11-25 | Review 1 harness fixes ([fv_review_1.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/fv_review_1.md)) |
| 2026-11-26 | A (atomics) and B (bit-manipulation) extensions brought into scope |
| 2026-11-29 | Mutation batch 3: reversed fixes of real Kudu bugs (README §5.2) |
| 2026-11-30 | Mutation batch 4 (KUDU-002/008/051/052), caught under the E2E_DERR and E2E_REVOKE models |

## What the proof does not establish

The scope limits and open items are listed only in
[README §6.1](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/README.md)
and §4.4 (environment assumptions), so that they do not go stale here.
