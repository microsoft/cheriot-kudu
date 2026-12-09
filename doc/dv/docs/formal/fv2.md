# fv2 end-to-end proof

Documented in
[fv2/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/README.md) (entry point), with
[METHOD.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/METHOD.md), [SPEC.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/SPEC.md),
[VARIANTS.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/VARIANTS.md), [RESULTS.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/RESULTS.md) and [RUNNING.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/RUNNING.md).
The goal is to prove that kudu_top (KuduCfg1, CHERIoTEn = 1,
cheri_pmode_i = 1; also KuduCfg2, KuduCfg3, the CHERIoTEn = 0 build and the
CHERIoTEn = 1 build run with cheri_pmode_i = 0) is observationally (trace) equivalent to the serial machine defined by cheriot-sail. The method follows the CHERIoT-Ibex formal
flow, adapted to Kudu's dual-issue, scoreboarded pipeline.

## Method

| Part | Where | Content |
|---|---|---|
| Toolchain and spec | [SPEC.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/SPEC.md) §1-§7, [spec_build](https://github.com/microsoft/cheriot-kudu/tree/main/fv2/spec_build) | Sail model translated to SystemVerilog; deliberate deviations (SPEC.md §4), known Sail issues (§5), spec change log (§6), building the toolchain and spec (§7); port history in [PORT_REPORT.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/spec_build/PORT_REPORT.md) |
| Spec interface | README §2 | The sail_ibexspec module |
| Harness | README §3, §4; [METHOD.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/METHOD.md) §1-§3 | Micro-architecture facts used, abstraction function, follower and checks (README §4.1-§4.3); environment assumptions (METHOD.md §1), fetch model (§2), arithmetic lemmas (§3) |
| Build variants | [VARIANTS.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/VARIANTS.md) | Bus timing, E2E_IERR, E2E_DERR, E2E_REVOKE, E2E_RV32, E2E_PMODE0, E2E_CFG2, E2E_CFG3 |
| Stages | README §5; [METHOD.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/METHOD.md) §4-§6 | Bounded, inductive and liveness proofs; mutation testing (stage 2 method METHOD.md §4, mutation §5, stage 3 §6) |
| Results | [RESULTS.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/RESULTS.md) | Dated results per configuration and stage; mutation tables |
| Soundness | README §6 | Checklist and limitations (§6.1) |
| Running | README §7, [RUNNING.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/RUNNING.md) | Layout and flow scripts (fv2/flow, fv2/check) |

## Status

This is the only place where the fv2 status is kept. RESULTS.md records the
results behind each entry, VARIANTS.md the build variants, and README §6.1
the scope. Every result holds only under the assumptions and limitations of
METHOD.md §1, VARIANTS.md and README §6.1. "Closed" means no counterexample:
every assertion proven, or undetermined at the required depth, with every
stage-1 cover hit or shown unreachable in that build (for example the capability load/store covers in
the plain RV32 builds; RESULTS.md lists each case). One exception:
Cov_FetchExc in the plain RV32 builds has no fetch-error source; it is
proven unreachable on KuduCfg2 and undetermined at depth 17-25 elsewhere. The stage-3
Cov_Live_* covers are reachability witnesses for the bounds, and many are
not yet hit (METHOD.md §6.7, README §6.1; RESULTS.md §3.3).

Last updated 2026-12-09. The builds checked against the plain RV32 spec
(CHERIoTEn = 0, and E2E_PMODE0) cannot be combined with E2E_IERR: that spec
has no instruction-bus-error hook.

"Default" means the CHERIoT build (CHERIoTEn = 1) running in CHERIoT mode
(cheri_pmode_i = 1), checked against the CHERIoT spec. E2E_IERR rows are the
same build with instruction-bus errors enabled. "pmode 0" is the same
CHERIoT build with cheri_pmode_i = 0; "RV32" is the CHERIoTEn = 0 build.
Both are checked against the plain RV32 spec.

Summary:

| Configuration | Build | Stage 1 | Stage 2 | Stage 3 |
|---|---|---|---|---|
| KuduCfg1 | default (pmode = 1), E2E_IERR, RV32, pmode 0 | Closed | Closed | Closed |
| KuduCfg2 | default (pmode = 1), E2E_IERR | Closed | Closed | Closed |
| KuduCfg2 | pmode 0 | Closed | Closed | Deferred |
| KuduCfg2 | RV32 | Closed | Closed | Deferred |
| KuduCfg3 | default (pmode = 1), E2E_IERR | Closed | Closed | Paused |
| KuduCfg3 | pmode 0 | Closed | Closed | Deferred |
| KuduCfg3 | RV32 | Closed | Closed | Deferred |
| KuduCfg1 | E2E_DERR, E2E_REVOKE | Bounded only | Deferred | Deferred |

Detail (dates and run rounds):

| Configuration / build | Stage 1 (bounded) | Stage 2 (induction) | Stage 3 (liveness) |
|---|---|---|---|
| KuduCfg1, default (pmode = 1) | Closed 2026-11-18; re-closed 2026-11-27 on the reviewed harness | Closed 2026-11-24; re-closed 2026-11-27 (round r10) and on the current harness in round c3 (2026-12-04..06) | Closed 2026-11-28; re-closed in round c3 (3a clean, 3b all lemmas, 3c 4/4 mutants killed) |
| KuduCfg1, E2E_IERR (instruction-bus errors) | Closed 2026-12-02 | Closed 2026-12-02 at 2-cycle bus responses, re-confirmed at 1-cycle responses | Closed in round c3 (2026-12-04..06) |
| KuduCfg1, CHERIoTEn = 0 (plain RV32 spec) | Closed 2026-12-04 | Closed 2026-12-04 | Closed 2026-12-04 |
| KuduCfg2 (E2E_CFG2), default (pmode = 1) and E2E_IERR | Closed 2026-12-06 (covers 48/48) | Closed 2026-12-07 | Closed 2026-12-08 |
| KuduCfg1, CHERIoTEn = 1 with cheri_pmode_i = 0 (E2E_PMODE0, plain RV32 spec) | Closed 2026-12-08 | Closed 2026-12-08 | Closed 2026-12-08 |
| KuduCfg2, CHERIoTEn = 1 with cheri_pmode_i = 0 (E2E_CFG2 + E2E_PMODE0, plain RV32 spec) | Closed 2026-12-08 | Closed 2026-12-08 | Deferred |
| KuduCfg2, CHERIoTEn = 0 (E2E_CFG2 + E2E_RV32) | Closed 2026-12-09 | Closed 2026-12-09 | Deferred |
| KuduCfg3 (E2E_CFG3), default (pmode = 1) | Closed 2026-12-08 (covers 48/48) | Closed 2026-12-08 | Paused 2026-12-08: step and 3a clean; 3b 56 of 58 lemmas proven (Live_R_TrsvSp by the step run, Live_D_HdMul open); 3c TrvkStuck killed, rest not run |
| KuduCfg3 (E2E_CFG3), E2E_IERR | Closed 2026-12-08 (covers 48/48) | Closed 2026-12-08 | Paused 2026-12-08: step and 3a clean; 3b and 3c not finished |
| KuduCfg3, CHERIoTEn = 1 with cheri_pmode_i = 0 (E2E_CFG3 + E2E_PMODE0, plain RV32 spec) | Closed 2026-12-09 | Closed 2026-12-09 | Deferred |
| KuduCfg3, CHERIoTEn = 0 (E2E_CFG3 + E2E_RV32) | Closed 2026-12-09 | Closed 2026-12-09 | Deferred |
| Data-bus errors (E2E_DERR), revocation (E2E_REVOKE) | Bounded checking only (2026-11-30) | Deferred | Deferred |

Other milestones:

| Date | Item |
|---|---|
| 2026-11-25 | Review 1 harness fixes ([fv_review_1.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/fv_review_1.md)) |
| 2026-11-26 | A (atomics) and B (bit-manipulation) extensions brought into scope |
| 2026-11-29 | Mutation batch 3: reversed fixes of real Kudu bugs (METHOD.md §5, RESULTS.md §15.4) |
| 2026-11-30 | Mutation batch 4 (KUDU-002/008/051/052), caught under the E2E_DERR and E2E_REVOKE models |

## What the proof does not establish

The scope limits and open items are listed only in
[README §6.1](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/README.md)
and [METHOD.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/METHOD.md) §1 (environment assumptions), with the variant-specific assumptions in
[VARIANTS.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/VARIANTS.md), so that they do not go stale here.
