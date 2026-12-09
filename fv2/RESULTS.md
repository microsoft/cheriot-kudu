# Kudu fv2: results history

The dated record of every fv2 result: runs, rounds, job IDs, depths, run
times, memory peaks and proof counts. The current status of each
configuration is kept only in doc/dv/docs/formal/fv2.md; the method behind
each run is in [README.md](README.md) and [VARIANTS.md](VARIANTS.md).

Notation:

- Run directories are under $E2E_TOOLS/kudu_e2e/ unless a path is given.
- Run names are the run-directory names (or their prefixes).
- Job IDs are LSF job numbers.
- res.txt statuses are explained in [RUNNING.md](RUNNING.md) §3-§5.

Contents:

- §1 Summary
- §2 Scope decisions and harness milestones
- §3 KuduCfg1, default build
- §4 KuduCfg1, E2E_IERR
- §5 KuduCfg1, bus-timing variants
- §6 KuduCfg1, E2E_DERR and E2E_REVOKE (bounded)
- §7 KuduCfg1, CHERIoTEn = 0 (E2E_RV32)
- §8 KuduCfg1, pmode 0 (E2E_PMODE0)
- §9 KuduCfg2, default and E2E_IERR
- §10 KuduCfg2, pmode 0 (E2E_CFG2 + E2E_PMODE0)
- §11 KuduCfg2, CHERIoTEn = 0 (E2E_CFG2 + E2E_RV32)
- §12 KuduCfg3, default and E2E_IERR
- §13 KuduCfg3, pmode 0 and CHERIoTEn = 0
- §14 Arithmetic lemma proofs
- §15 Mutation testing

## 1. Summary

"Default" means the CHERIoT build in CHERIoT mode (CHERIoTEn = 1,
cheri_pmode_i = 1). E2E_PMODE0 is that build with cheri_pmode_i = 0, and
E2E_RV32 is CHERIoTEn = 0; both are checked against the plain RV32 spec.

| Build | Stage | Result | Runs | Date |
|---|---|---|---|---|
| KuduCfg1 default | 1 | closed; re-closed with A and B | jobs 047761391, 047761525, 047761539, 047761523 | 2026-11-18; 2026-11-27 |
| KuduCfg1 default | 2 | closed (825 properties); re-closed with A and B, and on the current harness | s2fin7[0-3]_20261124_054458, s2r7l1, s2r7l2, s2bmc31/32/33; c3_20261204_1520d_* | 2026-11-24; 2026-11-27; 2026-12-06 |
| KuduCfg1 default | 3 | closed; re-closed on the current harness | s3bmc_20261127_162144, s3base_Iss_20261128_192051; c3_20261204_1520d_* | 2026-11-28; 2026-12-06 |
| KuduCfg1 E2E_IERR | 1, 2 | closed (stage 2 at RSP = 2, re-confirmed at 1, and at DGNT_MAX = 2) | s1a, s1c, ck1, ck2, dg2 | 2026-12-02; 2026-12-03 |
| KuduCfg1 E2E_IERR | 3 | closed | c3_20261204_1520i_*, i_s3c_cpx2 | 2026-12-06 |
| KuduCfg1 E2E_DERR, E2E_REVOKE | 1 (bounded) | bounded checking only; stages 2-3 deferred | batch4 deep hunts | 2026-11-30; deferred 2026-12-06 |
| KuduCfg1 E2E_RV32 | 1-3 | closed | rv32_h_* | 2026-12-04 |
| KuduCfg1 E2E_PMODE0 | 1-3 | closed | pmode0_20261208: p0_*, p0r2_* | 2026-12-08 |
| KuduCfg2 default | 1-3 | closed | cfg2_20261206: c2_*, c2_tx_*, c2_s3b2 | stage 1 2026-12-06..07; stages 2-3 2026-12-07 |
| KuduCfg2 E2E_IERR | 1-3 | closed | cfg2_20261206: c2i_*, c2i_tx_* | stage 2 2026-12-07; stage 3 2026-12-08 |
| KuduCfg2 E2E_PMODE0 | 1-2 | closed; stage 3 deferred | cfg2pm0_20261208: q2_* | 2026-12-08 |
| KuduCfg2 E2E_RV32 | 1-2 | closed; stage 3 deferred | cfg2rv32_20261208: r2_* | 2026-12-09 |
| KuduCfg3 default | 1-2 | closed; stage 3 paused | cfg3_20261207: c3_* | 2026-12-08 |
| KuduCfg3 E2E_IERR | 1-2 | closed; stage 3 paused | cfg3_20261207: c3i_* | 2026-12-08 |
| KuduCfg3 E2E_PMODE0 | 1-2 | closed; stage 3 deferred | cfg3pm0_20261208: p3_* | 2026-12-09 |
| KuduCfg3 E2E_RV32 | 1-2 | closed; stage 3 deferred | cfg3rv32_20261208: r3_* | 2026-12-09 |

## 2. Scope decisions and harness milestones

| Date | Item |
|---|---|
| 2026-11-18 | Decision: debug off, dcache off and no mtvec/mepc CSR accesses are kept for the whole e2e proof (stages 1-3). |
| 2026-11-21 | User decision: Env_NoDivGRd0/1 (no CSpecialRW read of a lossy MEPCC), after the s2ind67 LsWbData cex. |
| 2026-11-25 | Review 1 (fv_review_1.md): scope decided on the raw bits Sail decodes (gap 3). |
| 2026-11-25 | Instruction-fetch gap found and fixed (check/fetch.sv, Fetch_Iss0/1). Before this date the issued bits were not tied to memory. |
| 2026-11-26 | A and B extensions brought into scope; the only remaining instruction exclusions are the SYSTEM CSR accesses outside the whitelist and to mtvec/mepc. Sail loop-unrolling and rotate fixes ([SPEC.md](SPEC.md) §3). |
| 2026-11-27 | Stages 1 and 2 re-closed with A and B. |
| 2026-11-29 | Fetch_Iss0 checks s0 at every non-interrupt step (IDEX or IFERR); before, only IDEX. |
| 2026-11-30 | E2E_DERR and E2E_REVOKE models added (bounded checking only). |
| 2026-12-01 | Bus timing bounds become defines (E2E_IGNT_MAX, E2E_DGNT_MAX, E2E_IRSP_MAX, E2E_DRSP_MAX). |
| 2026-12-02 | Decision: the dcache stays outside the e2e proof, verified by the block-level proofs in dcache/. |
| 2026-12-03 | Clean-room rebuild of the toolchain and spec ([SPEC.md](SPEC.md) §7.4). |
| 2026-12-06 | Closing E2E_DERR/E2E_REVOKE (stages 2-3) deferred. |
| 2026-12-08 | Stage 3c: each mutant's prove stops at its first cex (set_prove_stop_on_cex_limit 1). |

## 3. KuduCfg1, default build

### 3.1 Stage 1

Closed 2026-11-18 (CEX_TRIAGE.md §1.6):

- All Cov_* covered.
- 0 CEX in jobs 047761391/047761525/047761539/047761523.
- cex-free bound: min 8 / median 12 (default env), min 7 / median 11
  (zero-wait).
- 2 harness properties proven unbounded.
- The L hunt stalled at bound 9.
- Exhaustive BMC cost grows about 3.5x per cycle (depth 12 in 200 s, 13 in
  970 s), so depth 20-30 is not feasible.

Re-closed 2026-11-27 with the A and B extensions in scope (on the reviewed
harness).

### 3.2 Stage 2

Chronological round history:

- Pass 1 of the diagnostic induction sweep did not assume the target on
  earlier cycles, so it was not induction; its results are void.
- Each invariant was first BMC-checked from reset (s2invbmc runs).
- s2ind40: B_RegWF found the PC-wrap case; Env_NoPcWrap added.
- s2ind67: LsWbData cex (CSpecialRW read of a lossy MEPCC); Env_NoDivGRd0/1
  added (user decision 2026-11-21).
- s2ind73: Env_NoDivGRd extended (f_mepc_lossy) to an E = 24 MEPCC with a
  non-canonical T[8], after the s2tmo1 Cmt_Wr cex.
- s2ind74: Env_DivLemma added.
- 2026-11-24: Env_MulLemma added. Without it MulIss_C[1-4] timed out (40
  min) even with K assumed (Ext_K_MulProd/Hold), with the multiplier output
  cut, or with a narrowed spec. With it they step-pass in about 70 s each
  (s2mull_20261124_200527, product cut by stopat).

Round 7, 2026-11-24: induction step and base case hold for all 825
properties.

- Step-ordered (levelled) proof: kudu_e2e/s2fin7[0-3]_20261124_054458,
  s2r7l1, s2r7l2.
  - L0: 814 properties, each proven with every property assumed on the first
    2 cycles.
  - L1: AluData0/1 and MulEx2Data, with AluIss_C/X and MulIss_C assumed on
    all cycles.
  - L2: Cmt_Wr[0/1] and Reg_Cont*, with the L0 helpers, L1, MulData and
    LsWbData assumed on all cycles.
  - 0 cex. L0 properties that timed out at 15 min were rerun at 40 min
    (retries A-D) and pass.
  - MulIss_C[1-4] pass only with Env_MulLemma. Every other property was
    proven without it, so its result also holds with it.
- Base case: from-reset BMC (s2bmc31/32/33).
  - Every helper lemma and issue split is cex-free to depth 7-16, above the
    induction depth of 3.
  - s2bmc33 adds covers for Env_MulLemma firing and for MULHSU/MULHU
    retiring, all reached at depth 7.
- Special_Post/State_Mshwm step-pass (group M), so the earlier mshwm
  deviation note is closed (CEX_TRIAGE §4.12).

Fetch consistency, 2026-11-25:

- Fetch_Iss0/1 and the 38 group-G fetch invariants (incl. helpers
  Inv_G_FRoom, Inv_G_FAltU) step-pass in the same L0 form (runs fchstp1-3).
- From-reset BMC finds no cex to depth 10-11 (fchbmc1/2).
- All C_FetchIss* covers hit at depth 5-6.
- Env_FetchMem only constrains instruction-fetch data, so earlier results
  stand.

2026-11-27: re-closed with A and B (round r10). r10 l0s0 peaked at 107 GB.

Round c3, 2026-12-04..06 (current harness;
$E2E_TOOLS/kudu_e2e/c3_20261204_1520d_*):

- L0: 34 + 38 proven, 400 + 395 step-pass.
- L1: 2 + 54. L2: 6 step-pass.
- Base: 96 proven, 4 covered, 0 cex.
- So the default build is re-closed on the current harness.

### 3.3 Stage 3

Earlier status (2026-11-28, 11-28 harness):

- 3a: 20/20 Live_* with no cex to depth 24 (s3bmc_20261127_162144), after
  the D_TrvkO fix; 10 of 23 covers hit (most B/2 targets lie beyond depth
  24). Stage 3a ran with +define+LV_B_*=160.
- 3b: all 56 Live_* lemmas proven for unbounded time from reset, in the
  order of flow/stage3_live_prove.tcl. Last: R_IssWr 1208 s, R_IssTr 187 s,
  then D_IssueE 500 s and D_Issue 114 s re-proven assuming them
  (s3base_Iss_20261128_192051). Fixed counterexamples: CEX_TRIAGE.md §5.
- 3c, on the lemmas of 2026-11-27: TrvkStuck (D_Trvk @17), LsuNoResp
  (D_Lsu @18), NoWake (Wake @14), CmplxNoDone (D_WCmplx @41) all killed.
- Stage 3 done 2026-11-28 (3a/3b/3c).

Round c3, 2026-12-06 (current harness; runs
$E2E_TOOLS/kudu_e2e/c3_20261204_1520{d,i}_*, d = default build, i =
E2E_IERR; the E2E_IERR results are in §4.2):

- Stage 2 prerequisite: §3.2 (round c3).
- 3a: no cex; 8 of the 31 Cov_Live_* covers hit (23 not hit).
- 3c: 4/4 killed. CmplxNoDone via D_WCmplx @41 at 14468 s, close to the
  240 min limit.
- 3b: closed.
  - Proven in order, resumed with the earlier proven lemmas assumed (sound
    on the same build): 49/56 at first.
  - Live_D_HdMul needs 2451-4202 s (hence the 180 min limit).
  - Live_R_IssTr stayed undetermined (depth 77, 180 min) even with
    R_StepFl/R_StepNl assumed, leaving D_IssueE, D_Issue, R_StepRk, StepK,
    Irq and Progress open by cascade.
  - Its 2-induction step ({d,i}_s3tr) failed at length 3 from a free state
    with cheri_tsafe_en = 0 and a reservation held.
  - With the helpers added to live.sv as Live_R_TrsvTs and Live_R_TrsvSp
    ({d,i}_s3tr2), all three pass the step (undetermined at bound 4).
  - Base case from reset ({d,i}_s3xb): R_TrsvTs proven, R_TrsvSp
    undetermined at bound 18 (>= 3 needed), R_IssTr at 77.
  - Assuming R_IssTr, the rest ({d,i}_s3res) are all proven (D_IssueE
    251/517 s, Progress 126/117 s; default/E2E_IERR).
  - The c3 runs had the two helpers as Tcl assertions (X_TrsvTs,
    X_SpecTrsv); flow/stage3_live_step.tcl and the stepLemmas list in
    stage3_live_prove.tcl now reproduce this method.
- Stage 3 re-closed 2026-12-06.

Job sizes seen on KuduCfg1: 3c before the stop-on-cex change peaked at
264 GB and took about 13 h for the 4 mutants.

## 4. KuduCfg1, E2E_IERR

### 4.1 Stages 1 and 2

- Stages 1 and 2 closed 2026-12-02 (s1a/s1c; rounds ck1, ck2, dg2).
- Stage 2 closed at IRSP = DRSP = 2 and re-confirmed at 1; details in §5.
- Mutant k013_fetcherr caught under E2E_IERR (§15.4).

### 4.2 Stage 3 (round c3, 2026-12-06)

Runs $E2E_TOOLS/kudu_e2e/c3_20261204_1520i_*. Shared method and the
R_IssTr story: §3.3.

- 3a: no cex; 6 of the 31 Cov_Live_* covers hit (25 not hit).
- 3c: 4/4 killed. TrvkStuck, LsuNoResp and NoWake in the main run.
  CmplxNoDone was undetermined at depth 41 after 240 min there, and killed by
  the rerun i_s3c_cpx2 (D_WCmplx only, 600 min: cex length 41 at 3517 s,
  peak 264 GB, so request -m 280).
- 3b: closed. 47/56 proven at first; the rest as in §3.3.
- Stage 3 with E2E_IERR closed 2026-12-06. Live_R_IssTr and Live_R_TrsvSp
  rest on a 2-induction step plus a bounded base case.

## 5. KuduCfg1, bus-timing variants

Defines in [VARIANTS.md](VARIANTS.md) §3.

- Defaults (2026-12-01): the defines reproduce the old timing; stage-1 A/B
  comparison gives the same depths and the same runtime.
- Stage-2 L1 (fetch group) step-passes at IRSP = DRSP = 1, 2 and 3 with no
  runtime increase.
- IRSP = DRSP = 2, with E2E_IERR: full stage 2 closed (2026-12-02, round
  ck2), plus 120 min reruns of the slow Inv_F_LsqTrap/LsqCause entries
  (round ck tx*). L0 runs 15-50% slower at 2.
- IRSP = DRSP = 1, with E2E_IERR: re-confirmed (2026-12-02, round ck1).
- DGNT_MAX = 2 (data grant within 0-2), IRSP = DRSP = 1, with E2E_IERR
  (2026-12-03, round dg2):
  - L0 867, L1 46 and L2 6 properties step-pass.
  - base and s1a give no cex.
  - The slowest L0 entry takes 2678 s against 2770 s at DGNT_MAX = 1 (no
    slowdown).
- Stage 3 has been run only at the default bounds.

## 6. KuduCfg1, E2E_DERR and E2E_REVOKE (bounded)

Both added 2026-11-30, bounded checking only. Models: [VARIANTS.md](VARIANTS.md)
§5, §6.

- E2E_DERR covers (Cov_Derr*): load, capability-load, SC and trap paths
  reached at 7-9 cycles. Store, capability-store, second-word, AMO and LR
  covers were still open at the BMC bound (8-11 cycles).
- E2E_REVOKE covers: Cov_RvkClr reached at 10 cycles; Cov_RvkAmo hit.
- From-reset BMC reaches about 10-13 cycles in an hour on this harness.
- Mutation batch 4 (§15.5): KUDU-002/008/052 caught under E2E_DERR and
  KUDU-051 under E2E_REVOKE, by deep hunts from covered prefixes.
- Stages 2 and 3 under these models deferred 2026-12-06 (estimate in
  [VARIANTS.md](VARIANTS.md) §5.4).

## 7. KuduCfg1, CHERIoTEn = 0 (E2E_RV32)

Results 2026-12-04, $E2E_TOOLS/kudu_e2e/rv32_h_*:

| Stage | Result | Runs |
|---|---|---|
| 1 asserts | no cex: 18 proven, the rest bounded at depth 7-17 | rv32_h_s1a |
| 1 covers | 44 of 47 hit; Cov_LoadCap and Cov_StoreCap unreachable (no capability accesses without CHERIoT); Cov_FetchExc undetermined at depth 17 | rv32_h_s1c |
| 2 | L0 (both shards), L1 and L2: every property proven or step-passed at depth 4; fetch base 221 proven, 0 cex | rv32_h_* |
| 3a | no cex (Live_* to depth 25, except R_LsqHd 22, R_IssRdy 14, R_ShTl 13, R_IssWr 9, all proven in 3b); 8 Cov_Live_* hit; Cov_Live_D_TrvkO unreachable (trvk_outstanding is tied to 0) | rv32_h_s3a |
| 3b | all 56 Live_* lemmas proven for unbounded time from reset (longest 2424 s) | rv32_h_s3b |
| 3c | all four mutants killed: TrvkStuck by D_Trvk @17, CmplxNoDone by D_WCmplx @40, LsuNoResp by D_Lsu @18, NoWake by Wake @14 | rv32_h_s3c |

Job sizes: about 30 GB per L0 shard and 12 GB for L1/L2; each shard about
0.5 h. 3b peaked at about 190-200 GB (RV32-spec builds).

## 8. KuduCfg1, pmode 0 (E2E_PMODE0)

Results 2026-12-08, $E2E_TOOLS/kudu_e2e/pmode0_20261208:

| Stage | Result | Runs |
|---|---|---|
| 1 asserts | no cex: 18 proven, 87 bounded to depth 17 | p0_s1a |
| 1 covers | 44 of 47 hit; Cov_LoadCap and Cov_StoreCap unreachable; Cov_FetchExc undetermined at depth 17 | p0_s1c |
| 2, round 1 | 9 harness cex, fixed as listed in [VARIANTS.md](VARIANTS.md) §8 (Inv_G_IrPccQ from p0_base) | p0_s2_*, p0_base |
| 2, round 2 | fetch base 215 proven, 707 undetermined at 6, 0 cex; L0 (8 shards), L1 and L2: 921 properties, 169 proven and 752 undetermined at depth 4, 0 cex | p0r2_* |
| 3 step | proves Live_R_TrsvSp/TrsvTs/IssTr (trivially, since the RV32 harness ties the trsv state) | p0_s3step |
| 3a | no cex; 8 covers hit; Cov_Live_D_TrvkO unreachable (as in the CHERIoTEn = 0 build) | p0_s3a |
| 3b | all 58 liveness lemmas proven (Live_D_HdMul in 2586 s, peak 188 GB) | p0_s3b2 |
| 3c | all 4 deadlock mutants killed (TrvkStuck depth 17, CmplxNoDone 40, LsuNoResp 18, NoWake 14); peak 137 GB with set_prove_stop_on_cex_limit 1; about 1.5 h | p0_s3c2 |

Stage 3 closed 2026-12-08.

## 9. KuduCfg2, default and E2E_IERR

Runs in $E2E_TOOLS/kudu_e2e/cfg2_20261206 (results 2026-12-06..07).

### 9.1 Stage 1

- No cex and covers 48/48, default and E2E_IERR.

### 9.2 Stage 2

- Default (880 properties) and E2E_IERR (876): L0 (8 shards), L1 and L2
  have no cex.
- Every property is proven or step-passes, except the 7 known-slow L0
  entries per build: Mem_GoReq or Mem_GoTrap, Inv_F_LsqTrap[0/1],
  Inv_F_LsqCause[0/1], Inv_H_AluIss_X[11] in both slots.
- These time out at 45 min (at bound 3) and pass (undetermined at 4) when
  rerun at 120 min (c2_tx_*, c2i_tx_*, 1747-4121 s), as for KuduCfg1.
- Fetch base: 0 cex to depth 6 (C_FetchIss* covered). With E2E_IERR,
  C_FetchErrLo/Hi/Mc covered at 6/7/6 by a cover-only run.
- An early attempt with 2 L0 shards (c2_s2) reached 86 of 815 in 90 min;
  hence 8 shards.
- Stage 2 closed for both builds 2026-12-07.

### 9.3 Stage 3, default build

- stage3_live_step run passes.
- 3a: no cex (7 of 31 covers).
- 3b: 56 of 58 lemmas proven (R_TrsvSp by the step run). Live_D_HdMul timed
  out at 180 min (bound 78) and is proven in 4895 s when rerun alone with
  the other proven lemmas assumed (c2_s3b2, peak 324 GB). So 3b is closed.
- 3c: 4/4 mutants killed (peak 398 GB).
- Stage 3 of the default build closed 2026-12-07.

### 9.4 Stage 3, E2E_IERR

- Step run passes; 3a no cex (7 covers).
- 3b: all 58 lemmas proven (R_TrsvSp by the step run; Live_D_HdMul proved
  within the 180 min limit).
- 3c: 4/4 mutants killed (peak 372 GB).
- KuduCfg2 closed for stages 1-3, default and E2E_IERR (2026-12-08). The
  residual limits are as for KuduCfg1: DERR/REVOKE bounded only, default bus
  timing for stage 3.

Job sizes: 3c before the stop-on-cex change peaked at 398 GB (KuduCfg2/3)
and took about 13 h for the 4 mutants.

## 10. KuduCfg2, pmode 0 (E2E_CFG2 + E2E_PMODE0)

$E2E_TOOLS/kudu_e2e/cfg2pm0_20261208, runs q2_*; pyslang clean. Stages 1-2
closed 2026-12-08.

| Stage | Result | Runs |
|---|---|---|
| 1 asserts | no cex: 19 proven, 86 bounded to depth 6-17 | q2_s1a |
| 1 covers | 44 of 47 hit; Cov_LoadCap, Cov_StoreCap and Cov_FetchExc unreachable, as in the KuduCfg2 CHERIoTEn = 0 build | q2_s1c |
| 2 | passed first time with the KuduCfg1 pmode 0 harness: fetch base 237 proven, 635 undetermined at 6, 0 cex; L0 (8 shards), L1 and L2 all undetermined at depth 4 or proven, 0 cex | q2_base, q2_* |
| 3 | deferred | — |

## 11. KuduCfg2, CHERIoTEn = 0 (E2E_CFG2 + E2E_RV32)

$E2E_TOOLS/kudu_e2e/cfg2rv32_20261208, runs r2_*; pyslang clean for the
default and liveness builds. Started 2026-12-08, paused and resumed the same
day (the resumed runs are the *_b copies). Stages 1-2 closed 2026-12-09.

| Stage | Result | Runs |
|---|---|---|
| 1 asserts | no cex: 19 proven, 86 bounded to depth 6-17 | r2_s1a_b |
| 1 covers | 44 of 47 hit; Cov_LoadCap, Cov_StoreCap and Cov_FetchExc unreachable | r2_s1c |
| 2 | fetch base 243 proven, 620 undetermined at 6, 5 covers hit, 0 cex; L0 (8 shards, 793 + 40 slow), L1 (24) and L2 (6) all proven or undetermined at 4, 0 cex | r2_base, r2_s2_* |
| 3 | deferred | — |

## 12. KuduCfg3, default and E2E_IERR

Runs in $E2E_TOOLS/kudu_e2e/cfg3_20261207 (pyslang clean for the default,
E2E_IERR and liveness builds).

### 12.1 Stage 1

- Default and E2E_IERR: no cex (bounds min 8, median 9) and covers 48/48.
- Cov_Irq needs depth 17, so it is covered by a Cov_Irq-only run with
  set_max_trace_length 24 (c3_s1irq2, c3i_s1irq: covered at 17).
- The fetch-base C_FetchIss*/C_FetchErr* covers (depth 6-9, beyond the base
  run's cap of 5) are covered by cover-only runs to 12 (c3_fcov, c3i_fcov).

### 12.2 Stage 2

- Default (929 properties): base 0 cex to 6; L0/L1/L2 no cex and every
  property proven or undetermined at 4. The 7 slow properties were given
  120 min in the first pass and all passed. Closed 2026-12-08.
- E2E_IERR (919 properties): base 0 cex; L0 (8 shards), L1 and L2 no cex,
  73 proven and 846 undetermined at 4. Closed 2026-12-08.

### 12.3 Stage 3 (paused 2026-12-08)

- Default:
  - step pass; 3a 0 cex.
  - 3b proves 56 of 58 lemmas (R_TrsvSp by the step run). Live_D_HdMul
    undetermined at bound 78 after 180 min, peak 414 GB (c3_s3b). A resume
    run as for KuduCfg2, c3_s3b2, is prepared.
  - 3c: TrvkStuck killed (D_Trvk @18); the other three mutants not run.
- E2E_IERR:
  - step and 3a clean (8 covers).
  - 3b stopped with 7 lemmas proven.
  - 3c: TrvkStuck killed (@18); the rest not run.
- The KuduCfg3 TrvkStuck mutant run used 201 GB (with
  set_prove_stop_on_cex_limit 1).

## 13. KuduCfg3, pmode 0 and CHERIoTEn = 0

- KuduCfg3 in pmode 0 (E2E_CFG3 + E2E_PMODE0):
  $E2E_TOOLS/kudu_e2e/cfg3pm0_20261208, runs p3_*.
- KuduCfg3 with CHERIoTEn = 0 (E2E_CFG3 + E2E_RV32):
  $E2E_TOOLS/kudu_e2e/cfg3rv32_20261208, runs r3_*.
- Stages 1-2 started 2026-12-08 for both; pyslang clean for both
  combinations (with and without LIVE_NATIVE).

| Stage | E2E_PMODE0 (p3_*) | E2E_RV32 (r3_*) |
|---|---|---|
| 1 asserts | no cex: 18 proven, 87 bounded to depth 8-17 | same |
| 1 covers | 43 of 47 hit; Cov_LoadCap, Cov_StoreCap unreachable; Cov_FetchExc and Cov_Irq undetermined at 17 | same |
| 1 follow-ups | s1irq (depth 24): Cov_Irq covered at 17, Cov_FetchExc undetermined at 25; fcov: all 5 fetch-base covers hit at 6-7 (as c3_s1irq2/c3_fcov) | same |
| 2 base | 921 properties: 215 proven, 706 undetermined at 6, 0 cex | 912: 221 proven, 691 undetermined at 6, 0 cex |
| 2 L0/L1/L2 | 819 + 40 slow in 8 shards, L1 56, L2 6: all proven or undetermined at 4, 0 cex | 810 + 40 slow, L1 56, L2 6: same |
| 3 | deferred | deferred |

Stages 1-2 closed 2026-12-09 for both. Cov_FetchExc needs a fetch error,
which the plain RV32 builds cannot produce (no PCC bounds checks, no
E2E_IERR hook). It is proven unreachable on KuduCfg2 and left undetermined
on KuduCfg1 (rv32_h_s1c, p0_s1c), so it is treated the same way here.

## 14. Arithmetic lemma proofs

Method: [METHOD.md](METHOD.md) §3.

Divider (Env_DivLemma, K half):

- Simulation, div/tb_divk.sv (Verilator): 16 seeds x 1M divides passed
  (2026-11-23); two RTL mutants are caught.
- Formal (2026-11-25), K1 div/divfv.sv + div/divfv.tcl: all 84 assertions
  proven or step-pass in about 40 s; no counterexample. Covers reach
  MD_FINISH, including a second divide in one trace.
- Mutants d1 (zero-divisor sign fix-up removed) and d2 (quotient bit shifted
  by div_counter_d) give from-reset counterexamples.
- K2, div/udiv_z3.py (z3): proven.

Multiplier (Env_MulLemma):

- Conformal LEC (fv2/mult: run_mult.sh lec): 66/66 Equivalent in each of
  four variants; a mutated compressor gives 64/66 Non-equivalent
  (run_mult.sh lecmut).
- Jasper mulpipe (P_Pipe, P_MulProd, P_Hold) and mulnarrow (P_eq) proven.
- In the e2e harness: MulIss_C[1-4] step-pass in about 70 s each with the
  lemma (§3.2).

## 15. Mutation testing

Method: [METHOD.md](METHOD.md) §5. Mutant inputs and per-mutant detail:
fv2/mut/README.md.

### 15.1 Batch 1 (2026-11-25, fv2/mut/batch1)

Eight one-line RTL mutants, 8 of 8 caught.

| Mutant | Bug | Caught by |
|---|---|---|
| m1_blt | BLT compares unsigned | BMC: PC_Cont0/1 (depth 6-7) |
| m2_sra | SRA shifts logically | BMC: Reg_Cont0/1_Rs1/Rs2, Cmt_Wr |
| m3_mulhsu | MULHSU decoded signed x signed | Step: MulIss_C[3], MulEx2Data |
| m4_lbext | LB zero-extends | BMC: Cmt_Wr[0] (depth 7) |
| m5_ldperm | load-permission fault removed (pmode RV32 loads) | Step: Cmt_Trap[0/1], Mem_GoTrap, Inv_F_LsqTrap/Cause, Inv_F_CurTrap/Cause, Inv_F_RespTrap |
| m6_mret | MRET sets mie = 1 instead of mpie | Step: Special_Post_Mstatus |
| m7_fwd | forwarding match for operand 1 forced off | BMC: Reg_Cont0/1_Rs1/Rs2 (depth 6) |
| m8_candperm | CAndPerm keeps cs1 perms | BMC: Reg_Cont0/1_Rs1/Rs2 (depth 7) |

- m3 is caught both with the real multiplier and with the s2mull recipe
  (stopat on the product, Env_MulLemma). MUL, MULH and MULHU still
  step-pass.
- Env_MulLemma does not mask m3: its RTL half constrains the result by the
  latched signed mode, and the mutated mode no longer matches the
  instruction.
- CSR_Post_* do not see m6: they check CSR instructions only. MRET's
  mstatus update is checked at the serialised point (Special_Post_*).

### 15.2 Batch 2 (fv2/mut/batch2)

CHERI checks, decoder, LSU byte enables, interrupts; same method; 8 of 8
caught. Every step counterexample is on a property that step-passes on the
unmutated RTL (round 7).

| Mutant | Bug | Caught by |
|---|---|---|
| n1_basebound | cheri_pkg base violation uses <= instead of < | Step: Cmt_Trap[0/1], Inv_F_LsqTrap[0], Inv_F_CurTrap, Inv_F_RespTrap |
| n2_csealse | CSeal ignores cs2's SE permission | Step: AluIss_X[4] (CSeal), both pipes |
| n3_cunsealgl | CUnseal GL taken from cs1 only | BMC: Reg_Cont0/1_Rs1/Rs2, Cmt_Wr (depth 7) |
| n4_jalsentry | JAL link sentry IE/ID seal types swapped | BMC: Reg_Cont0/1_Rs1/Rs2, Cmt_Wr (depth 6-7) |
| n5_csrai | C.SRAI decoded as C.SRLI | BMC: Reg_Cont0/1_Rs1/Rs2, Cmt_Wr (depth 7) |
| n6_shbe | SH at offset 2 uses byte enables 0011 | Step: Mem_StoreBe, Mem_StoreData |
| n7_irqmie | interrupts taken regardless of mstatus.MIE | Step: Special_TrapIrq, Exc_HandlerPC |
| n8_irqprio | external interrupt loses priority to software | Step: Special_Post_Mcause |

### 15.3 Fetch mutant (2026-11-25, fv2/mut/fetch/f1_lane, template fetch_bmc)

Run after the fetch fix (METHOD.md §2). Before the fix this mutant could not
have been caught: Sail decoded whatever bits Kudu issued.

| Mutant | Bug | Caught by |
|---|---|---|
| f1_lane | fetch_fifo64 slot 1, pc[2:1] == 1, 32-bit insn takes rdata128[95:64] instead of [79:48] | BMC: Fetch_Iss1 (depth 7), Fetch_Iss0 (8), Inv_G_FS0D[0] (7) |

### 15.4 Batch 3 (2026-11-29, fv2/mut/batch3)

Templates actdorm, bmc2, deep; k013 rerun with E2E_IERR=1. The RTL fixes of
five real Kudu bugs reversed in RTL copies.

| Mutant | Bug | Result |
|---|---|---|
| k001_mtvecrmw | KUDU-001: mtvec CSRS/CSRC write uses the raw operand instead of the set/clear result | Dormant: mtvec CSR accesses are out of scope (METHOD.md §1.3, [SPEC.md](SPEC.md) §4); Act_ not reachable |
| k013_fetcherr | KUDU-013: fetch_fifo64 error flags for a first- or second-word bus error lost | Dormant under Env_NoInstrErr (Act_ not reachable). Caught under E2E_IERR: from-reset BMC Fetch_Iss1 (6 cycles); step Special_Post_Mtval |
| k015_capmtval | KUDU-015: LSU mtval for a capability/AMO fault is addr_last_q instead of the request address | Step: Inv_F_LsuCause (misaligned access, mcause 4, mtval 0x52 = addr_last_q instead of the request address); from-reset BMC (depth limit) found no cex: the misaligned-access path is deeper than the bound |
| k034_umodepriv | KUDU-034: U-mode MRET/WFI no longer trap (ir0_mode_err keeps only DRET) | Deep step: Special_Post_Mcause (U-mode MRET, Kudu mcause 0x1c vs spec 0x2); from-reset BMC: Special_TrapSysctl (12 cycles), Special_Post_Mcause (13) |
| k039_jalrodd | KUDU-039: JALR target bit 0 not cleared | Step: Inv_G_EvenNxt, Inv_G_NxtPc, Inv_G_PcNoneFt |

k001 is the only mutant still dormant. It marks a scope limit (CSR
whitelist), not a missing check (README §6.1).

### 15.5 Batch 4 (2026-11-30, fv2/mut/batch4)

orig/ is the unmutated baseline. Templates actdorm, derr_bmc, derr_focus,
derr_from, rvk_bmc, rvk_from. Four more reversed Kudu fixes, each needing an
event the default environment excludes.

| Mutant | Bug | As-is | Caught by (deep hunt) | Baseline (unmutated, same prefix) |
|---|---|---|---|---|
| k002_storecause | KUDU-002: store data-bus error reported as load access fault (mcause 5 instead of 7) | Dormant: Act_ unreachable under Env_NoDataErr | E2E_DERR: Special_Post_Mcause (12 cycles), Special_State_Mcause (16) | NCEX 0 in 45 min |
| k008_amocause | KUDU-008: AMO read bus error gets the load cause instead of store/AMO | Dormant: Act_ unreachable | E2E_DERR: Special_Post_Mcause (13), Special_State_Mcause (17) | NCEX 0 in 47 min |
| k051_lrschz | KUDU-051: LR/SC/AMO not stalled on a pending revocation tag clear (OPCODE_AMO dropped from rs_cheri) | see note | E2E_REVOKE, from a revoked-CLC hazard cover: Reg_Cont0/1_Rs1/Rs2 (17 cycles; SC.W issued while the CLC's tag clear is pending) | NCEX 0 in 45 min (mutant: first cex at 11 min) |
| k052_mismtval | KUDU-052 analogue (pre-a6e599e): when a misaligned access's second half is granted with the first word's response, addr_last latches the first word's address, so a second-word bus error reports the wrong mtval | Not caught: Act_ covered at 7 cycles, but BMC (NCEX 0) and the partial step run (job timed out; no cex) find nothing; the wrong address is harmless unless the second word errs | E2E_DERR: Special_Post_Mtval (11 cycles), Special_State_Mtval | NCEX 0 in 44 min (mutant: first cex in 11 s) |

k051 as-is (default build, run_mutant.sh with E2E_MUT_DORM_FIRST=1):

- BMC NCEX 0 (Act_ covered at 5 cycles).
- Step: Dorm_ cex plus 15 other step cex at length 3 (Cmt_Wr[0/1],
  Mem_GoReq/GoSplit/Kind/IsCap/Idx/Addr/StoreBe/StoreData/CapStore*); the
  rest step-pass.
- Without E2E_REVOKE tsmap_rdata_i = 0 and no tag is ever cleared, so the
  missing stall is architecturally harmless.
- The step cex are states the unmutated core never reaches (an AMO issued
  while a CLC destination is still reserved), which the invariants exclude
  via the stall.
- The induction no longer closes, so the flow would not certify the mutant,
  but there is no concrete failing trace: counted as not caught as-is.

All four are caught only by bounded search from a covered prefix. The
stage-2 invariants are not extended to DERR/REVOKE, so no step proof exists
under these models (README §6.1).
