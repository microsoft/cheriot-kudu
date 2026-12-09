# Kudu fv2: build variants

Every build variant and harness define of the fv2 proof: what it changes in
the harness, which assumptions it adds or drops, and which combinations are
allowed. Results are in [RESULTS.md](RESULTS.md); the default environment is
in [METHOD.md](METHOD.md) §1.

Contents:

- §1 Overview
- §2 Allowed combinations
- §3 Bus timing (E2E_IGNT_MAX, E2E_DGNT_MAX, E2E_IRSP_MAX, E2E_DRSP_MAX, E2E_ZERO_WAIT)
- §4 Instruction-bus errors (E2E_IERR)
- §5 Data-bus errors (E2E_DERR)
- §6 Revocation (E2E_REVOKE)
- §7 CHERIoTEn = 0 build (E2E_RV32)
- §8 CHERIoT build in pmode 0 (E2E_PMODE0)
- §9 KuduCfg2 (E2E_CFG2)
- §10 KuduCfg3 (E2E_CFG3)
- §11 Other defines

## 1. Overview

How a variant is selected:

- Set the environment variable when running flow/mkrun.sh
  ([RUNNING.md](RUNNING.md) §2). go.sh exports it.
- Every flow template then adds the matching +define+ and, where needed,
  switches the spec build.
- flow/check_pyslang.py takes the same switch as -D<NAME>.

| Variable | Define(s) added | Spec build | Replaces / changes | Stages run |
|---|---|---|---|---|
| (none) | — | out (base) | default environment, METHOD.md §1 | stages 1-3 |
| E2E_IGNT_MAX, E2E_DGNT_MAX, E2E_IRSP_MAX, E2E_DRSP_MAX | +define+NAME=value | unchanged | bus timing bounds (§3) | stages 1-2 (stage 3 only at the defaults) |
| E2E_ZERO_WAIT (define only) | +define+E2E_ZERO_WAIT | unchanged | every request granted at once (§3) | stage 1 (deeper BMC) |
| E2E_IERR=1 | +define+E2E_IERR | out_ierr (build_spec.sh ierr) | drops Env_NoInstrErr (§4) | stages 1-3 |
| E2E_DERR=1 | +define+E2E_DERR, +define+E2E_IERR | out_derr (build_spec.sh derr) | drops Env_NoDataErr (§5) | bounded only |
| E2E_REVOKE=1 | +define+E2E_REVOKE | any | drops Env_NoRevoke (§6) | bounded only |
| E2E_RV32=1 | +define+E2E_RV32 | out_rv32 (VARIANT=rv32) | CHERIoTEn = 0, drops Env_Pmode (§7) | stages 1-3 |
| E2E_PMODE0=1 | +define+E2E_PMODE0, +define+E2E_RV32 | out_rv32 | CHERIoTEn = 1, cheri_pmode_i = 0 (§8) | stages 1-3 |
| E2E_CFG2=1 | +define+E2E_CFG2 | unchanged | KuduCfg2 (§9) | stages 1-3 |
| E2E_CFG3=1 | +define+E2E_CFG3 | unchanged | KuduCfg3 (§10) | stages 1-3 |

## 2. Allowed combinations

- E2E_IERR combines with the default build, E2E_CFG2 and E2E_CFG3.
- E2E_DERR implies E2E_IERR. E2E_DERR and E2E_REVOKE may be combined.
- E2E_RV32 and E2E_PMODE0 cannot be combined with E2E_IERR, E2E_DERR or
  E2E_REVOKE: the plain RV32 spec has no fetch_bus_err hook.
- E2E_RV32 combines with E2E_CFG2 and with E2E_CFG3.
- E2E_PMODE0 implies the E2E_RV32 harness and combines with E2E_CFG2 and
  with E2E_CFG3.
- E2E_CFG2 and E2E_CFG3 cannot be combined.
- The bus-timing defines are passed by every flow template, whatever other
  variant is set.

## 3. Bus timing

Default assumptions (check/top.sv, as fv1/fv_fcov_env.sv; see METHOD.md §1.6):
a grant only answers a pending request; a fetch is granted within 0-3
cycles, a data request within 0-1; each grant gets exactly one response, in
order.

### 3.1 Defines (2026-12-01)

| Define | Default | Meaning |
|---|---|---|
| E2E_IGNT_MAX | 3 | fetch grant within 0..E2E_IGNT_MAX cycles (Env_InstrGntWithin) |
| E2E_DGNT_MAX | 1 | data grant within 0..E2E_DGNT_MAX cycles (Env_DataGntWithin) |
| E2E_IRSP_MAX | 1 | fetch response 1..E2E_IRSP_MAX cycles after its grant |
| E2E_DRSP_MAX | 1 | data response 1..E2E_DRSP_MAX cycles after its grant |

- The defaults give exactly the old timing (one response in the cycle after
  each grant).
- Related assumptions: Env_InstrGntReq, Env_DataGntReq, Env_InstrRsp,
  Env_DataRsp, Env_*RspBy.

### 3.2 Harness model

- Granted requests are tracked by a ghost queue per bus: iq_cnt/iq_addr/iq_age
  for fetch, data_rsp_due/dq_age for data.
- instr_rsp_due/data_rsp_due mean "a response is outstanding";
  fch_rsp_addr is the queue head.
- The fetch invariants Inv_G_FOut, Inv_G_FBusA (per entry) and
  Inv_G_FDiscP/FDiscH/FHeldRm are stated over the outstanding count.
- Bus_DataOne / Bus_InstrRoom check the queues cannot overflow.
- Inv_Q_* bound the ages when *_RSP_MAX > 1.

### 3.3 Helpers needed for a 2-cycle response (check/inv.sv)

The step's free state otherwise holds unreachable values:

- Inv_D_RspCur: while a data response is due, lsq_rsp_ent_q equals
  lsq_cur_q.
- Inv_D_RspIdx / Inv_D_RspIdxMis: its split index.
- Inv_F_LsqNoBerr / Inv_F_NoBerr: without E2E_DERR no follower entry holds a
  bus error.
- Inv_F_NoRvk: without E2E_REVOKE fol_rvk is 0.

### 3.4 Limits

- The Live_* bounds (METHOD.md §6.3) are not yet derived from the defines.
- Each proof covers one fixed set of bounds (README §6.1 "Bus timing").

### 3.5 Zero-wait (E2E_ZERO_WAIT)

- Optional +define+E2E_ZERO_WAIT grants every request at once
  (Env_InstrGntNow, Env_DataGntNow), for deeper BMC.
- Used as the second stage-1 environment (README §5, criterion b).

## 4. Instruction-bus errors (E2E_IERR)

Default: excluded (Env_NoInstrErr, instr_err_i = 0). With E2E_IERR=1 the
assumption is dropped.

### 4.1 Spec

- Built with build_spec.sh ierr (out_ierr).
- Its altFetch asks the new function fetch_bus_err (fun2wires, slot 0 = PC,
  slot 1 = PC + 2).
- On an error it returns E_Fetch_Access_Fault with mtval = the faulting
  parcel's address.
- The harness answers fetch_bus_err from Kudu's issued fetch_err/ferr2w
  flags; check/fetch.sv ties those flags to the bus.

### 4.2 Fetch model (check/fetch.sv)

- An error is a fixed property of a 64-bit fetch word, like its data: a word
  that errs once errs on every fetch.
- Transient errors (one fetch fails, the refetch succeeds) are not modelled.
- The frozen word fch_a[31:3] also has a frozen error flag fch_e.
- Env_FetchMem: every response for that word reports instr_err_i == fch_e,
  with fch_h in the lane only when there is no error.
- Fetch_Iss0/1 also check that the issued fetch_err/ferr2w flags equal the
  errors of the parcels at pc and pc + 2.
- Covers C_FetchErrLo/Hi/Mc show both error positions and the access-fault
  mcause are reached.

### 4.3 Invariant changes

- The no-error invariants Inv_G_FErrIn/FErrQ/FErrAlt/FErrS0/FErrS1 are
  dropped.
- The IR-entry data invariants are guarded by "no older entry carries a
  fetch error" (the errored instruction traps at issue and flushes
  everything after it).

### 4.4 Running

- Set E2E_IERR=1 in the environment when running mkrun.sh. go.sh exports it.
- Every flow template switches to the spec in
  $E2E_TOOLS/upstream_spec/out_ierr and adds +define+E2E_IERR.
- Without it the default spec (out) and Env_NoInstrErr are used.
- check_pyslang.py takes -DE2E_IERR for the same switch.
- Mutation template common.tcl takes E2E_IERR=1 too (e.g. the k013 rerun).

## 5. Data-bus errors (E2E_DERR)

Default: none (Env_NoDataErr, data_err_i = 0), so load/store access faults
from the bus (mcause 5/7) are not exercised. CHERI and misalignment faults,
which Kudu raises itself, are always in scope. E2E_DERR=1 (2026-11-30) is
bounded checking only and implies E2E_IERR.

### 5.1 Spec

- Built with build_spec.sh derr (out_derr), a superset of out_ierr.
- Every data word access first asks the new functions data_rd_err /
  data_wr_err (fun2wires, slot 0 = first word, slot 1 = second word).
- An AMO reads with rd slot 0 and writes with wr slot 0.
- On an error the spec raises a load or store/AMO access fault.
- The answers are free inputs per step, so an error need not repeat on a
  later access to the same word.

### 5.2 Checks

- Harness_DerrRd/Wr: each answer belongs to a word the spec really accesses.
- Mem_RspErr: each Kudu response carries exactly the error the spec was
  given for that word.
- Responses to accesses the spec does not make (trap shadow, early CHERI
  traps, a failing SC's write) are error-free.
- An entry that traps only on a bus error still makes its bus requests, so it
  is checked like a non-trapping one (mem_chk, f_berr).
- A capability access is one 65-bit transaction but two spec words. Only a
  first-word error is modelled (Env_DerrCapRd/Wr), since a second-word error
  would give the spec mtval = addr + 4.
- Covers Cov_Derr* check reachability (RESULTS.md §6).

### 5.3 Running

- E2E_DERR=1 switches to $E2E_TOOLS/upstream_spec/out_derr, adds
  +define+E2E_IERR and +define+E2E_DERR, replacing Env_NoDataErr.
- Exported by go.sh; check_pyslang.py takes -DE2E_DERR.
- Deep hunts (mutation batch 4, METHOD.md §5.1): fv2/mut/tcl/derr_from.tcl.

### 5.4 What is missing for an unbounded proof

- The Inv_* invariants are not extended, so there is no induction (stage 2)
  or liveness (stage 3) proof under this model.
- Closing needs invariants for error-carrying LSQ/follower entries in place
  of Inv_F_LsqNoBerr/Inv_F_NoBerr.
- Estimate: 4-7 days wall for DERR alone, 1-2 weeks for DERR and REVOKE
  together (licence-bound). Deferred 2026-12-06.

## 6. Revocation (E2E_REVOKE)

Default: none (Env_NoRevoke, tsmap_rdata_i = 0), so tag comparisons are exact
(review 1 gap 4). E2E_REVOKE=1 (2026-11-30) is bounded checking only.

### 6.1 Model

- One symbolic heap granule is revoked: free inputs rvk_on_i/rvk_ptr_i,
  rigid for the whole trace (Env_RvkRigid).
- The spec clears the tag of a CLC whose loaded capability's base lies in
  that granule (spec_instance.sv f_rvk, from the spec's mem_revoke_granule
  output).
- Env_Tsmap returns the same bit for Kudu's tsmap read (cheri_trvk_stage);
  the other bits of the tsmap word are free.

### 6.2 Checks

- Kudu clears the tag a few cycles after the CLC write, so Cmt_Wr compares
  the committed value with the revoked tag applied (follower fol_rvk,
  revoke()).
- Operand checks ignore the tag for instructions that read their sources as
  integers only (checks.sv rc_op: opcodes OP, OP-IMM, BRANCH, SYSTEM,
  MISC-MEM).
- Every other use, including LR/SC/AMO, is compared exactly.
- Covers Cov_RvkClr and Cov_RvkAmo show the clear path is reached
  (RESULTS.md §6).

### 6.3 Running

- E2E_REVOKE=1 adds +define+E2E_REVOKE (any spec build), replacing
  Env_NoRevoke.
- Exported by go.sh; may be combined with E2E_DERR; check_pyslang.py takes
  -DE2E_REVOKE.
- Deep hunts: fv2/mut/tcl/rvk_from.tcl (baseline: E2E_MUT_ACT_FROM=<mutant>
  on batch4/orig).

### 6.4 What is missing for an unbounded proof

- As for E2E_DERR (§5.4): no induction or liveness proof.
- Closing needs invariants for pending tag clears in place of Inv_F_NoRvk.

## 7. CHERIoTEn = 0 build (E2E_RV32)

E2E_RV32=1 (environment variable at mkrun time; +define+E2E_RV32):

- Proves kudu_top built with CHERIoTEn = 0 (no CHERIoT define, RegW = 32),
  KuduCfg1.
- Against the plain RV32 spec: spec_build VARIANT=rv32, Sources_rv32.mk,
  sail-riscv RV32IMCAB without the CHERIoT extension, installed in
  $E2E_TOOLS/upstream_spec/out_rv32.
- Same stages, flows and Env_*/Scope_* assumptions as the CHERIoT proof,
  except as listed below.
- Combinations: §2.

### 7.1 Harness changes

- Env_Pmode is dropped: cheri_pmode_i is free. Every RTL consumer masks it
  with CHERIoTEn (alu_pipeline passes the masked value to alu_decoder), so
  the proof also shows the CHERIoTEn = 0 core ignores the pin.
- spec/rv32_types.sv replaces ext_bounds.sv.
- Every register, PC and CSR value is a data capability (cheri.sv dataCap:
  address only, all other fields 0) on both sides.
- cap_eq_noaddr is 1, so capability comparisons compare addresses.
- Inv_B_Rv32DCap: every spec-side capability (spec_past_*, past_regs,
  follower and AMO-record writes) is a data capability, which the
  comparisons no longer imply.

### 7.2 Kudu-side encodings (follow KCheriEn, top.sv)

- mvendorid/marchid are the non-CHERI values (spec_instance.sv
  KMvendorId/KMarchId).
- mshwm/mshwmb are illegal CSRs (inv.sv f_csr_ill); there is no ASR check.
- Load/store checks use check_ls_err with pmode 0: no tag/permission/bounds
  faults, align faults only for AMOs.
- An illegal-CSR trap's mtval is the instruction.
- 64-bit (funct3 = 3) loads/stores are illegal.

### 7.3 CSR chain

With no sentries, mstatus.mie changes only at serialised steps, so:

- the CSR chain links mie (e_st_eq);
- a trap's post MPIE equals its pre-state MIE (e_trap_mst);
- an LSQ entry's issue-time kreq.mie equals its pre-state MIE
  (Inv_E_LsqKMie, Inv_E_CurKMie).

### 7.4 Stage 3

- Stage 3c: TrvkStuck holds trvk_outstanding (tied to 0, no gen_trvk) high
  in WAIT_TRVK.

### 7.5 RTL notes (CHERIoTEn = 0, benign)

- ir_decoder.sv decodes OPCODE_CHERI (0x5b) as a CSR-like LS instruction
  even without CHERIoT, but marks it illegal, so it traps at issue (inv.sv
  inv_csr_ok still accepts it at IR level).
- alu_decoder.sv:115 reads the raw cheri_pmode, which its caller has already
  masked.

## 8. CHERIoT build in pmode 0 (E2E_PMODE0)

E2E_PMODE0=1:

- Proves the CHERIoTEn = 1 build (CHERIoT define kept, RegW = 65), KuduCfg1,
  with cheri_pmode_i = 0 (Env_Pmode assumes !cheri_pmode_i).
- Against the same plain RV32 spec (out_rv32).
- Every RTL consumer uses CHERIoTEn & cheri_pmode_i, so the core should
  behave as an RV32 core.
- The flow templates add +define+E2E_PMODE0 and +define+E2E_RV32, so the
  RV32 harness of §7 applies (data-capability abstraction, mshwm/mshwmb
  illegal, RV32 CSR encodings), with the same exclusions (no E2E_IERR,
  E2E_DERR or E2E_REVOKE).

Differences from E2E_RV32:

- top.sv separates the build parameter KCheriEn (1) from the effective mode
  KPmode (0).
  - KPmode is used by the reference decoders' cheri_pmode_i and every
    pmode-semantic condition in inv.sv (e_st_eq, f_chk check_ls_err,
    CSpecialRW legality, is_cap/CLC legality, mret MPIE).
  - KCheriEn is used by the .CHERIoTEn bindings.
- f_fcap_wf keeps the full well-formedness check (65-bit capabilities).
- Inv_G_IrPccQ: the predicted-PCC update for a jalr (ir_stage dec_cjalr) is
  gated by cheri_pmode, so ir_pcc_cap_q follows ex1_pcc_cap_q.
- Inv_A_IraRd*/IrbRd* compare bits [31:0]: pmode 0 writes x16..x31, which
  the register file stores as 32 bits, while rf_rdata2_q snoops the full
  write data. The metadata is unused in pmode 0.
- Inv_A_KPccWF is dropped: the PCC metadata is unused in pmode 0, and the
  data-capability abstraction leaves the mtvec/mepc metadata free.
- Inv_P0_*Mshwm, Inv_P0_MCur: mshwm and mshwmb are illegal CSRs in pmode 0
  and the LSU never requests a store lowering (csr_lsu_wr_req_o needs
  cheri_pmode), so every tracked mshwm value stays at its reset value 0.
- Stage 3c: TrvkStuck uses the CHERIoT form (gen_trvk exists; WAIT_TRVK is
  entered after every flush in either mode).

## 9. KuduCfg2 (E2E_CFG2)

E2E_CFG2=1 (environment variable at mkrun time; +define+E2E_CFG2):

- Builds kudu_top with KuduCfg2 instead of KuduCfg1 (check/top.sv
  kudu_e2e_cfg, still with DCacheEn = 0).
- Combines with E2E_IERR, E2E_RV32 and E2E_PMODE0 (§2).
- Spec, checks and Env_*/Scope_* assumptions are unchanged. Only invariants
  that name KuduCfg1-only front-end state are swapped.

Front-end differences and the invariants that change:

- IR stage, StageBypass[1] (gen_no_stage1): removes the register-read stage.
  - Inv_A_IraRd*/IrbRd*/IraAddr/IrbAddr are dropped.
  - The s0 buffer is the 2-entry stage_fifo gen_stage0_direct (Inv_G_S0Full:
    full only with equal pointers).
  - The PC chain goes from IR0/IR1 straight to fetch_fifo64
    (Inv_G_PcS1Ft/PcNoneFt replace the s0 dual_fifo chain).
- IfCompDecEn = 1: IR entries hold IF-decompressed instructions. Group
  g_inv_ire (Inv_A_IrErrs/IrComp/IrCdec) ties each occupied word to a
  reference compressed_decoder run on its raw parcel c_insn.
- IfRdataBypass = 1: no prefetch input register, so fch_in_addr is the bus
  response address and Inv_G_FInD/FInA are dropped (check/fetch.sv).
- AltEnable = 0: no ALT table. Inv_G_FAlt*, FErrAlt and the s0 ALT
  invariants are dropped; Inv_G_AltIr is added.
- PredictUseBtb = 1 with BTB/JTB targets that branch_unit re-checks
  (Inv_G_PtkIr/EvenIr/KindIr, Inv_G_EvenBtb, Inv_G_EvenJtb: predicted
  targets are even; they may be stale).

## 10. KuduCfg3 (E2E_CFG3)

E2E_CFG3=1 builds kudu_top with KuduCfg3 (6-stage):

- KuduCfg3 differs from KuduCfg1 only in IrStageBypass = 2'b00.
- The IR s0 dual_fifo is instantiated with WrThrough = 0, so rd_valid is
  fill_status_q alone (one more cycle from fetch to IR).
- No harness invariant names the write-through path, so the KuduCfg1 model
  (inv.sv, fetch.sv) is used unchanged.
- E2E_CFG2 and E2E_CFG3 cannot be combined. E2E_CFG3 combines with
  E2E_IERR, and with E2E_RV32 or E2E_PMODE0.
- The extra IR stage makes some covers deeper: Cov_Irq needs depth 17 and
  the fetch-base C_Fetch* covers 6-9 ([RUNNING.md](RUNNING.md) §3, §4).

## 11. Other defines

| Define | Effect | Where |
|---|---|---|
| E2E_LIVE | includes check/live.sv (stage-3 liveness properties); stages 1 and 2 are unaffected | flow/stage3_setup.tcl, METHOD.md §6 |
| E2E_LIVE_NATIVE | adds the unbounded s_eventually forms of the liveness properties (for Jasper's liveness engines and the 3c mutants) | METHOD.md §6 |
| LV_B_PROG, LV_B_IRQ, LV_B_STEP (and LV_B_*) | override the stage-3 bounds; stage 3a ran with +define+LV_B_*=160 | harness analyze line of stage3_setup.tcl |
| E2E_MULPROD | opt-in Ext_K_MulProd/Hold in check/inv.sv (the multiplier K lemma assumed in the harness; not enough on its own, so Env_MulLemma is used) | METHOD.md §3.2 |
| KUDU_FORMAL_RTL | formal-only regfile read mux | README §6.1 "Formal-only RTL" |
| E2E_ZERO_WAIT | zero-wait bus (§3.5) | check/top.sv |
