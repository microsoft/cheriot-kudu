# Kudu fv2: proof method details

Detailed method behind [README.md](README.md) §4.4-§4.6 and §5.1-§5.3: the
environment assumptions, the fetch model, the arithmetic lemmas, and the
stage 2, mutation-testing and stage 3 methods. Build variants are in
[VARIANTS.md](VARIANTS.md); dated results in [RESULTS.md](RESULTS.md).

Contents:

- §1 Environment assumptions: 1.1 Scope decisions, 1.2 Pins and
  configuration, 1.3 Instruction scope, 1.4 Atomics, 1.5 Revocation, bus
  errors and interrupts, 1.6 Memory responses, 1.7 Dcache, 1.8 Data memory,
  1.9 Capability well-formedness, 1.10 Assumptions added in stage 2
- §2 Instruction fetch model: 2.1 The gap, 2.2 The fix
- §3 Arithmetic lemmas: 3.1 Divide lemma, 3.2 Multiply lemma
- §4 Stage 2 method: 4.1 Invariant groups, 4.2 Group E, 4.3 Capability
  WF, 4.4 PCC, 4.5 Group G, 4.6 Diagnostic sweep, 4.7 Final proof
- §5 Mutation testing method: 5.1 Passes, 5.2 Limits of the method
- §6 Stage 3 method (liveness): 6.1 Fairness, 6.2 Bounded response implies
  s_eventually, 6.3 Dwell lemmas, 6.4 Helper lemmas, 6.5 Exempt state,
  6.6 Plan, 6.7 Open items, 6.8 Known risk

## 1. Environment assumptions

These are the assumptions of the default build. Variants that add or drop
assumptions are in [VARIANTS.md](VARIANTS.md).

### 1.1 Scope decisions

- 2026-11-18: debug off, dcache off and no mtvec/mepc CSR accesses are kept
  for the whole e2e proof (stages 1-3), not only for stage 1.
- 2026-11-26: the A and B extensions were brought into scope (stages 1 and
  2 re-closed with them on 2026-11-27).

### 1.2 Pins and configuration (all in check/top.sv)

- cheri_pmode_i = 1 (Env_Pmode; free under E2E_RV32,
  [VARIANTS.md](VARIANTS.md) §7).
- Constant boot_addr_i (Env_BootAddr).
- hart_id_i free but stable after the first cycle (Env_HartId).
- debug_req_i = 0 (Env_NoDebugReq); no breakpoint triggers.
- dcache off: kudu_top is built with a local copy of KuduCfg1 with
  DCacheEn = 0 (cpuctrl.dcache_en then reads 0). This is a harness config,
  not an RTL change, and it stays off for the whole e2e proof.

### 1.3 Instruction scope (Env_InsnScope, check/top.sv insn_in_scope)

- Since review 1 (2026-11-25, fv_review_1.md gap 3) the scope is decided on
  the raw bits Sail decodes, not on Kudu's decode.
- Only 32-bit instructions are restricted; their bits are the memory word
  (Fetch_Iss*). Every 16-bit parcel is in scope, so a mis-expansion reaches
  the spec.
- Since 2026-11-26 the only exclusions are SYSTEM CSR accesses outside the
  whitelist and to mtvec/mepc. OP, OP-IMM (all of B, including illegal
  encodings) and the AMO opcode 0x2f (LR/SC/AMO, including illegal ones)
  are fully in scope.
- Whitelist: mstatus (0x300), misa (0x301), mie (0x304), mscratch (0x340),
  mcause (0x342), mtval (0x343), mvendorid/marchid/mimpid/mhartid
  (0xf11-0xf14) and mshwm/mshwmb (0xbc1/0xbc2).
- Excluded: mtvec (0x305) and mepc (0x341) (a Kudu/Sail divergence,
  [SPEC.md](SPEC.md) §4), mip, mstatush, the counters (mcycle, minstret,
  mhpm*, mcountinhibit), trigger, debug and PMP CSRs, cpuctrl, and the
  illegal-instruction trap for an unimplemented CSR number.
- The spec is fed mcycle = 0 and mcounteren = 0.
- Limitation: an excluded CSR access is not compared at all, so its trap
  outcome (ASR fault, illegal instruction, or retire) is unchecked, although
  it does not depend on counter values. The CHERI ASR allow-list for the
  counters is therefore not verified against Sail ext_check_CSR (see
  cheriot-ibex #109 and KUDU-078; README §6.1 "CSR permission check").
- The former Env_NoBrkpt assume is an assert (Scope_NoBrkpt: triggers
  cannot be armed). Scope_IsComp checks Kudu's length decode against the
  raw low bits.

### 1.4 Atomics

- An AMO is one spec step (st_special, special case CMPLX, harness signal
  s0_cmplx) but two cmplx_unit scoreboard entries and two bus requests
  (amo_flag 0100 read, 1000 write).
- The follower records both (amo_rec_*, amo_wr_ent_q), so the usual Cmt_*
  and Mem_* checks apply to each. Mem_AmoFlag checks data_amo_flag_o for
  every request (LR 0001, SC 0010).
- The SC outcome is free but tied: the spec's match_reservation input
  (spec*_sc_ok_i) must equal !data_sc_fail_i on the SC response
  (Mem_ScFail). The reservation lives in the memory, as in Kudu.
- A failing SC still issues a write request; its data and byte enables are
  unchecked, since the memory drops it.

### 1.5 Revocation, bus errors and interrupts

- No revocation (Env_NoRevoke, tsmap_rdata_i = 0), so tag comparisons are
  exact (review 1 gap 4). E2E_REVOKE replaces this:
  [VARIANTS.md](VARIANTS.md) §6.
- No data-bus errors (Env_NoDataErr, data_err_i = 0): load/store access
  faults from the bus (mcause 5/7) are not exercised. CHERI and
  misalignment faults, which Kudu raises itself, are in scope. E2E_DERR
  replaces this: [VARIANTS.md](VARIANTS.md) §5.
- No instruction-bus errors (Env_NoInstrErr, instr_err_i = 0). E2E_IERR
  replaces this: [VARIANTS.md](VARIANTS.md) §4.
- Env_IrqHeld: an asserted irq_* line stays asserted until the core saves a
  trap cause (any trap, not necessarily that interrupt's). Lines that drop
  before they are taken are not explored (review 1 gap 6).
- The spec's mip is Kudu's own mip register (check/abs.sv), so the wiring
  from irq_*_i to mip is not checked (review 2 gap 7). Kudu has no NMI.

### 1.6 Memory responses (check/top.sv, as fv1/fv_fcov_env.sv)

- A grant only answers a pending request (Env_InstrGntReq, Env_DataGntReq).
- A fetch request is granted within 0-3 cycles (Env_InstrGntWithin), a data
  request within 0-1 (Env_DataGntWithin).
- Each grant gets exactly one response, in order, in the cycle after it
  (Env_InstrRsp, Env_DataRsp, Env_*RspBy).
- These bounds are defines (E2E_IGNT_MAX, E2E_DGNT_MAX, E2E_IRSP_MAX,
  E2E_DRSP_MAX); the ghost queues and the helpers for longer delays are in
  [VARIANTS.md](VARIANTS.md) §3.

### 1.7 Dcache (decision 2026-12-02)

- The dcache stays outside the e2e proof. It is verified separately by the
  block-level proofs in dcache/ (dcache/README.md):
  - dcfv: forwarded load data equal memory;
  - lspfv/lspeq: with the cache on, ls_pipeline issues the same bus
    requests and commits the same results; forwarding is never stale; OBI
    stability.
- Bringing it into e2e was estimated at 1-2 weeks: mostly new stage-2
  register-correspondence helpers for LS forwarding (Group H assumes none),
  a tie between the forwarded value and the later bus response, and an
  expected 1.5-2x L0 run time.
- What this split leaves unverified:
  - the consumer side of LS forwarding: the issuer's RAW bypass from
    fwd_act/fwd_info and the operand selection in alu_pipeline and
    mult_pipeline (never exercised with DCacheEn = 0);
  - the block proofs' Env_* assumptions are not discharged against the
    core, in particular Env_FlushErr (flush only after a committed LS
    error), the AMO/complex issue rules and the one-outstanding-request
    protocol;
  - cpuctrl.dcache_en writes (cpuctrl is out of scope, see
    [README.md](README.md) §6.1).

### 1.8 Data memory

- There is no memory model. Load data and tags are free.
- The Mem_Rdata* assumes (check/checks.sv) only tie each bus response to
  the value the spec read for that load, after the request address, size
  and byte enables have been checked.
- Store-to-load data flow is therefore not checked end to end. Kudu has no
  store-to-load forwarding, and the dcache is off, so a load always reads
  the bus.
- The SC outcome is tied in the same way (Mem_ScFail, see Atomics).

### 1.9 Capability well-formedness

- Tagged capabilities loaded from memory are well formed (Mem_RdataCapWF in
  check/checks.sv, cap_well_formed in spec/cheri.sv): E <= 24 and decoded
  bounds 0 <= base <= top <= 2^32, using Sail getCapBoundsBits arithmetic.
- Justification: software cannot derive other encodings from the root
  capabilities, and Kudu and Sail handle them differently (Kudu's SCR write
  clears the tag of a cap whose base wraps; the PCC keeps only decoded
  bounds).
- Stage 2 should justify this with a memory invariant (every tagged cap in
  memory was stored from a register).
- Mem_SpecRdCapWF0/1 assume the same for the spec's load data at issue.
  Mem_RdataCapWFAny assumes it for every tagged bus response (including
  loads in a trap shadow, whose data still enter the LS write-back FIFO).

### 1.10 Assumptions added in stage 2

- No PC wrap (Env_NoPcWrap, check/top.sv): no issued instruction ends at
  2^32. Sail's CJAL/CJALR assert that the link cap at nextPC is
  representable, which fails when nextPC wraps to 0. sail_assert is a no-op
  in the SV build, so the spec writes a malformed cap (found by B_RegWF in
  s2ind40).
- No CSpecialRW read of a lossy MEPCC (Env_NoDivGRd0/1,
  check/spec_instance.sv, s2ind67; user decision 2026-11-21): no
  non-trapping CSpecialRW with rd != 0 and SCR MEPCC while the spec MEPCC is
  untagged with E > 24.
  - Under Kudu divergence G ([SPEC.md](SPEC.md) §4.13) that MEPCC came from a
    lossy PCC, and the read would expose Kudu's decoded bounds in rd (the
    LsWbData cex in s2ind67).
  - Extended in s2ind73 (f_mepc_lossy) to an E = 24 MEPCC whose T[8] is not
    canonical for its B[8]. The spec's main_inner hack (cheriot-ibex issue
    #11) clears PCC.B[8] at E = 24, a trap copies that PCC into MEPCC, and
    wC's encode/decode then recomputes T[8] from the cleared B[8], changing
    the top bound. Kudu returns the raw T, whose bounds match unmodified
    Sail (s2tmo1 Cmt_Wr cex).
- Env_FetchMem (§2), Env_DivLemma and Env_MulLemma (§3).

## 2. Instruction fetch model (check/fetch.sv)

### 2.1 The gap (found and fixed 2026-11-25)

- Until then the fv2 README said fetch data was "free, compared against the
  spec insn_bits at issue". It was not: Sail decodes insn_bits_of(ir_dec)
  (abs.sv), i.e. the bits Kudu itself issues, and nothing tied those bits to
  the memory at the PC.
- A front-end bug that issued the wrong bits for a PC (wrong lane or word
  in fetch_fifo64, a misaddressed request, stale ALT data, a reordered s0
  FIFO entry) passed every check, because Sail and Kudu then agreed on the
  same wrong instruction.
- The data side never had this gap: Mem_Rdata* tie load data to Sail's
  reads only after the request address/size checks.

### 2.2 The fix

- A frozen symbolic halfword address fch_a and value fch_h (free, never
  change; the divider-proof trick).
- Env_FetchMem: every fetch response whose granted 8-byte word covers fch_a
  returns fch_h in that lane. All other fetch data stays free.
- Fetch_Iss0 and Fetch_Iss1 assert, at every issue that Sail decodes, that
  the issued parcel at fch_a equals fch_h: the compressed parcel or low half
  when pc == fch_a, the high half of a 32-bit instruction when
  pc + 2 == fch_a. s0 is checked at every non-interrupt step, IDEX or IFERR,
  since 2026-11-29 (before only IDEX); s1 at every issue.
- As fch_a/fch_h are arbitrary, this proves that every issued instruction
  is the memory content at its PC.
- Assumption: memory is constant while it is fetched. Self-modifying code
  (stores to code, FENCE.I) and external writes to code are out of scope.
- Covers C_FetchIss* (compressed, 32-bit, high half, word-straddling,
  slot 1) show the check fires. Helper invariants Inv_G_F* are in §4.5.
- With E2E_IERR, each frozen word also has a frozen error flag fch_e
  ([VARIANTS.md](VARIANTS.md) §4.2).

## 3. Arithmetic lemmas

The iterative divider and the multiplier are intractable inside the
induction, so each is replaced by a lemma composed of two parts proven
outside the e2e harness: (K) the RTL computes the RISC-V M result; (S) Sail
computes the same function. Results: [RESULTS.md](RESULTS.md) §14.

### 3.1 Divide lemma (Env_DivLemma, check/spec_instance.sv, added in stage 2 / s2ind74)

- Statement: when multdiv32 reaches MD_FINISH with the operands, operator
  and signed mode latched from a recorded non-trapping DIV/DIVU/REM/REMU
  issue, imd_val_q[0] equals the recorded Sail wX result.
- K, simulation: div/tb_divk.sv (Verilator, no licence) checks every
  MD_FINISH against a reference under random flushes, idle gaps, input
  changes while busy and data_ind_timing.
- K1, formal (div/divfv.sv + div/divfv.tcl, Jasper, every multdiv32 input
  free): at MD_FINISH, imd_val_q[0] equals f_rdiv of the latched operands,
  operator and mode. f_rdiv is the RISC-V special cases around f_udiv, a
  restoring divider loop (Div_Result, under Env_DivLemma's DIV/REM, mode
  00/11 premise).
  - A joint 2-induction over per-state and per-counter helpers, with a
    from-reset base case.
  - The reference is the loop unrolled into a wire chain (Ref_Chain proves
    it equal to the loop), fed from frozen symbolic operands fa/fb/fsm.
    Each property is guarded by "the latched operands are fa/fb/fsm".
  - That is equivalent, by instantiating fa := op_a_q etc., but both
    induction time frames then share one reference circuit; without it the
    step times out.
- K2 (div/udiv_z3.py, z3): f_udiv equals unsigned / and % for all 32-bit
  inputs (loop invariant per step plus uniqueness of div/mod), and f_rdiv
  equals the RISC-V M DIV/DIVU/REM/REMU semantics, including a zero divisor
  and INT_MIN / -1.
- Rerun with div/divfv.tcl (and python3 div/udiv_z3.py, in
  $E2E_TOOLS/pyenv). The mutants are div/mut/d1_divzero.diff and
  d2_oneshift.diff (divfv.tcl header).
- S, by inspection of the generated spec (Sail execute_DIV/REM computes the
  same function): operands are sign/zero-extended to 128 bits.
  - DIV gives -1 on a zero divisor, else the truncating quotient, clamped
    to xlen_min_signed when signed and above xlen_max_signed.
  - REM gives the dividend on a zero divisor, else the truncating remainder
    (stub.sv: SV signed / and %, which truncate toward zero).
  - wX takes the low 32 bits.
- Harness side: Inv_H_DivFol/Busy/Wait/Done (check/inv.sv) tie the divider
  state to the record. Cmt_DivData reports the divide write data, so Cmt_Wr
  stays assumption-free.

### 3.2 Multiply lemma (Env_MulLemma, check/spec_instance.sv, added in stage 2, 2026-11-24)

- When multdiv32's mult_en_i is high, the harness records the issuing
  step's Sail operands (X(rs1), X(rs2)), instruction and wX result, and
  mirrors the multiplier's op_a/op_b/operator/signed_mode.
- Until the next enable, mult_result_o equals the recorded wX when the
  mirrored inputs, operator and signed mode match the recorded ones.
- K, Conformal LEC: the signed_mult_33x33_wallace tree equals a*b for all
  inputs (fv2/mult: run_mult.sh lec, four variants; b[32] = 0 and
  b[32] = 1 cover all inputs; run_mult.sh lecmut runs a mutated
  compressor).
- K, Jasper: the plStageNum = 5 pipeline gives product == $past(a*b) after
  an enable and holds it otherwise (fv2/mult: run_mult.sh mulpipe; P_Pipe,
  P_MulProd, P_Hold). mult_result_o selects [31:0] or [63:32] by the
  mult_op latched on enable.
- S, Jasper: the 256-bit product in the generated execute_MUL equals the
  66-bit signed product of the 33-bit sign/zero-extended operands
  (fv2/mult: run_mult.sh mulnarrow, P_eq; spec_mul_check.sh ties its
  narrowed spec to the build). By inspection, execute_MUL extends each
  operand by signed_rs1/rs2 and takes bits [31:0] or [63:32] for wX.
- Why a lemma: without it the solver had to equate two different
  multipliers whose operands are equal only through the spec's
  register-file mux. MulIss_C[1-4] timed out even with K assumed
  (Ext_K_MulProd/Hold in check/inv.sv, now opt-in with E2E_MULPROD), with
  the multiplier output cut, or with a narrowed spec.

## 4. Stage 2 method

### 4.1 Invariant groups

Invariants live in check/inv.sv, included by check/top.sv and followed only
by check/fetch.sv (the fetch-data part of group G). Groups:

- A: local RTL state (priv/mpp legal, debug off, LSU/lsu_if FSM, LSU
  error/CSR flags, CSR scope of the LSU request).
- B: harness past_* state legal (past priv/mpp in {M, U}).
- C: follower/scoreboard consistency, and shadow ordering:
  - a trapping or shadow sbd entry implies shadow_q;
  - every younger entry is shadow;
  - shadow_q comes from cmt_err_q or a non-shadow trapping entry;
  - ISSUE_SPECIAL never coincides with shadow_q.
- D: counts (sbd depth vs lsu_if/lsq; LS entries in the sbd == waw_fifo
  count == LSQ + outstanding response + wb_fifo; wb_fifo room and waw depth
  bounds).
- E: applied-CSR ghost e_cur_* (below).
- F: LS follower and LSU consistency: each LSQ entry, the current LSU
  request and the CSR check stages match their recorded spec step
  (Inv_F_Lsq*/Cur*/Chk*/Hold*/Lsif*/Lsu*: request, address, decode,
  privilege, trap and cause), the PCC (Inv_F_Pcc/PccBnd/PccSr) and the
  trap-shadow PC/PCC (Inv_F_ShPc/ShPcc/ShSrc).
- G: fetch data (below).
- H: GPR refinement and datapath: register file plus in-flight writers
  against past_regs (Inv_H_RegRf/RegPend), the issue-time splits
  (Inv_H_AluIss_C/X, MulIss_C), the data lemmas (AluData0/1, MulEx2Data,
  MulData, LsWbData) and the divider record (Inv_H_DivFol/Busy/Wait/Done).
- M: Special_Post/State_Mshwm.

### 4.2 Group E, the applied-CSR ghost e_cur_*

- It is the spec CSR state Kudu has applied so far, updated in program
  order when Kudu applies a step: a CSR instruction at csr_chk1_q from its
  LSQ entry's post-state; a serialised non-LS step or trap at ISSUE_SPECIAL
  from s0_post; a shadow trap at CMT_FLUSH from the frozen past_*.
- Inv_E_Cur_*: Kudu CSR == e_cur. Inv_E_Eq_*: e_cur == past_* when nothing
  is pending (no shadow, LSQ empty, no CSR op in flight). mshwm excluded.
- A first single-snapshot "lag" version failed BMC: CSR instructions issue
  from DECODE in either slot, not only at ISSUE_SPECIAL.
- A sentry CJALR sets/clears mstatus.mie at issue (EX1 is the issue cycle),
  so e_cur follows it immediately and a later non-mstatus CSR apply keeps
  it.
- Linking invariants: each LSQ entry also records the spec pre-state.
  Outside the shadow the entries chain e_cur -> pre(head),
  post(k-1) = pre(k), post(youngest) = past_*, and non-CSR entries leave
  the CSRs unchanged.
- mstatus.mie is left out of the chain except for mstatus/mie writes
  (sysctl.csrw), which are serialised and so the only entry pending.
- Not a bug: an LS trap takes MPIE/MEPCC from the error info captured at
  issue (has_pcc), so a CJALR in its shadow does not corrupt them.

### 4.3 Capability well-formedness (WF)

- inv_cap_ok: tagged caps survive the memory encode/decode round trip and
  are cap_well_formed.
- Required on the spec side (Inv_B_RegWF/PccWF/CsrWF) and on Kudu storage
  (Inv_A_RfWF/FwdWF/CsrWF, the ALU/mult write-back results and every LS
  write-back FIFO slot). The spec reads its operands from Kudu, so WF must
  hold on both.
- Write-back WF (AluWbWF0/1, MulWbWF, MulEx2WF) only covers rd != 0: the
  register file has no x0 flops, so a JAL/AUIPCC/CJALR result aimed at x0
  is discarded and may be malformed.
- Inv_A_MulEx2WF covers the mult EX2 result (CJALR link or CSetBounds),
  Inv_A_LsuCs1WF the cs1 capability of an LSU CSR request (the SCR write
  data), and f_kreq_we_ok requires it for CSR LSQ entries.
- Inv_A_KPccWF (inv_kpcc_ok) covers Kudu's ex1_pcc_cap_q: E <= 24,
  perms == expand_perms(cperms), base/top aligned to 2^E,
  base <= top <= 2^32, length <= 2^(E+9), and pcc2sail of it passes
  inv_cap_ok. ir_pcc_cap_q is excluded: it is only a fetch-check prediction
  and may be stale.

### 4.4 PCC

- The Sail PCC address is not the PC (CJALR keeps cs1's address, a trap
  installs MTCC, MRET MEPCC).
- Inv_F_PccBnd therefore decodes bounds at past_pcc.address, and
  Inv_F_ShPcc ties past_pcc to mtvec, address included, inside a trap
  shadow.

### 4.5 Group G, fetch data (check/fetch.sv, for Fetch_Iss0/1)

- Ghost fch_rsp_addr / fch_in_addr hold the granted address of the response
  on the bus and in the prefetch input register.
- fetch_fifo64 entry i holds word instr_addr_q[31:3] + i. The input
  register, the due response and the held or next request
  (stored_addr_q / fetch_addr_q) are the following words unless discarded
  by a branch (Inv_G_FInA/FBusA/FHeld/FNext). The fifo has room for all of
  them (Inv_G_FRoom).
- Data invariants carry "lane at fch_a == fch_h" through the input
  register, the fifo entries (Inv_G_FQD), the ALT table (a live entry holds
  the words just below nxt_addr, Inv_G_FAltD), the s0 FIFO (raw parcels,
  Inv_G_FS0D) and IR0/IR1 (Inv_G_FIr0D/FIr1D).
- An IR entry that owns an ALT entry falls through to its first word
  (Inv_G_FS0Alt/FIr0Alt/FIr1Alt), and each ALT id has at most one in-flight
  owner (Inv_G_FAltU), so a restored ALT entry lines up with the corrected
  PC.
- Over the outstanding-response count: Inv_G_FOut, Inv_G_FBusA per entry,
  Inv_G_FDiscP/FDiscH/FHeldRm ([VARIANTS.md](VARIANTS.md) §3.2).

### 4.6 Diagnostic sweep

- Each invariant is first BMC-checked from reset (s2invbmc runs).
- It is then 2-induction-checked: free initial state (-init_state empty,
  assume no reset, assume past_valid), every other property assumed on all
  cycles, the target assumed only on the first 2 cycles
  (assume -from_assert p -bound 2) and proven at trace length 3.
- "cex 3" means a genuine step failure relative to the others;
  "undetermined 4" means the step holds.
- Mutual same-cycle assumption is circular, so the sweep is diagnostic
  only. The final proof is a monolithic/step-ordered prove with all
  invariants as asserts.

### 4.7 Final proof: step-ordered (levelled), sound by induction on (time, level)

- L0: each property proven with every property assumed on the first 2
  cycles.
- L1: AluData0/1 and MulEx2Data, with the issue-time splits AluIss_C/X and
  MulIss_C assumed on all cycles.
- L2: Cmt_Wr[0/1] and Reg_Cont*, with the L0 helpers, L1, MulData and
  LsWbData assumed on all cycles.
- Base case: from-reset BMC; every helper lemma and issue split must be
  cex-free above the induction depth of 3.
- MulIss_C[1-4] pass only with Env_MulLemma (§3.2). Every other property
  was proven without that assumption, so its result also holds with it.

## 5. Mutation testing method

A mutant is a one-line RTL change (fv2/mut/<batch>/<name>/mut.diff, e.g.
fv2/mut/batch1/m*/mut.diff; rerun
any mutant with fv2/mut/run_mutant.sh, see fv2/mut/README.md). It is run
through the harness unchanged. A mutant counts as caught when any property
the stage-2 proof relies on gets a counterexample. Batch tables:
[RESULTS.md](RESULTS.md) §15.

### 5.1 Passes

- Pass 1, fv2/mut/tcl/bmc12.tcl: from-reset BMC of the 95 non-Inv asserts,
  trace length 12, 20 min per mutant. In that time the BMC reaches only
  depth 8-9 (the first retirement needs depth 6-7), so it sees one or two
  instructions.
- Pass 2, fv2/mut/tcl/step12.tcl (E2E_MUT_TAG=step|step3|step4): the
  stage-2 induction step (§4.7, L0 form: free state, every property assumed
  for 2 cycles, checked at length 3) on the properties relevant to each BMC
  escapee. Every property that fails there must step-pass on the real RTL,
  so the failure is due to the mutant.
- Activation covers (batch 3 on): each mutant has Act_<name> (the mutated
  logic produces a different value) and its negation Dorm_<name>. A mutant
  whose Dorm_ step-passes cannot be caught under the current assumptions:
  it is dormant.
- Deep step (batch 3): k = 8, every property assumed for 8 cycles, since
  some effects show only at the trap or commit several cycles later.
- Deep hunt (batch 4): from-reset BMC reaches only about 10-13 cycles in an
  hour, and bugs needing a bus error or a revocation plus a trap or commit
  take 12-17 cycles. The hunt first covers Act_<name> (or a sharper hazard
  cover), then runs `prove -from <cover>` on the mutant's relevant
  properties, so the search starts at the end of the cover's witness (found
  traces include that prefix).
- Baseline: the same `prove -from` is run on the unmutated RTL (orig/); a
  mutant counts as caught only when the baseline finds no cex.

### 5.2 Limits of the method

- Env_MulLemma/Env_DivLemma would mask a bug inside the multiplier or
  divider datapath itself. Those blocks are covered by the block-level
  LEC/Jasper proof (multiplier) and the divfv Jasper + z3 proof (divider)
  instead (§3).
- CSR_Post_* check CSR instructions only. MRET's mstatus update is checked
  at the serialised point (Special_Post_*).

## 6. Stage 3 method (liveness)

Stage 2 is a safety result: every step Kudu makes is a spec step. A core
that hangs passes it vacuously. Stage 3 shows that Kudu keeps stepping.

### 6.1 Fairness

Fairness is already in the environment (§1):

- Fetch requests are granted within 4 cycles, data requests within 2
  (default bounds: grant delay 0-3 and 0-1 cycles, §1.6), and each grant
  gets one response in the next cycle.
- Interrupt lines stay up until taken; there is no debug and no bus error.
  With E2E_IERR, instruction-bus errors are allowed.
- So every liveness property can be stated as bounded response ("within B
  cycles"), i.e. as a safety property over a saturating harness counter,
  and proven with the stage-1/2 machinery.
- The unbounded forms (s_eventually, +define+E2E_LIVE_NATIVE) are kept for
  Jasper's liveness engines and for the mutants.

### 6.2 Bounded response implies s_eventually

- Live_<name> proven for unbounded time means that on every reachable
  trace DONE (or the end of WAIT) comes within B cycles, which is strictly
  stronger than s_eventually.
- That the native forms stay undetermined (Jasper's liveness engines make
  no progress on this cone: Live_EvProgress reaches bound 1 in an hour) does
  not weaken the result; they are only a cross-check.
- The argument rests on:
  - the counters: each saturates and is wider than its bound (LV_DWELLW 16
    bits for the global lemmas, B <= 14900), so a count cannot wrap past B;
  - the environment assumptions of §1 (bounded bus latency, interrupt
    lines held until taken): liveness holds only under them, which is why
    review 1 gap 6 (below) drops Env_IrqHeld;
  - non-vacuity: the assumptions must not cut off the traces on which the
    design would hang. The Cov_Live_* covers and the deadlock mutants (3c),
    each killed by its bounded lemma, check this.

### 6.3 Dwell lemmas

Dwell lemmas (check/live.sv, included by top.sv only with +define+E2E_LIVE):
LV_DWELL counts consecutive cycles in which WAIT holds and DONE has not
happened, asserts Live_<name>: count < B, and covers count == B/2
(Cov_Live_<name>).

| Property | WAIT | DONE | B |
|---|---|---|---|
| Live_Progress | not (SLEEP and no interrupt pending) | non-shadow spec step (s0_upd or s1_upd) | 14900 (LV_B_PROG) |
| Live_StepK | same | any issue (s0_step or s1_step); Kudu-only cone | 14000 (LV_B_STEP) |
| Live_D_Shadow | shadow_q (trap taken, squashed instructions in flight) | cmt_flush | 800 |
| Live_Irq | issuer handle_irq (pending and enabled) | s0_irq | 14100 (LV_B_IRQ) |
| Live_Wake | SLEEP and irq_pending implies not SLEEP next cycle | | 1 |
| Live_D_Boot/Flush/Special | RESET/BOOT_SET, CMT_FLUSH, ISSUE_SPECIAL | | 3 / 2 / 2 |
| Live_D_Trvk | WAIT_TRVK | | 8 |
| Live_D_TrvkO | trvk_outstanding (high through back-to-back CLCs) | a lookup leaves stage 2 (clc_valid_q[2]) | 4 |
| Live_D_Cmt0, D_Final | WAIT_CMT0, WAIT_FINAL (scoreboard drain) | | 800 |
| Live_D_Cmt0E, D_FinalE | the same with an empty scoreboard (only trvk lookups left) | | 8 |
| Live_D_WCmplx, D_Cpx | WAIT_CMPLX; cmplx_unit busy | ; cmplx_instr_done | 32 |
| Live_D_Fetch | DECODE, no ir0 | | 16 |
| Live_D_Issue | DECODE with ir0 (hazard / full scoreboard) | a step, handle_special or cmt_err | 800 |
| Live_D_IssueE | the same with an empty scoreboard | the same | 16 |
| Live_D_SbdHd | scoreboard head valid | head dequeued or flush | 96 |
| Live_D_HdA0, D_HdA1, D_HdLs, D_HdMul | split of D_SbdHd for induction: head valid, its pl bit (alu0, alu1, ls, mult) set, no latched commit error | head dequeued or flush | 16, 16, 48, 48 |
| Live_D_CmtErr | latched commit error (cmt_err_q) | flush | 16 |
| Live_D_Lsq | follower LSQ not empty | lsq_go, a commit or a flush (the head can wait behind a divide at the scoreboard head) | 100 |
| Live_D_Lsu | LSU outstanding_resp_q | lsu_resp_valid | 12 |
| Live_D_Div | divider not idle | MD_FINISH (about 37 cycles worst case) | 40 |

- The 800 bounds and the global ones use wider counters (LV_DWELLW: 10 and
  16 bits).
- The defaults above follow from the ranking lemmas below. Override with
  +define+LV_B_PROG/LV_B_IRQ/LV_B_STEP ([RUNNING.md](RUNNING.md) §5).

### 6.4 Helper lemmas (Live_R_*)

Helper lemmas (Live_R_*): most dwell lemmas are not inductive on their own.
They are proven from relational lemmas over the dwell counters and design
state:

| Lemma(s) | Statement |
|---|---|
| R_HdPl, R_HdA0/A1/Ls/Mul, R_HdErr, R_HdMulDiv | the head has one pipeline bit; D_SbdHd's count equals the per-pipeline count (or D_CmtErr + 48 for an erroring head) |
| R_LsqHd | D_Lsq <= D_SbdHd + 2 (every LSQ entry has a scoreboard entry) |
| R_SbdN | scoreboard count n <= 8, head valid iff n != 0 |
| R_Cmt0Rk/Tl, R_FinalRk/Tl, R_IssRk/Tl | ranking of the drain: count <= D_SbdHd + 96 * (8 - n) while n != 0, <= 769 + D_*E once empty |
| R_ShRk/Tl | the same for the trap shadow over the non-shadow entries, then D_CmtErr |
| R_IssWr, R_IssTr, R_IssRdy | with an empty scoreboard every write reservation is held by an in-flight writer that still owns its WAW token (lv_tok: wb_fwd_valid_q, the waw_fifo bit, or the mult ex2_fwd_ok), and every tag-revocation reservation of x_i by an in-flight capability load to x_i (LSQ, LSU or wb_fifo; lv_clcw) or the trvk stage; a shadow or erroring entry or a flush also counts. All pipelines are ready (for D_IssueE) |
| R_TrsvTs, R_TrsvSp | R_TrsvTs: a held reservation implies cheri_tsafe_en (a free state without it never runs the clearing revocation lookup). R_TrsvSp: no reservation in ISSUE_SPECIAL, WAIT_FINAL, WAIT_CMPLX or SLEEP (tsafe_en changes only by a special-path CSR write, which starts after the scoreboard and the trvk pipeline drained) |
| R_StepFl, R_StepNl, R_StepPh, R_StepP | issuer phase ranking between steps: after a flush or a non-step special case the issuer moves only forward through a fixed table of at most 16 phases |
| R_StepRk | StepK <= current phase dwell + 801 * phases so far (each phase < 800) |
| R_IrqStep, R_ProgSh, R_ProgSt | Irq <= StepK + 2; Progress <= D_Shadow + 1 in a trap shadow, <= StepK + 802 outside it |

- R_IssWr/R_IssTr were found as 2-induction steps (step template: every
  proven assert assumed for 2 cycles) and then proven from reset.
- On the round-c3 harness R_IssTr no longer converges from reset. It closes
  by 2-induction (flow/stage3_live_step.tcl) together with R_TrsvTs and
  R_TrsvSp ([RESULTS.md](RESULTS.md) §3.3).

### 6.5 Exempt state

- The only exempt state is WFI asleep with no interrupt pending
  (cs_registers irq_pending).
- Live_Wake shows that it ends as soon as one is pending, and Live_Irq that
  it is then taken (unless an instruction ahead of it clears mstatus.MIE,
  which drops handle_irq and resets the count).

### 6.6 Plan

- 3a, flow/stage3_live_bmc.tcl: from-reset BMC (depth 24) of all Live_* and
  Cov_Live_* (early hangs; reachability witnesses for the bounds). Set the
  bounds from these and from the structural worst case above; never weaken
  a WAIT or DONE to make a bound hold.
- 3b, flow/stage3_live_prove.tcl: unbounded proof from reset, one lemma at a
  time in dependency order (units, issuer states, global), each proven
  lemma assumed for the next.
  - All Inv_*/Mem_* invariants (proven in the current stage-2 round) are
    assumed too (helperRe). Without them the lemmas fail induction from
    unreachable states, even with every other Live_ lemma assumed (D_Cpx and
    D_WCmplx were undetermined with no or only Kudu-local helpers and proven
    with all of them, in 17-45 minutes). This pulls the spec into the cone
    and needs about 110 GB.
  - If a lemma still does not converge, add a finer dwell lemma (e.g.
    D_SbdHd is split by the head's pipeline: D_HdA0/A1/Ls/Mul, D_CmtErr) or
    a Live_R_* relational or ranking lemma (table above).
  - Live_Progress then follows from Live_StepK and Live_D_Shadow (after the
    flush every step is non-shadow).
  - The order list in the template is the assume-guarantee order (each
    lemma was proven assuming only those before it); all 58 Live_* lemmas
    are proven.
- 3b step, flow/stage3_live_step.tcl: the lemmas listed in stepLemmas of
  stage3_live_prove.tcl (R_TrsvSp, R_IssTr) close by 2-induction instead.
  - Free initial state, every assertion assumed for 2 cycles, each of
    R_TrsvTs, R_TrsvSp and R_IssTr checked at cycle 3 (undetermined at
    bound 4 = pass).
  - stage3_live_prove.tcl then needs only their base case: it gives them 30
    minutes and assumes them (logged STEPBASE) when they are undetermined at
    bound >= 3 from reset.
  - This is sound only together with a passing step run on the same build.
- 3c, flow/stage3_live_mut.tcl: deadlock mutants (TrvkStuck, CmplxNoDone,
  LsuNoResp, NoWake), each a stopat plus an assumption. Each must be killed
  by its listed bounded Live_* properties (the native s_eventually forms ran
  too, but stayed undetermined at bound 1 in every mutant).
  - Since 2026-12-08 each mutant's prove stops at its first cex
    (set_prove_stop_on_cex_limit 1). One cex kills the mutant, so the
    verdict is unchanged, but the engines no longer keep unrolling the
    other properties to depth 80 for the full 240 min.

### 6.7 Open items

- Reach the missing Cov_Live_* covers (round c3: 23 of 31 in the default
  build, 25 with E2E_IERR; deeper BMC or a cover-only run with raised
  bounds) as vacuity evidence for each bound.
- Review 1 gap 6 (fv_review_1.md): also run 3a/3b without Env_IrqHeld for
  Live_Wake/Live_Irq (a line that drops before it is taken), and derive the
  spec mip from the irq_* inputs rather than from Kudu.
- Write up the end-to-end argument: stage 2 (every Kudu step is a spec
  step) plus stage 3 (a non-shadow spec step within LV_B_PROG cycles unless
  asleep with nothing pending) gives observational equivalence with the
  Sail model under the §1 environment.

### 6.8 Known risk

Known risk: if cmplx_unit's result ever arrived with lspl_rdy low in
WAIT_CMPLX, the committer would pop it and cmplx_unit would hang
(Inv_A_CpxCmt rules this out in stage 2; Live_D_Cpx checks it directly).

