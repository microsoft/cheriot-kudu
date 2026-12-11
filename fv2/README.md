# Kudu end-to-end formal verification (fv2)

This directory holds the JasperGold proof that kudu_top is trace-equivalent to
the cheriot-sail model. This README covers the goal, the harness, the
assumptions, the proof method and the limits of the proof.

Status: the current status of every stage, configuration and build is kept in
one place, doc/dv/docs/formal/fv2.md (DV docs site, Formal > fv2 end-to-end
proof). The results behind it are in [RESULTS.md](RESULTS.md).

- Every result holds only under the assumptions of §4.4
  ([METHOD.md](METHOD.md) §1) and [VARIANTS.md](VARIANTS.md), and within
  the limits of §6.1.
- Nothing here is part of the regression or of fv1/ (the per-module and fcov
  FV flows, see fv1/README.md).

Contents:

- §1 Overview: 1.1 Goal, 1.2 Method in brief, 1.3 Document map
- §2 Spec interface
- §3 Micro-architecture facts the harness relies on
- §4 Proof architecture: 4.1 Spec evaluation point, 4.2 Abstraction
  function, 4.3 Follower and checks, 4.4 Environment assumptions,
  4.5 Instruction fetch model, 4.6 Arithmetic lemmas
- §5 Stages: 5.1 Stage 2 method, 5.2 Mutation testing, 5.3 Stage 3 method
- §6 Soundness checklist: 6.1 Limitations
- §7 Layout
- §8 Running the flow (moved)

## 1. Overview

### 1.1 Goal

Prove that kudu_top is observationally (trace) equivalent to the serial
machine defined by cheriot-sail.

- Default build: KuduCfg1, CHERIoTEn=1, cheri_pmode_i=1.
- Other builds (KuduCfg2, KuduCfg3, RV32 and pmode 0, bus errors,
  revocation, bus timing): [VARIANTS.md](VARIANTS.md).

### 1.2 Method in brief

The method follows CHERIoT-Ibex (Ploix, Armstrong, Melham et al., arXiv
2502.04738; flow in cheriot-ibex/dv/formal), adapted to Kudu's dual-issue,
scoreboarded pipeline.

- The Sail spec is compiled to SystemVerilog (one combinational step per
  instruction) and instantiated next to kudu_top ([SPEC.md](SPEC.md)).
- At issue, the harness feeds the spec the instruction and the operands
  Kudu uses (§4.1, §4.2).
- A follower records the spec outputs per scoreboard entry; SVA checks
  compare them with what Kudu commits, writes to memory and traps (§4.3).
- Stage 1 checks this by bounded model checking, stage 2 proves it for
  unbounded time by induction, and stage 3 proves that Kudu keeps stepping
  (§5).

### 1.3 Document map

| File | Contents |
|---|---|
| README.md | this file: goal, harness, summary of the assumptions and the method, soundness, limitations |
| [METHOD.md](METHOD.md) | method details: environment assumptions, fetch model, arithmetic lemmas, stage 2, mutation testing and stage 3 methods |
| [SPEC.md](SPEC.md) | toolchain, golden model, Sail fixes, deliberate spec deviations, known Sail issues, spec change log, building the toolchain and the spec |
| [VARIANTS.md](VARIANTS.md) | every build variant and define (E2E_*): harness changes, assumptions added or dropped, allowed combinations |
| [RESULTS.md](RESULTS.md) | dated results: rounds, runs, job IDs, depths, run times, memory, per-configuration results, mutation tables |
| [RUNNING.md](RUNNING.md) | how to run the flow: run directories, templates, job sizes, queueing, keeping fv2 in step |
| [CEX_TRIAGE.md](CEX_TRIAGE.md) | every counterexample found and how it was resolved |
| fv_review_1.md, fv_review_2.md | external reviews of the proof and their action items |
| doc/dv/docs/formal/fv2.md | current status of every stage, configuration and build |

## 2. Spec interface (sail_ibexspec)

- One combinational step per call: inputs are the pre-state
  (x1..x31 as t_Capability, PCC, nextPC, CSRs), insn_bits and mode
  (IDEX, IFERR, IRQ); outputs are the post-state and main_result.
- Side effects are exposed as fun2wires ports: wX/wC (register write),
  read_ram/write_ram (2 granules each, addr/data/be), __ReadRAM_Meta /
  __WriteRAM_Meta (tag), mem_read_cap_revoked (revocation bit lookup).
- misa.E selects RV32E at run time. Kudu reports E=1 when cheri_pmode=1
  (cs_registers.sv:132-146), matching the Ibex harness.
- Ibex-only state (nmi, nmi_mode, mstack*) is tied off: Kudu has no NMI.

## 3. Kudu micro-architecture facts the harness relies on

All paths relative to kudu_top.

| Topic | Fact | Source |
|---|---|---|
| Program order | ir0 = ira_is0 ? ira : irb; ir1 the other | issuer.sv:285 |
| Issue | ir0_normal_issued / ir1_issued, only in CSM_DECODE | issuer.sv:305-342, 749 |
| Slot-1 restrictions | never sysctl, cmplx (AMO), error, brkpt, or after a CJALR (pmode) | issuer.sv:753-758 |
| Same-pair RAW | allowed; slot 1 gets slot 0's result by forwarding | issuer.sv:410-417 |
| Same-pair WAW | serialised (wr_req_conflict) | issuer.sv:422 |
| Serialised ops | sysctl (wfi/ecall/ebreak/mret/dret/fence.i, CSR writes to mstatus/mie), AMO, IRQ, debug, issue-time errors wait in CSM_WAIT_CMT0 until the scoreboard is empty | issuer.sv:505-540, 760-775 |
| Other CSR ops | executed in order inside ls_pipeline (csr_* ports), with loads/stores | kudu_top.sv:508-525 |
| Commit | sbd_fifo (8 entries, 2 wide) in order; committer dequeues via sbdfifo_rd_rdy | committer.sv:89-114 |
| GPR writes | 3 ports; rf_we2 = LSU (early/late load); priority 2 > 1 > 0 | committer.sv:113-179 |
| Exceptions | committer cmt_err -> issuer CSM_CMT_FLUSH -> cmt_flush to all pipes, pc_set to handler | issuer.sv:494-505 |
| Memory | data_req_o is driven by the LSU state machine, before commit; misaligned non-cap accesses split | load_store_unit.sv:344-441 |
| dcache | loads to cacheable addresses can hit without a bus access; enabled by cpuctrl.dcache_en (reset = CFG.DCacheEn) | dcache.sv, cs_registers.sv:1560 |
| Revocation | load filter (trvk) clears tags of loaded caps late; CLC destinations reserved until trvk | issuer.sv:450-490, ls_pipeline.sv |


## 4. Proof architecture

### 4.1 Where the spec is evaluated

The spec is evaluated at issue: in CSM_DECODE when ir0/ir1 is issued, or in
CSM_ISSUE_SPECIAL for serialised instructions and IRQs.

- At that point the instruction bits, the PC and the operand values actually
  used (forwarded) are known. This is the Ibex "ID/EX" point.
- Two chained spec instances: spec0's pre-state is the architectural state
  after every older instruction; spec1's pre-state is spec0's post-state
  (same pair).
- A single issued instruction uses spec0 only.

### 4.2 Architectural pre-state (abstraction function)

Kudu's register file and CSRs lag behind issue (older instructions may be in
flight), so the pre-state is not read from the RF/CSRs directly. It is built
as follows.

- GPRs: the operands Kudu itself supplies (ira/irb_full_data2_fwd), for the
  registers the instruction reads. Unread registers are left free (Ibex
  "reg_driven" trick).
- Continuity: a shadow architectural state (spec_past_*) is updated from
  each spec step's post-state. Properties require each later pre-state to
  equal spec_past_*. This chains the instruction stream and catches wrong
  forwarding, a wrong RF write or a lost CSR update.
- CSRs, serialised instructions: they see committed CSR state
  (cs_registers_i.*_q).
- CSRs, other instructions: they read or write CSRs only through
  ls_pipeline, whose in-order execution makes cs_registers state correct
  when the CSR op executes. The spec step for a CSR op takes its CSR inputs
  from spec_past_*, and the check compares the CSR effect when ls_pipeline
  performs it.
- PCC: ex1_pcc_cap / ir_pcc_cap plus the instruction PC from ir*_dec.pc.

### 4.3 Follower and checks

Each issued instruction gets a follower entry, keyed by its scoreboard slot.

- It holds the spec outputs: wX/wC, next PC/PCC, memory ops, CSR post-state,
  main_result/exception.
- It advances with Kudu's own sbd_fifo pointers and is cleared by cmt_flush,
  so it needs no separate pipeline model.

Checks, one SVA group per instruction class:

| Check | When | Compared |
|---|---|---|
| Next PC | next issued instruction (or pc_set target) | spec nextPC / nextPCC |
| GPR write | committer rf_we* for this entry | wX/wC (address, data, capability) |
| Memory | LSU data_req_o for this entry (alt-LSU lemma) | read_ram/write_ram/meta: addr, be, wdata, is_cap |
| Load data | committer write of a load | spec result given the bus rdata |
| Exceptions | cmt_err / CSM_CMT_FLUSH and handler entry | main_result, mcause, mtval, mepc(c), handler PC |
| CSR | cs_registers write enables | spec CSR post-state |
| IRQ | CSM_ISSUE_SPECIAL with IRQ | mode=IRQ step |

### 4.4 Environment assumptions

Every assume of the default build is a named environment fact with a
justification, not a silent cut point. Full list: [METHOD.md](METHOD.md) §1.

- Pins and scope: cheri_pmode_i = 1, debug off, dcache off; only some CSR
  accesses (mtvec/mepc and those outside a whitelist) are out of scope.
- Environment: no revocation and no bus errors; interrupt lines held until
  taken; bounded grant and one in-order response per grant.
- Memory: no memory model; load data tied to the spec's read (Mem_Rdata*);
  tagged capabilities from memory are well formed.
- Added in stage 2: Env_NoPcWrap, Env_NoDivGRd0/1, plus Env_FetchMem (§4.5)
  and the arithmetic lemmas (§4.6). Build variants: [VARIANTS.md](VARIANTS.md).

### 4.5 Instruction fetch model (check/fetch.sv)

Sail decodes the bits Kudu issues, so these bits must be tied to memory
separately (gap found and fixed 2026-11-25).

- A frozen symbolic address and halfword (fch_a, fch_h) is returned by every
  fetch covering fch_a (Env_FetchMem).
- Fetch_Iss0/1 assert that every issued parcel at fch_a equals fch_h, so
  every issued instruction is the memory content at its PC.
- Assumes memory is constant while fetched. Details: [METHOD.md](METHOD.md) §2.

### 4.6 Arithmetic lemmas

The divider and the multiplier are intractable inside the induction, so each
is replaced by a lemma (Env_DivLemma, Env_MulLemma) proven outside the e2e
harness in two parts.

- (K) the RTL computes the RISC-V M result: Jasper, z3 and Conformal LEC
  proofs in div/ and mult/.
- (S) Sail computes the same function: Jasper (multiplier) or inspection
  (divider). Details: [METHOD.md](METHOD.md) §3; results: [RESULTS.md](RESULTS.md) §14.

## 5. Stages

Results of every stage: [RESULTS.md](RESULTS.md). How to run them:
[RUNNING.md](RUNNING.md).

| Stage | Scope | Exit criterion |
|---|---|---|
| 0 | toolchain, spec generation, design (this doc) | the spec elaborates with kudu_top in JG |
| 1 | bounded per-instruction checks for ALU, branch, jump, CJALR, load/store, CSR, mult/div, single- and dual-issue | (a) every Cov_* cover covered (non-vacuity); (b) no CEX within the exhaustive bound reached by the bounded engines (B/B4/K, default and E2E_ZERO_WAIT environments), with the bound per property recorded; (c) no CEX from a depth-40 bug hunt (engines L/Ht); every CEX explained, real bugs reported |
| 2 | unbounded: invariants (follower/scoreboard consistency, DTI on RF/CSR caps, memory alt-LSU lemmas), continuity across both slots | all stage-1 properties proven unbounded: step-ordered 3-induction plus from-reset base case (§5.1, [METHOD.md](METHOD.md) §4.7), under the §4.4 assumptions (incl. Env_DivLemma, Env_MulLemma) |
| 3 | liveness: Kudu keeps making spec steps (no deadlock or livelock) unless asleep in WFI with no interrupt pending; a pending enabled interrupt is taken; WFI wakes (§5.3, [METHOD.md](METHOD.md) §6) | (a) every Live_* bounded-response property proven unbounded (Live_D_* dwell lemmas, Live_StepK, Live_Wake, Live_Irq from reset; Live_D_Shadow and Live_Progress with the stage-2 invariants); (b) every Cov_Live_* cover hit; (c) every deadlock mutant (flow/stage3_live_mut.tcl) killed; bounds recorded |

- Stage 1: exhaustive BMC to depth 20-30 is not feasible (cost grows about
  3.5x per cycle); deeper guarantees come from stage 2.
- Stages 2 and 3 together give the top-level theorem: every Kudu run is an
  infinite sequence of spec steps (or a WFI wait).

### 5.1 Stage 2 method

Invariants (check/inv.sv, groups A-H and M) relate Kudu's state, the
follower and the shadow architectural state; fetch-data invariants (group G)
support Fetch_Iss0/1.

- Each invariant is BMC-checked from reset, then 2-induction-checked as a
  diagnostic sweep.
- The final proof is step-ordered (levels L0, L1, L2), sound by induction
  on (time, level), with a from-reset base case.
- Details: [METHOD.md](METHOD.md) §4.

### 5.2 Mutation testing method

One-line RTL mutants check that the harness catches real bugs. A mutant is
caught when a property the stage-2 proof relies on gets a counterexample.

- Passes: from-reset BMC, then the stage-2 induction step (L0 form), then
  deep step and deep hunts from covered prefixes, against an unmutated
  baseline.
- Act_/Dorm_ activation covers show whether a mutant is dormant under the
  assumptions. Details: [METHOD.md](METHOD.md) §5; batch tables:
  [RESULTS.md](RESULTS.md) §15.

### 5.3 Stage 3 method (liveness)

Stage 2 is a safety result, which a hung core passes vacuously; stage 3
shows that Kudu keeps stepping.

- Fairness is in the environment (§4.4), so each liveness property is a
  bounded response (Live_*: "within B cycles"), proven as safety over a
  saturating counter (check/live.sv, +define+E2E_LIVE).
- Dwell lemmas, Live_R_* ranking lemmas, the plan (3a BMC, 3b proof, 3b
  step, 3c deadlock mutants) and the open items: [METHOD.md](METHOD.md) §6.

## 6. Soundness checklist

- Every environment assumption is listed with its justification
  ([METHOD.md](METHOD.md) §1,
  [VARIANTS.md](VARIANTS.md)). Vacuity is checked with covers for every check
  (each instruction class retires).
- Free (undriven) spec inputs are only for registers the instruction does
  not read.
- Exclusions (debug, dcache, mtvec/mepc CSR accesses; full list in §6.1) are
  explicit assumes, not silent cut points.
- Spec strengthening (Kudu clearing more tags than Sail, e.g. load filter)
  is documented per case. With revocation off the tag comparison is exact
  (review 1 gap 4).
- Bus outputs (review 1 gap 7, check/checks.sv):
  - untagged capability stores write the spec's 64 bits (Mem_CapStoreBits);
  - capability stores enable all bytes (Mem_CapStoreBe);
  - data_amo_flag_o matches the access kind (Mem_AmoFlag; was Out_NoAmoFlag
    before A was in scope);
  - an ungranted request is held unchanged (Bus_InstrReqHold,
    Bus_DataReqHold);
  - cheri_fatal_err_o is checked against the spec's mtcc_unrecoverable
    (Out_FatalErr0/1, Cov_FatalErr): when the spec takes a fetch exception
    with an unusable MTCC, Kudu enters the trap and raises the flag. Kudu
    also flags other traps with a bad MTCC (it is informational), and the
    addr <= top < addr + 2 corner is waived (Kudu checks addr <= top only);
  - not checked: the revocation-map (tsmap) port, which needs a revocation
    model.
- Instruction bits: Sail decodes Kudu's issued bits, so they must be tied to
  memory separately. Fetch_Iss0/1 (check/fetch.sv) prove that they are the
  bus data at the PC, assuming memory is constant while it is fetched
  ([METHOD.md](METHOD.md) §2). Before 2026-11-25 this link was missing.
- Arithmetic lemmas (Env_DivLemma, Env_MulLemma) assume only identities
  proven outside the harness ([METHOD.md](METHOD.md) §3).
  - The RTL halves of both are proven formally; Sail's divide half is by
    inspection.
  - Their base case is BMC-checked from reset with the real RTL (no cut
    points), with covers showing that each lemma fires.

### 6.1 Limitations (what the proof does not establish)

The stage 1-3 results are theorems about kudu_top under the assumptions
below. A bug that can only show outside them is not covered.

- Mutation batch 3: k001 and k013 were dormant for exactly this reason.
- Batch 4: k002, k008 and k052 need a data-bus error and k051 a revocation
  ([METHOD.md](METHOD.md) §5, [RESULTS.md](RESULTS.md) §15).
- Each row names the assume or harness choice. [METHOD.md](METHOD.md) §1 and
  [VARIANTS.md](VARIANTS.md) give the justification; dated status detail is
  in [RESULTS.md](RESULTS.md).

Configuration and scope:

| Limitation | Assumption / where | Consequence | Status |
|---|---|---|---|
| CHERIoT mode only | Env_Pmode (top.sv) | default build fixes cheri_pmode_i = 1; CHERIoTEn = 0 (E2E_RV32) and pmode 0 (E2E_PMODE0) builds are verified separately against the plain RV32 spec (VARIANTS §7, §8); a run-time change of cheri_pmode_i is not verified | partly closed (RESULTS §7, §8, §10, §11, §13) |
| One configuration | KuduCfg1 with DCacheEn = 0, UseDWMult = 0 (top.sv) | KuduCfg1x, the dcache and the DesignWare multiplier are not verified end to end; KuduCfg2/KuduCfg3 in rows below | open; dcache verified separately (decision 2026-12-02, METHOD §1.7); its forwarding consumers and Env_* assumptions remain open (review 1 gap 5) |
| No debug | Env_NoDebugReq; Scope_NoBrkpt | debug mode, dret, dcsr/dpc, triggers not verified | by decision 2026-11-18 |
| CSR scope | Env_InsnScope (insn_in_scope) | mtvec/mepc accesses (a known Kudu/Sail divergence), mip, mstatush, counters (KUDU-019 sits here), trigger/debug/PMP CSRs, cpuctrl, and the unknown-CSR trap not verified; spec gets mcycle = 0, mcounteren = 0 | open |
| CSR permission check | Env_InsnScope; Inv_F_CsrErr (check/inv.sv f_csr_err) | for the excluded CSRs, not even the trap outcome (ASR fault, illegal, or retire) is compared with Sail, although it does not depend on counter values. Inv_F_CsrErr checks Kudu's CSR error against a copy of Kudu's own ASR allow-list, not Sail's ext_check_CSR, so it cannot find an allow-list error. cheriot-ibex #109 (an ASR bypass on counter CSRs, found by Aristotle against Sail ext_check_CSR) is of this kind; Kudu is not affected (KUDU-078 in sim/testplan/bug_logs_3.md), but neither fv2 nor the cheriot-ibex flow (dv/formal ex_is_checkable_csr) could have found it | open; to be improved: admit every Zicsr encoding to scope and compare at least the trap outcome and mcause with Sail, feeding the spec Kudu's counter values (or leaving the read data unchecked) for the counters |
| Wrong-path pruning | Env_InsnScope applies to every valid IR entry, including entries later flushed | wrong-path side effects of an out-of-scope CSR instruction not explored | open (review 2 gap 5) |
| No PC wrap | Env_NoPcWrap | an instruction ending at 2^32 not verified (the spec is undefined there) | spec limit |
| Self-modifying code | fetch.sv memory model (memory constant while fetched) | stores to code, FENCE.I and external code writes not verified | open |
| Lossy MEPCC read | Env_NoDivGRd0/1 (spec_instance.sv) | CSpecialRW reads of an MEPCC built from a malformed PCC not compared (Kudu divergence G, SPEC §4.13) | accepted divergence |
| Spec deviations | SPEC §4 | where the spec was changed to follow Kudu, Kudu is checked against the changed spec | documented per item |

Environment:

| Limitation | Assumption / where | Consequence | Status |
|---|---|---|---|
| Bus timing | Env_*GntReq/GntWithin/Rsp (top.sv), bounds E2E_*GNT_MAX/E2E_*RSP_MAX | each proof covers one fixed set of bounds (fetch grant 0-3, data 0-1 by default; response 1..*RSP_MAX cycles after the grant); stage 2 closed at RSP=1 and 2 and at DGNT_MAX=2; stage 3 only at the defaults; longer delays unexplored | partly closed (review 1 gap 2; VARIANTS §3, RESULTS §5) |
| No data-bus errors | Env_NoDataErr (default build) | load/store/AMO bus access faults not verified by stages 1-3 | E2E_DERR model (VARIANTS §5), bounded checking only |
| No instruction-bus errors | Env_NoInstrErr | fetch access faults not verified by the default build | removed by E2E_IERR (VARIANTS §4): stages 1-2 closed 2026-12-02, stage 3 2026-12-06 |
| Deterministic fetch errors | fch_e frozen per word (fetch.sv, E2E_IERR) | a transient error (fails once, then succeeds) not explored | open |
| Capability second-word bus error | Env_DerrCapRd/Wr (checks.sv, E2E_DERR) | a bus error the spec would attribute to the upper word of a CLC/CSC not explored (Kudu makes one 65-bit transaction) | by design |
| No revocation | Env_NoRevoke (default build) | the load filter / tsmap port and revocation tag clearing not verified by stages 1-3 | E2E_REVOKE model (VARIANTS §6), bounded checking only |
| One revoked granule | Env_RvkRigid (top.sv, E2E_REVOKE) | at most one heap granule revoked, fixed for the whole trace; revocation changing while code runs, several revoked granules and the other bits of a tsmap word not explored | open |
| Interrupt lines held | Env_IrqHeld | a line that drops before it is taken not explored; stage 3 liveness depends on it | open (review 1 gap 6) |
| mip from Kudu | abs.sv dut_mip | irq_*_i to mip wiring not checked | open (review 2 gap 7) |
| No memory model | Mem_Rdata*, Mem_ScFail (checks.sv) | load data free and tied to the spec's read; store-to-load data flow not checked end to end (sound only while there is no store forwarding and no dcache) | open (review 1 gap 5) |
| Well-formed capabilities in memory | Mem_RdataCapWF, Mem_RdataCapWFAny, Mem_SpecRdCapWF0/1 | Kudu and Sail behaviour on malformed tagged encodings not compared | justified, not proven by a memory invariant |
| Failing SC data | Atomics (METHOD §1.4) | write data and byte enables of a failing SC.W not checked | by design (memory drops it) |

Lemmas, proof method and builds:

| Limitation | Where | Consequence | Status |
|---|---|---|---|
| Divider datapath | Env_DivLemma | divider result assumed inside the e2e harness; covered by the divfv Jasper proof and z3 (RTL half) and by inspection (Sail half) | Sail half by inspection |
| Multiplier datapath | Env_MulLemma | the same, covered by LEC, mulpipe and mulnarrow | proven outside the harness |
| Formal-only RTL | +define+KUDU_FORMAL_RTL (regfile read mux) | the proven regfile read path is not the synthesised one (trivially equivalent) | SEC not run (review 1 gap 11) |
| Bound-2 induction | stage-2 L0 step: every property assumed with assume -from_assert -bound 2 | for properties with \|=>, $past or $stable (Bus_*ReqHold, Harness_PastValidSoon, some Inv_E_*), step soundness relies on the documented JasperGold semantics of -bound (no failure within the bound); not confirmed with a targeted mutant | open (review 2 gap 4) |
| Reset values | PC_Boot only; the first pre-state is copied from Kudu | Kudu's reset values of the root capabilities and CSRs not compared with Sail's | open (review 2 gap 2) |
| Shadow writes | cmt_chk excludes shadow entries | a trap-shadow register or CSR write caught only indirectly (later Reg_Cont) | open (review 2 gap 3) |
| DUT-sourced constants | misa, vendor/arch/impl IDs from Kudu / csr_pkg | not independently checked | open (review 1 gap 10) |
| Liveness bounds | stage 3 Live_* bounded-response form | proven bounds (up to 14900 cycles) are only upper bounds; 23 of the 31 Cov_Live_* covers not yet hit (default build, round c3; 25 with E2E_IERR); native s_eventually forms stay undetermined | open items in METHOD §6.7 |
| E2E_IERR | stage 3 | closed as for the default build; Live_R_IssTr and Live_R_TrsvSp rest on a 2-induction step plus a bounded base case (METHOD §6.6) | closed 2026-12-06 (RESULTS §4) |
| KuduCfg2 | E2E_CFG2 | own front-end invariants (VARIANTS §9); same residual limits as KuduCfg1: DERR/REVOKE bounded only, default bus timing for stage 3 | stages 1-3 closed 2026-12-08, default and E2E_IERR (RESULTS §9) |
| KuduCfg3 | E2E_CFG3 | reuses the KuduCfg1 model (VARIANTS §10) | stages 1-2 closed; stage 3 paused 2026-12-08 (RESULTS §12) |
| E2E_DERR, E2E_REVOKE | bounded only | from-reset BMC (about 10-13 cycles) plus deep hunts from covered prefixes (METHOD §5.1); the Inv_* invariants are not extended, so there is no induction (stage 2) or liveness (stage 3) proof under these models, and a bug deeper than the hunt is missed | open, deferred 2026-12-06; closing needs new invariants (VARIANTS §5.4, §6.4) |

## 7. Layout

| Path | Contents |
|---|---|
| fv2/README.md | this document |
| fv2/METHOD.md, fv2/SPEC.md, VARIANTS.md, RESULTS.md, RUNNING.md | see the document map (§1.3) |
| fv2/CEX_TRIAGE.md | every counterexample found and how it was resolved |
| fv2/fv_review_*.md | external reviews of the proof and their action items |
| fv2/check/ | harness: top wrapper, abstraction, follower, checks; inv.sv holds the stage-2 invariants; fetch.sv is the instruction-fetch consistency check (METHOD §2); live.sv the stage-3 liveness properties (only with +define+E2E_LIVE, METHOD §6) |
| fv2/spec/ | spec_api wrapper adapted from Ibex, native-function stubs, CHERI helpers |
| fv2/dcache/ | block-level dcache proofs (dcfv coherence, ls_pipeline equivalence and forwarding), see dcache/README.md |
| fv2/div/ | block-level divider proof (divfv.sv/.tcl, udiv_z3.py, mut/*.diff) |
| fv2/mult/ | multiplier lemma proofs (Conformal LEC + Jasper), run_mult.sh, spec_mul_check.sh |
| fv2/mut/ | mutation batches (METHOD §5): mut.diff + mut.tcl per mutant, tcl/ templates, run_mutant.sh |
| fv2/verify.tcl | interactive JasperGold set-up (analyze + elaborate only) |
| fv2/flow/ | batch run templates and scripts for stages 1, 2 and 3 ([RUNNING.md](RUNNING.md)) |
| fv2/spec_build/ | everything needed to rebuild the tools and the spec: setup_tools.sh, build_spec.sh, env.sh, versions.sh, toolchain/ (opam switch, Python requirements), Makefile, variant patches, spec_sha256.txt, fallback fork diffs ([SPEC.md](SPEC.md) §7) |
| $E2E_TOOLS/ | tools directory built by setup_tools.sh (opam, Sail, pyenv), not in the repo |
| $E2E_TOOLS/upstream_spec/ | spec fork clones and the generated spec (out/, out_ierr/, out_derr/, out_rv32/) |
| $E2E_TOOLS/kudu_e2e/ | JG run directories (scratch), STATE.md run log |

## 8. Running the flow (moved)

The old §8 of this README now lives in two files.

| Old section | New location |
|---|---|
| §8 intro (licences, memory) | [RUNNING.md](RUNNING.md) §1 |
| §8.1 Toolchain and spec | [SPEC.md](SPEC.md) §7 |
| §8.2 Run directories | [RUNNING.md](RUNNING.md) §2 |
| §8.3, §8.4, §8.5 Stages 1, 2, 3 | [RUNNING.md](RUNNING.md) §3, §4, §5 |
| §8.6 Keeping fv2/ in step | [RUNNING.md](RUNNING.md) §6 |

The detailed text of the method sections moved to [METHOD.md](METHOD.md);
the README keeps a short summary under each heading.

| Old section | New location |
|---|---|
| §4.4 Environment assumptions | [METHOD.md](METHOD.md) §1 |
| §4.5 Instruction fetch model | [METHOD.md](METHOD.md) §2 |
| §4.6 Arithmetic lemmas | [METHOD.md](METHOD.md) §3 |
| §5.1 Stage 2 method | [METHOD.md](METHOD.md) §4 |
| §5.2 Mutation testing method | [METHOD.md](METHOD.md) §5 |
| §5.3 Stage 3 method (liveness) | [METHOD.md](METHOD.md) §6 |
