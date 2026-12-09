# dcache proofs

The end-to-end harness (fv2/README.md) builds Kudu with DCacheEn = 0. These
block-level proofs cover rtl/dcache.sv separately, in two harnesses:

| Harness | DUT | What it proves |
|---|---|---|
| dcfv.sv / dcfv.tcl | dcache alone | the cache is coherent with memory and only forwards correct load data (§1) |
| lspfv.sv / lspfv.tcl / lspeq.tcl | two ls_pipeline copies, with and without the dcache | the dcache never suppresses or changes a memory access or any other ls_pipeline output (§2.1); forwarded data are never stale (§2.2); OBI request stability (§2.3) |

Every proof is unbounded: joint k-induction with k = 2, as in div/divfv.tcl.
The base is BMC from reset. The step starts from a free state with rst_ni
high, assumes every assertion for 2 cycles and checks each at cycle 3. A
step result of "undetermined 4" therefore means the step passed.

## 1. Standalone coherence (dcfv.sv)

### Memory model

One symbolic word address A (sym_a_i, rigid) with content mem_q. The
initial content is free. Loads never change memory. A store-type response
that may write A updates mem_q:

- good, aligned, non-capability, not SC: exact byte-lane merge of wdata;
- any other store (bus/CHERI error, SC, misaligned split, capability store):
  every word it may touch gets a free value (hv_i).

The bus returns mem_q for every good aligned non-capability load of A
(Env_LoadData). The reference functions (ref_lext, ref_merge, ref_mis,
ref_touch) are written independently of dcache.sv.

### Environment (Env_*)

LSU protocol: one response per accepted request, strictly after it, and a
new request is accepted only once the previous one has responded
(Env_RspOutst, Env_OneOutst). Request encodings are those produced by
ls_pipeline and cmplx_unit (Env_DtEnc, Env_CsrEnc, Env_AmoEnc). A misaligned
capability access always faults (Env_CapAlign).

### Checks

| Property | Meaning |
|---|---|
| Coh_Line[0..3] | a valid line tagged A holds mem_q |
| Fwd_Hit | a load of A that hits gets exactly what it would read from memory, including the effect of a store responding in the same cycle |
| Fwd_Out | the same at fwd_info_o |
| Fwd_OnlyLoad, Fwd_ValidRd, Fwd_NoP0 | forwarding comes only from a cacheable aligned integer load, to its rd, on port 1 only |
| Inv_* | induction helpers relating dcache state to the monitor |

The only excused case: a load hit in the same cycle as an error response
from a store to A. That store traps and the younger load is flushed.

### Results (run1)

- All assertions proven unbounded. The base is BMC clean (Fwd_Out to 31
  cycles, the rest proven outright) and every step passes.
- All 12 covers hit (2 to 8 cycles): line and bypass hits, byte and upper
  half hits, partial updates, fill of all 4 lines, replacement, capability
  invalidation, havoc of A, hit after a memory change.
- Mutants m01 to m12 (mut/mk.py): 11 of 12 caught in the base (cex 2 to 9
  cycles). Fwd_Hit and Fwd_Out catch all 11; Coh_Line also catches the
  update-side bugs. m03_rd_sc survives as an equivalent mutant: an SC
  pending to the same word sets byp_tag_match, so rd_data_good is unused,
  and an SC to another word does not touch A's line. The SC term in
  rd_data_good is redundant.

## 2. ls_pipeline level (lspfv.sv)

Two ls_pipeline copies with identical inputs: ua (DCacheEn = 1) and ub
(DCacheEn = 0), both with CHERIoTEn, LoadFiltEn, EarlyLoad and RV32A.

### Environment (Env_*)

- data_pmp_err_i is 0 (kudu_top ties it off).
- Flush only after a committed LS error (Env_FlushErr). The only flush
  source in the issuer is cmt_err: ALU and multiplier pipelines never report
  errors, and issuer-side exceptions go through WAIT_CMT0. cmt_err_q is set
  the cycle after an LS result with err commits, and CMT_FLUSH follows one
  cycle later at the earliest. While cmt_err_q is set nothing is committed or
  issued (Env_ErrNoPop, Env_ErrNoIss).
- No issue in the flush cycle or the cycle after it (Env_FlushIss,
  Env_FlushIss1).
- Complex (AMO) requests: issued only when nothing is in flight, no normal
  issue until the AMO commits, fixed request shape (Env_CmplxIdle,
  Env_IssNoCm, Env_CmplxNoC).
- Data bus: one rvalid per granted request, strictly after the grant
  (Env_Rvalid). Grant and response delays are otherwise free.

### 2.1 The dcache never suppresses or modifies a write (Eq_*)

Eq_Bus (data_req, we, be, is_cap, amo_flag, addr, wdata), Eq_Rdy, Eq_Out
(lspl_valid and the whole lspl_output), Eq_Trvk and Eq_Csr: every output of
ua other than the forwarding ports equals ub's in every cycle. So with the
cache enabled the bus sees exactly the same requests, in the same cycles,
as with it disabled, and the commit stage sees the same results.

Proven unbounded by lspeq.tcl (run eq1): 142 A/B flop-equality helpers H_*,
none of which failed in the base. Every Eq_* and every helper passes the
step. The Eq_* base is BMC clean to at least 11 cycles (lsp3).

### 2.2 Forwarding is never stale (Waw_*)

An oracle input (pick_i) picks any issued LS instruction w and the harness
tracks whether a younger writer of w's rd has issued (waw_act_i) or a flush
has happened.

| Property | Meaning |
|---|---|
| Waw_NoStale | data forwarded from w is never visible once a younger writer of rd has issued, or after a flush |
| Waw_Rd | it is forwarded to w's rd |
| Waw_FromLs | forwarding only comes from an issued LS instruction, never from a complex request |
| Waw_Act | fwd_act_o (the issuer's RAW bypass) is exactly the forwarded register |

WAW mutants w01 to w09 (wmut/mk.py): 8 of 9 caught. w09_rd_noreq is an
equivalent mutant: addr1 only changes while valid[1] is being cleared in
that cycle, and fwd_act is gated by valid.

### 2.3 OBI request stability (Obi_*)

Obi_ReqHold: data_req stays high until granted. Obi_ReqStable: while it
waits for grant, we, be, is_cap, amo_flag, addr and wdata do not change.

### 2.4 Induction helpers (lspfv.sv section 4)

Waw_FromLs and Obi_ReqStable are not inductive on their own. The Gh_*
helpers relate the ghost counters (q_n, cq_n, ls_n, cm_n, a_n, bus_out) to
lsu_if, load_store_unit, the write-back FIFO, the dcache WAW FIFO and the
error latch. Gh_WbMax4 records that the write-back FIFO does reach 4
entries: a new request starts in the cycle the previous response is
written, so wr_rdy2 (depth <= 2) is not a bound of 3.

lspfv.tcl runs the base on all properties and then the step. Two
environment variables restrict the step:

- STEP_PROVEN: properties already proven unbounded in the base, assumed at
  every step cycle (sound).
- STEP_ONLY: the step targets; a step cex is saved to step_PROP.vcd.

### Results

Final run lsp12 (2026-12-01; base 40 min, step 15 min): every assertion
in lspfv.sv is proven unbounded.

- Base proven outright: Eq_Bus, Eq_Rdy, Eq_Trvk, Eq_Csr, all Waw_*,
  Obi_ReqHold and 21 helpers. Eq_Out is BMC clean to 14 cycles (its step is
  lspeq.tcl, §2.1). Obi_ReqStable, Gh_LsuInfo and Gh_Split are BMC clean to
  26 cycles.
- Step: STEP_PROVEN = the 21 base-proven properties; STEP_ONLY =
  Obi_ReqStable and 17 helpers (Gh_Acct, Gh_ANwb, Gh_CqCm, Gh_CmLs,
  Gh_CqAn, Gh_CqNoC, Gh_WbMax4, Gh_WbOut, Gh_ErrOut, Gh_ErrBus, Gh_BusOut,
  Gh_BusKind, Gh_LsuInfo, Gh_LsuOut, Gh_Split, Gh_MisRv, Gh_MisGnt). All 18
  pass.
- Covers hit: C_WawFwd (2), C_WawFwd2 (5), C_WawCancel (5), C_EarlyAcc (1),
  C_GntWait (2). C_LsuMidFlush (flush while the LSU FSM is busy) is proven
  unreachable, and C_FlushFwd is not hit in 26 cycles; see the finding
  below.

### Finding: the design relies on flush happening only after an LS error

The issuer's CMT_FLUSH does not wait for the LSU. lsu_if resets on flush,
but the LSU FSM and outstanding_resp_q do not. Run ff1 (LSPDEFS =
+define+LSP_FREE_FLUSH, which drops Env_FlushErr) gives an Obi_ReqStable
cex in 2 cycles: a flush while the second half of a misaligned access waits
for grant. lsu_if returns to IDLE and switches lsu_req_info_o to the next
decoded request, while the LSU keeps data_req high with new be, is_cap and
wdata.

It cannot happen in Kudu as built, because every flush follows a committed
LS error:

- an error response sets resp_err_latched, so wb_rdy = 0 and no new ls_go
  or csr_go starts until the flush;
- the LSU is therefore idle by the time of the flush.

Two consequences:

- Any new flush source (an ALU or multiplier exception, an interrupt or
  debug entry taken through CMT_FLUSH) would break OBI stability.
- With the free flush, C_FlushFwd (flush while forwarding) is covered in
  4 cycles, but under Env_FlushErr it is unreachable. That is a consequence
  of the same reliance, not an over-constraint.

## 3. Limitations

Decision (2026-12-02): the dcache stays outside the end-to-end proof; these
block-level proofs are its verification (fv2/METHOD.md §1.7). The e2e
harness keeps DCacheEn = 0, so the gaps below are not closed by e2e either.

- The consumers of forwarded data are not verified anywhere: the issuer's
  RAW bypass from fwd_act_o/fwd_info_o and the operand selection in
  alu_pipeline and mult_pipeline. These proofs stop at the ls_pipeline
  outputs.
- The Env_* assumptions are not yet discharged against the rest of the
  core. In particular, nothing proves at core level that flush only follows
  an LS error (Env_FlushErr); a candidate is an e2e property "flush implies
  LSU idle".
- Only the configuration listed above is covered (CHERIoTEn, LoadFiltEn,
  EarlyLoad, RV32A on).
- dcfv tracks one word: lines with other tags are covered by the symmetry
  of the free A, not separately.

## 4. Running

From fv2/, with an output directory on scratch:

```
DCOUT=<dir> submit -i -q interactive jg -batch -fpv dcache/dcfv.tcl  -proj <dir>/jg
DCOUT=<dir> submit -i -q interactive jg -batch -fpv dcache/lspeq.tcl -proj <dir>/jg
DCOUT=<dir> STEP_PROVEN="<props>" STEP_ONLY="<props>" \
  submit -i -q interactive jg -batch -fpv dcache/lspfv.tcl -proj <dir>/jg
```

DCFILE=<file> replaces rtl/dcache.sv (mutation runs). LSPDEFS passes extra
defines to lspfv.sv, e.g. +define+LSP_FREE_FLUSH. Results are in
<dir>/res.txt.
