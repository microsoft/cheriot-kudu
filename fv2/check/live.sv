// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Stage 3: liveness (METHOD.md §6). Included by top.sv after the stage-1/2
// harness, only with +define+E2E_LIVE, so stages 1 and 2 are unaffected.
//
// Stage 2 proves that every step Kudu makes is a spec step; a core that
// stops stepping passes it vacuously. Stage 3 shows that Kudu keeps
// stepping. The environment is already fair (top.sv: fetch granted within 4
// cycles, data within 2, one response the next cycle; interrupt lines held
// until taken; no debug, no bus errors), so liveness is stated as bounded
// response ("within B cycles"), i.e. as safety properties over saturating
// harness counters that the stage-2 machinery (BMC, k-induction with the
// proven invariants assumed) can prove:
//
//   Live_Progress   the core makes a non-shadow spec step within LV_B_PROG
//                   cycles unless it sleeps (WFI) with no interrupt pending
//   Live_Irq        a pending enabled interrupt is taken within LV_B_IRQ
//   Live_Wake       SLEEP with an interrupt pending exits in one cycle
//   Live_D_*        per-unit / per-state dwell lemmas (each wait resolves
//                   within a small bound): the decomposition the global
//                   properties are proven from (METHOD.md §6)
//
// With +define+E2E_LIVE_NATIVE the unbounded forms (s_eventually) are added
// as well, for Jasper's liveness engines and for the deadlock mutants
// (flow/stage3_live_mut.tcl), whose lasso counterexamples need no bound.
//
// Bounds are first estimates (METHOD.md §6.3 table); refine them from the
// Cov_Live_* witnesses and the BMC runs, never by weakening the waits.

// Global bounds follow from the ranking lemmas (R_StepRk etc. below):
// StepK < 800 + 801 * 16, Irq <= StepK + 2, Progress <= StepK + 802. The
// stage-3a BMC used 160 for all three (+define+LV_B_*=160).
`ifndef LV_B_STEP
`define LV_B_STEP 14000
`endif
`ifndef LV_B_PROG
`define LV_B_PROG 14900
`endif
`ifndef LV_B_IRQ
`define LV_B_IRQ 14100
`endif

`define LV_MD  `KDUT.mult_pipeline_i.genblk3.multdiv32_i
`define LV_LSU `KDUT.ls_pipeline_i.load_store_unit_i
`define LV_CPX `KDUT.comlx_unit_i
`define LV_HD  `KDUT.committer_i
`define LV_MP  `KDUT.mult_pipeline_i

////////////////////// Conditions //////////////////////

logic lv_sleep, lv_irq_pend, lv_idle, lv_progress;

assign lv_sleep    = `KISS.ctrl_fsm_cs[super_pkg::CSM_SLEEP];
// read at the source (cs_registers mip & mie), not the irq_pending net, so
// that the NoWake mutant (stage3_live_mut.tcl) cannot hide behind lv_idle
assign lv_irq_pend = |(`KDUT.cs_registers_i.mip & `KDUT.cs_registers_i.mie_q);
// The only legitimate stop: WFI asleep with nothing to wake it.
assign lv_idle     = lv_sleep && !lv_irq_pend;
// Architectural progress: a non-shadow spec step (a trap entry is a step,
// s0_irq / s0_exec; shadow instructions are squashed, so they do not count).
assign lv_progress = s0_upd || s1_upd;

////////////////////// Dwell counters //////////////////////

// LV_DWELL(NAME, WAIT, DONE, B): count consecutive cycles in which WAIT holds
// and DONE has not happened (saturating at 255); assert the count stays
// below B, and cover a wait of half the bound (a reachability witness for
// choosing B). DONE resets the count while WAIT still holds, so a
// condition that is legitimately continuous across several items (e.g. the
// LSU busy with back-to-back requests) is measured per item.
`define LV_DWELL(NAME, WAIT, DONE, B) \
  logic [7:0] lv_cnt_``NAME; \
  always_ff @(posedge clk_i or negedge rst_ni) begin \
    if (!rst_ni)                     lv_cnt_``NAME <= 8'd0; \
    else if (!(WAIT) || (DONE))      lv_cnt_``NAME <= 8'd0; \
    else if (lv_cnt_``NAME != 8'hff) lv_cnt_``NAME <= lv_cnt_``NAME + 8'd1; \
  end \
  Live_``NAME: assert property (lv_cnt_``NAME < 8'(B)); \
  Cov_Live_``NAME: cover property (lv_cnt_``NAME == 8'((B) / 2));

// LV_DWELLW: LV_DWELL with a W-bit counter, for bounds above 255 (the
// multi-item waits ranked by the R_*Rk lemmas).
`define LV_DWELLW(NAME, WAIT, DONE, B, W) \
  logic [W-1:0] lv_cnt_``NAME; \
  always_ff @(posedge clk_i or negedge rst_ni) begin \
    if (!rst_ni)                     lv_cnt_``NAME <= '0; \
    else if (!(WAIT) || (DONE))      lv_cnt_``NAME <= '0; \
    else if (!(&lv_cnt_``NAME))      lv_cnt_``NAME <= lv_cnt_``NAME + 1'b1; \
  end \
  Live_``NAME: assert property (lv_cnt_``NAME < W'(B)); \
  Cov_Live_``NAME: cover property (lv_cnt_``NAME == W'((B) / 2));

// Global properties.
`LV_DWELLW(Progress, !lv_idle, lv_progress, `LV_B_PROG, 16)
`LV_DWELLW(Irq, `KISS.handle_irq, s0_irq, `LV_B_IRQ, 16)
Live_Wake: assert property (lv_sleep && lv_irq_pend |=> !lv_sleep);
// Split of Live_Progress: Kudu issues something within the bound (StepK,
// DUT-only cone, so it can be proven from reset with the unbounded
// engines), and a trap's shadow (issued but squashed instructions) ends with
// the flush within its bound (D_Shadow; shadow_q is set from the spec trap);
// after the flush every step is non-shadow.
`LV_DWELLW(StepK, !lv_idle, s0_step || s1_step, `LV_B_STEP, 16)
`LV_DWELLW(D_Shadow, shadow_q, `KDUT.cmt_flush, 800, 10)

// Dwell lemmas: issuer states. RESET/BOOT_SET, CMT_FLUSH and ISSUE_SPECIAL
// last one cycle; WAIT_TRVK waits for the revocation stage; WAIT_CMT0 /
// WAIT_FINAL drain the scoreboard (a division is the longest entry);
// WAIT_CMPLX is an AMO read and write. DECODE is split into fetch (no ir0)
// and issue (ir0 waiting on a hazard or a full scoreboard).
`LV_DWELL(D_Boot,    `KISS.ctrl_fsm_cs[super_pkg::CSM_RESET] ||
                     `KISS.ctrl_fsm_cs[super_pkg::CSM_BOOT_SET],         1'b0, 3)
`LV_DWELL(D_Flush,   `KISS.ctrl_fsm_cs[super_pkg::CSM_CMT_FLUSH],        1'b0, 2)
`LV_DWELL(D_Special, `KISS.ctrl_fsm_cs[super_pkg::CSM_ISSUE_SPECIAL],    1'b0, 2)
`LV_DWELL(D_Trvk,    `KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_TRVK],        1'b0, 8)
`LV_DWELLW(D_Cmt0,   `KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_CMT0],       1'b0, 800, 10)
`LV_DWELLW(D_Final,   `KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_FINAL],       1'b0, 800, 10)
`LV_DWELL(D_WCmplx,  `KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_CMPLX],       1'b0, 32)
`LV_DWELL(D_Fetch,   `KISS.ctrl_fsm_cs[super_pkg::CSM_DECODE] && !`KDUT.ir_valid[0], 1'b0, 16)
`LV_DWELLW(D_Issue,   `KISS.ctrl_fsm_cs[super_pkg::CSM_DECODE] && `KDUT.ir_valid[0],
                     s0_step || s1_step || `KISS.handle_special || `KDUT.cmt_err, 800, 10)

// Dwell lemmas: units. The scoreboard head commits (or a flush clears it);
// the LSQ head reaches the LSU; the LSU gets its response (a split access
// is two bus transactions); the divider finishes (ABS_A, ABS_B, 32 COMP
// cycles, LAST, CHANGE_SIGN, FINISH); revocation lookups and cmplx_unit
// finish.
`LV_DWELL(D_SbdHd, `KDUT.committer_i.sbdfifo_rd_valid_i[0],
                   `KDUT.committer_i.sbd_deq[0] || `KDUT.cmt_flush, 96)
// Split of D_SbdHd by the head's pipeline (pl = {mult, ls, alu1, alu0, -};
// an AMO's entries are LS), for induction: the head is the oldest
// instruction, so its pipeline's oldest result is its own. A latched commit
// error holds the head until the flush (D_CmtErr).
`LV_DWELL(D_CmtErr, `LV_HD.cmt_err_q, `KDUT.cmt_flush, 16)
`LV_DWELL(D_HdA0,  `LV_HD.sbdfifo_rd_valid_i[0] && `LV_HD.sbdfifo_rdata0_i.pl[1] && !`LV_HD.cmt_err_q,
                   `LV_HD.sbd_deq[0] || `KDUT.cmt_flush, 16)
`LV_DWELL(D_HdA1,  `LV_HD.sbdfifo_rd_valid_i[0] && `LV_HD.sbdfifo_rdata0_i.pl[2] && !`LV_HD.cmt_err_q,
                   `LV_HD.sbd_deq[0] || `KDUT.cmt_flush, 16)
`LV_DWELL(D_HdLs,  `LV_HD.sbdfifo_rd_valid_i[0] && `LV_HD.sbdfifo_rdata0_i.pl[3] && !`LV_HD.cmt_err_q,
                   `LV_HD.sbd_deq[0] || `KDUT.cmt_flush, 48)
`LV_DWELL(D_HdMul, `LV_HD.sbdfifo_rd_valid_i[0] && `LV_HD.sbdfifo_rdata0_i.pl[4] && !`LV_HD.cmt_err_q,
                   `LV_HD.sbd_deq[0] || `KDUT.cmt_flush, 48)
// The LSQ head also waits while the previous access's result sits in the LS
// pipeline until it commits (ds_rdy low), e.g. behind a divide at the
// scoreboard head (about 37 cycles with data-independent timing); a commit
// is progress too.
`LV_DWELL(D_Lsq,   lsq_cnt_q != 3'd0,
                   lsq_go || `KDUT.committer_i.sbd_deq[0] || `KDUT.cmt_flush, 100)
`LV_DWELL(D_Lsu,   `LV_LSU.outstanding_resp_q, `LV_LSU.lsu_resp_valid, 12)
`LV_DWELL(D_Div,   `LV_MD.md_state_q != 3'd0, `LV_MD.md_state_q == 3'd6, 40)
// trvk_outstanding is |clc_valid_q of a 3-stage shift register, so it stays
// high through back-to-back CLCs; measure per lookup (one leaves stage 2).
`ifdef E2E_RV32
`LV_DWELL(D_TrvkO, `KDUT.trvk_outstanding, 1'b1, 4)
`else
`LV_DWELL(D_TrvkO, `KDUT.trvk_outstanding,
                   `KDUT.ls_pipeline_i.gen_trvk.cheri_trvk_stage_i.clc_valid_q[2], 4)
`endif
`LV_DWELL(D_Cpx,   `LV_CPX.cmplx_fsm_cs != 2'h0, `KDUT.cmplx_instr_done, 32)

// Relational lemmas (R_*): the engines did not find these links between
// counters, so D_SbdHd stayed undetermined with all D_Hd* assumed and
// D_HdMul with D_Div assumed. While the head waits on pipeline k without a
// commit error, its D_SbdHd and D_Hd<k> counts are equal (same WAIT start,
// same DONE); a commit error stops D_Hd<k> (< 48) and starts D_CmtErr. A
// divide at the head sits in mult ex2 with the divider busy since before it
// became the head (it starts on entering ex2; wb empty, so the head is the
// divide itself, not an older mult waiting in wb). pl[0] (branch unit) may
// accompany an ex pipe for jumps (5'h3, 5'h5, 5'h11), so only pl[4:1] is
// one-hot.
logic       lv_hd_v, lv_hd_err;
logic [4:0] lv_hd_pl;
logic       lv_mul_div_wait;
assign lv_hd_v   = `LV_HD.sbdfifo_rd_valid_i[0];
assign lv_hd_pl  = `LV_HD.sbdfifo_rdata0_i.pl;
assign lv_hd_err = `LV_HD.cmt_err_q;
assign lv_mul_div_wait = `LV_MP.ex2_valid && `LV_MP.ex2_reg.flags.is_div && !`LV_MP.div_done_q &&
                         !`LV_MP.wb_valid;
Live_R_HdPl:     assert property (lv_hd_v |-> $onehot(lv_hd_pl[4:1]));
Live_R_HdMulDiv: assert property (lv_hd_v && lv_hd_pl[4] && !lv_hd_err && lv_mul_div_wait |->
                                  (9'(lv_cnt_D_HdMul) <= 9'(lv_cnt_D_Div) + 9'd2));
Live_R_HdA0:     assert property (lv_hd_v && lv_hd_pl[1] && !lv_hd_err |-> (lv_cnt_D_SbdHd == lv_cnt_D_HdA0));
Live_R_HdA1:     assert property (lv_hd_v && lv_hd_pl[2] && !lv_hd_err |-> (lv_cnt_D_SbdHd == lv_cnt_D_HdA1));
Live_R_HdLs:     assert property (lv_hd_v && lv_hd_pl[3] && !lv_hd_err |-> (lv_cnt_D_SbdHd == lv_cnt_D_HdLs));
Live_R_HdMul:    assert property (lv_hd_v && lv_hd_pl[4] && !lv_hd_err |-> (lv_cnt_D_SbdHd == lv_cnt_D_HdMul));
Live_R_HdErr:    assert property (lv_hd_v && lv_hd_err |->
                                  (9'(lv_cnt_D_SbdHd) <= 9'(lv_cnt_D_CmtErr) + 9'd48));
// Every LSQ entry has a scoreboard entry written in the same cycle (issue
// or cmplx_sbd_wr), and both counters reset on a commit or a flush, so the
// LSQ wait never starts before the scoreboard-head wait (up to the fifo's
// read latency). D_Lsq's bound is therefore D_SbdHd's plus that margin.
Live_R_LsqHd:    assert property ((lsq_cnt_q != 3'd0) |->
                                  (9'(lv_cnt_D_Lsq) <= 9'(lv_cnt_D_SbdHd) + 9'd2));

// Ranking of the scoreboard drain (WAIT_CMT0, WAIT_FINAL): nothing is
// issued in these states, so the entry count n only falls, and each commit
// ends a head wait (< 96, D_SbdHd). Hence the wait so far is at most the
// current head wait plus 96 per entry already gone (8 - n over-counts it).
// Once the scoreboard is empty only revocation lookups remain (the 3-stage
// trvk pipe, D_<st>E). Bound: 96 * 8 + 1 + D_<st>E < 800.
logic [3:0] lv_sbd_n;
logic       lv_w_cmt0, lv_w_final;
assign lv_sbd_n   = 4'(`KDUT.sbd_fifo_i.wr_ptr_q - `KDUT.sbd_fifo_i.rd_ptr_q);
assign lv_w_cmt0  = `KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_CMT0];
assign lv_w_final = `KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_FINAL];
Live_R_SbdN:     assert property ((lv_sbd_n <= 4'd8) && (lv_hd_v == (lv_sbd_n != 4'd0)));
`LV_DWELL(D_Cmt0E,  lv_w_cmt0  && (lv_sbd_n == 4'd0), 1'b0, 8)
`LV_DWELL(D_FinalE, lv_w_final && (lv_sbd_n == 4'd0), 1'b0, 8)
Live_R_Cmt0Rk:   assert property (lv_w_cmt0 && (lv_sbd_n != 4'd0) |->
                                  (11'(lv_cnt_D_Cmt0) <= 11'(lv_cnt_D_SbdHd) + 11'd96 * 11'(4'd8 - lv_sbd_n)));
Live_R_Cmt0Tl:   assert property (lv_w_cmt0 && (lv_sbd_n == 4'd0) |->
                                  (11'(lv_cnt_D_Cmt0) <= 11'd769 + 11'(lv_cnt_D_Cmt0E)));
Live_R_FinalRk:  assert property (lv_w_final && (lv_sbd_n != 4'd0) |->
                                  (11'(lv_cnt_D_Final) <= 11'(lv_cnt_D_SbdHd) + 11'd96 * 11'(4'd8 - lv_sbd_n)));
Live_R_FinalTl:  assert property (lv_w_final && (lv_sbd_n == 4'd0) |->
                                  (11'(lv_cnt_D_Final) <= 11'd769 + 11'(lv_cnt_D_FinalE)));
// DECODE with ir0 waiting: ir1 never issues without ir0, so the same
// ranking holds until ir0 issues (or a special case / commit error).
logic lv_w_iss, lv_iss_done;
assign lv_w_iss    = `KISS.ctrl_fsm_cs[super_pkg::CSM_DECODE] && `KDUT.ir_valid[0];
assign lv_iss_done = s0_step || s1_step || `KISS.handle_special || `KDUT.cmt_err;
// With an empty scoreboard nothing can block ir0 for long: no GPR write
// reservation survives its writer (R_IssWr; trap-shadow / error entries end
// in cmt_flush, which clears them), a load-filter reservation lives only
// until its CLC's revocation check (R_IssTr, D_TrvkO), and every EX pipeline
// and the scoreboard accept (R_IssRdy).
`define LV_TRVK `KDUT.ls_pipeline_i.gen_trvk.cheri_trvk_stage_i
logic [SbdDepth-1:0] lv_sherr;
logic [31:1]         lv_wrsv_ok;
logic [15:1]         lv_trsv_ok;
logic                lv_flushing;
// A trapping entry leaves the scoreboard with cmt_err; the reservations are
// cleared only by the following cmt_flush (CMT_FLUSH state).
assign lv_flushing = `KDUT.cmt_err || `LV_HD.cmt_err_q || `KISS.ctrl_fsm_cs[super_pkg::CSM_CMT_FLUSH];
for (genvar e = 0; e < SbdDepth; e++) begin : g_lv_sherr
  assign lv_sherr[e] = inv_occ[e] && (fol_shadow[e] || fol_err[e]);
end
// A load-filter reservation of x_i is held by a capability load writing x_i
// (CLC, is_cap && rf_we) somewhere on the LS path: in the follower LSQ (which
// covers lsu_if), in the LSU, or in a live wb_fifo slot. Its commit starts the
// revocation lookup (clc_valid), which clears the reservation from stage 2.
// Plain loads to x_i may issue meanwhile (only rs_cheri instructions check
// the reservation), so an LS writer alone is not enough.
logic [15:1] lv_clcw;
for (genvar i = 1; i < 16; i++) begin : g_lv_clcw
  logic [3:0] q, w;
  for (genvar j = 0; j < 4; j++) begin : g_j
    super_pkg::pl_out_t ent;
    assign ent  = super_pkg::pl_out_t'(`KDUT.ls_pipeline_i.wb_fifo_i.fifo_mem[j]);
    assign w[j] = (3'(2'(2'(j) - `KDUT.ls_pipeline_i.wb_fifo_i.rd_ptr_q[1:0])) < inv_wb_cnt) &&
                  ent.is_cap && ent.we && (ent.waddr == 5'(i));
    assign q[j] = (3'(2'(2'(j) - lsq_rp_q)) < lsq_cnt_q) && lsq_mem[j].kreq.is_cap &&
                  lsq_mem[j].kreq.rf_we && (lsq_mem[j].kreq.rd == 5'(i));
  end
  assign lv_clcw[i] = (|q) || (|w) ||
    (`LV_LSU.outstanding_resp_q && `LV_LSU.lsu_req_info_q.is_cap &&
     `LV_LSU.lsu_req_info_q.rf_we && (`LV_LSU.lsu_req_info_q.rd == 5'(i)));
end
// The reservation is cleared by the commit of a writer whose pipeline still
// holds its WAW token (cmt_regwr needs output.wrsv): ALU and mult WB
// wb_fwd_valid_q, mult EX2 ex2_fwd_ok, LS waw_fifo bit 5. So a reserved
// register needs a youngest pending writer that holds it.
logic [SbdDepth-1:0] lv_tok;
for (genvar e = 0; e < SbdDepth; e++) begin : g_lv_tok
  logic [2:0] ws;
  assign ws = 3'(`KDUT.ls_pipeline_i.waw_fifo_i.rd_ptr_q[2:0] + inv_ls_rank[e]);
  assign lv_tok[e] =
    (fol_pl[e][1] && `KDUT.alu_pipeline0_i.wb_fwd_valid_q) ||
    (fol_pl[e][2] && `KDUT.alu_pipeline1_i.wb_fwd_valid_q) ||
    (fol_pl[e][3] && (4'(inv_ls_rank[e]) < inv_waw_cnt) &&
     `KDUT.ls_pipeline_i.waw_fifo_i.fifo_mem[ws][5]) ||
    (fol_pl[e][4] && ((inv_mul_old[e] && `LV_MP.wb_valid) ? `LV_MP.wb_fwd_valid_q
                                                           : `LV_MP.ex2_fwd_ok));
end
for (genvar i = 1; i < 32; i++) begin : g_lv_wrsv
  assign lv_wrsv_ok[i] = !`KISS.reg_wrsv_q[i] || (|(inv_yw[i] & lv_tok)) || (|lv_sherr) || lv_flushing;
end
for (genvar i = 1; i < 16; i++) begin : g_lv_trsv
`ifdef E2E_RV32
  assign lv_trsv_ok[i] = !`KISS.reg_cheri_trsv_q[i];
`else
  assign lv_trsv_ok[i] = !`KISS.reg_cheri_trsv_q[i] || (|lv_sherr) || lv_clcw[i] || lv_flushing ||
                         (|({`LV_TRVK.clc_valid_q[2] && (`LV_TRVK.trsv_addr_q[2] == 5'(i)),
                             `LV_TRVK.clc_valid_q[1] && (`LV_TRVK.trsv_addr_q[1] == 5'(i)),
                             `LV_TRVK.clc_valid_q[0] && (`LV_TRVK.trsv_addr_q[0] == 5'(i))}));
`endif
end
// R_IssTr is not inductive on its own: a free state with cheri_tsafe_en = 0
// and a reservation held never runs the revocation lookup that clears it.
// A reservation is set only with tsafe_en = 1, and tsafe_en changes only by
// a CSR write in the special path, entered from WAIT_CMT0 after the
// scoreboard and the trvk pipeline drained. R_TrsvTs, R_TrsvSp and R_IssTr
// close together by 2-induction (flow/stage3_live_step.tcl, METHOD.md §6.6).
Live_R_TrsvTs:   assert property ((|`KISS.reg_cheri_trsv_q) |-> `KDUT.cheri_tsafe_en);
Live_R_TrsvSp:   assert property ((`KISS.ctrl_fsm_cs[super_pkg::CSM_ISSUE_SPECIAL] ||
                                   `KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_FINAL] ||
                                   `KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_CMPLX] ||
                                   `KISS.ctrl_fsm_cs[super_pkg::CSM_SLEEP]) |->
                                  (`KISS.reg_cheri_trsv_q == 15'h0));
Live_R_IssWr:    assert property (&lv_wrsv_ok);
Live_R_IssTr:    assert property (&lv_trsv_ok);
Live_R_IssRdy:   assert property ((lv_sbd_n == 4'd0) |-> `KDUT.alupl0_rdy && `KDUT.alupl1_rdy &&
                                  `KDUT.lspl_rdy && `KDUT.multpl_rdy && `KDUT.sbdfifo_wr_rdy[0]);
`LV_DWELL(D_IssueE, lv_w_iss && (lv_sbd_n == 4'd0), lv_iss_done, 16)
Live_R_IssRk:    assert property (lv_w_iss && (lv_sbd_n != 4'd0) |->
                                  (11'(lv_cnt_D_Issue) <= 11'(lv_cnt_D_SbdHd) + 11'd96 * 11'(4'd8 - lv_sbd_n)));
Live_R_IssTl:    assert property (lv_w_iss && (lv_sbd_n == 4'd0) |->
                                  (11'(lv_cnt_D_Issue) <= 11'd769 + 11'(lv_cnt_D_IssueE)));
// Trap shadow: everything issued after the trap is shadow (fol_shadow), so
// the non-shadow entries (m: the trap source and older, at the head) only
// fall; once m = 0 the source has committed (cmt_err_q, Inv_C_ShSrc) and the
// flush follows within D_CmtErr.
logic [3:0] lv_ns_n;
logic [SbdDepth-1:0] lv_ns_v;
for (genvar e = 0; e < SbdDepth; e++) begin : g_lv_ns
  assign lv_ns_v[e] = inv_occ[e] && !fol_shadow[e];
end
assign lv_ns_n = 4'($countones(lv_ns_v));
Live_R_ShRk:     assert property (shadow_q && (lv_ns_n != 4'd0) |->
                                  (11'(lv_cnt_D_Shadow) <= 11'(lv_cnt_D_SbdHd) + 11'd96 * 11'(4'd8 - lv_ns_n)));
Live_R_ShTl:     assert property (shadow_q && (lv_ns_n == 4'd0) |-> `LV_HD.cmt_err_q &&
                                  (11'(lv_cnt_D_Shadow) <= 11'd769 + 11'(lv_cnt_D_CmtErr)));

// Ranking of StepK: between two steps the issuer passes through phases
// (FSM state, DECODE split into fetch / issue), each bounded by its dwell
// lemma (< 800). P counts the phase changes since the last step (or idle),
// so StepK <= the current phase's count + 801 * P; R_StepP bounds P (a
// flush or a NULL special case cannot repeat without an issue, i.e. a
// step).
logic [16:0] lv_ph, lv_ph_q;
logic        lv_ph_chg;
logic [4:0]  lv_sk_p;
logic [5:0]  lv_sk_pe;
logic [9:0]  lv_sk_cur;
// Since the last step: a commit flush (fl) / a step-less ISSUE_SPECIAL,
// i.e. a NULL special case (nl), has happened. Each happens at most once
// (R_StepFl / R_StepNl), which makes the phase walk acyclic.
logic        lv_sk_fl, lv_sk_nl, lv_sk_fl_e, lv_sk_nl_e;
logic [4:0]  lv_sk_t;
assign lv_sk_fl_e = lv_sk_fl || `KISS.ctrl_fsm_cs[super_pkg::CSM_CMT_FLUSH];
assign lv_sk_nl_e = lv_sk_nl || (`KISS.ctrl_fsm_cs[super_pkg::CSM_ISSUE_SPECIAL] && !s0_step);
assign lv_ph     = {`KISS.ctrl_fsm_cs, `KISS.ctrl_fsm_cs[super_pkg::CSM_DECODE] && `KDUT.ir_valid[0]};
assign lv_ph_chg = (lv_ph != lv_ph_q);
assign lv_sk_pe  = 6'(lv_sk_p) + 6'(lv_ph_chg);
always_ff @(posedge clk_i or negedge rst_ni) begin
  if (!rst_ni) begin
    lv_ph_q  <= '0;
    lv_sk_p  <= '0;
    lv_sk_fl <= 1'b0;
    lv_sk_nl <= 1'b0;
  end else begin
    lv_ph_q <= lv_ph;
    if (s0_step || s1_step || lv_idle) begin
      lv_sk_p  <= '0;
      lv_sk_fl <= 1'b0;
      lv_sk_nl <= 1'b0;
    end else begin
      if (lv_ph_chg && !(&lv_sk_p)) lv_sk_p <= lv_sk_p + 5'd1;
      if (lv_sk_fl_e)               lv_sk_fl <= 1'b1;
      if (lv_sk_nl_e)               lv_sk_nl <= 1'b1;
    end
  end
end
always_comb begin
  lv_sk_cur = '0;
  if (`KISS.ctrl_fsm_cs[super_pkg::CSM_RESET] || `KISS.ctrl_fsm_cs[super_pkg::CSM_BOOT_SET])
                                                          lv_sk_cur = 10'(lv_cnt_D_Boot);
  else if (`KISS.ctrl_fsm_cs[super_pkg::CSM_DECODE])      lv_sk_cur = `KDUT.ir_valid[0] ? lv_cnt_D_Issue :
                                                                                        10'(lv_cnt_D_Fetch);
  else if (`KISS.ctrl_fsm_cs[super_pkg::CSM_CMT_FLUSH])   lv_sk_cur = 10'(lv_cnt_D_Flush);
  else if (`KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_TRVK])   lv_sk_cur = 10'(lv_cnt_D_Trvk);
  else if (`KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_CMT0])   lv_sk_cur = lv_cnt_D_Cmt0;
  else if (`KISS.ctrl_fsm_cs[super_pkg::CSM_ISSUE_SPECIAL]) lv_sk_cur = 10'(lv_cnt_D_Special);
  else if (`KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_FINAL])  lv_sk_cur = lv_cnt_D_Final;
  else if (`KISS.ctrl_fsm_cs[super_pkg::CSM_WAIT_CMPLX])  lv_sk_cur = 10'(lv_cnt_D_WCmplx);
end
// Longest step-less phase walk to each phase (f / i: DECODE without / with
// ir0): [RESET 1, BOOT_SET 2 |] {ISSUE_SPECIAL(step) -> SLEEP 1 |
// WAIT_CMPLX 1 -> WAIT_FINAL 2} -> f 3 -> i 4 -> WAIT_CMT0 5 ->
// ISSUE_SPECIAL 6; fl: CMT_FLUSH 6 -> WAIT_TRVK 7 -> f 8 -> i 9 ->
// WAIT_CMT0 10 -> ISSUE_SPECIAL 11; nl: WAIT_FINAL 12 -> f 13 -> i 14 ->
// WAIT_CMT0 15 -> ISSUE_SPECIAL 16 (a step).
`define LV_CS(S) `KISS.ctrl_fsm_cs[super_pkg::CSM_``S]
always_comb begin
  lv_sk_t = 5'd16;
  if (lv_sk_nl_e) begin
    if      (`LV_CS(WAIT_FINAL))                    lv_sk_t = 5'd12;
    else if (`LV_CS(DECODE) && !`KDUT.ir_valid[0])  lv_sk_t = 5'd13;
    else if (`LV_CS(DECODE))                        lv_sk_t = 5'd14;
    else if (`LV_CS(WAIT_CMT0))                     lv_sk_t = 5'd15;
  end else if (lv_sk_fl_e) begin
    if      (`LV_CS(CMT_FLUSH))                     lv_sk_t = 5'd6;
    else if (`LV_CS(WAIT_TRVK))                     lv_sk_t = 5'd7;
    else if (`LV_CS(DECODE) && !`KDUT.ir_valid[0])  lv_sk_t = 5'd8;
    else if (`LV_CS(DECODE))                        lv_sk_t = 5'd9;
    else if (`LV_CS(WAIT_CMT0))                     lv_sk_t = 5'd10;
    else if (`LV_CS(ISSUE_SPECIAL))                 lv_sk_t = 5'd11;
  end else begin
    if      (`LV_CS(RESET) || `LV_CS(SLEEP) || `LV_CS(WAIT_CMPLX)) lv_sk_t = 5'd1;
    else if (`LV_CS(BOOT_SET) || `LV_CS(WAIT_FINAL))               lv_sk_t = 5'd2;
    else if (`LV_CS(DECODE) && !`KDUT.ir_valid[0])  lv_sk_t = 5'd3;
    else if (`LV_CS(DECODE))                        lv_sk_t = 5'd4;
    else if (`LV_CS(WAIT_CMT0))                     lv_sk_t = 5'd5;
    else if (`LV_CS(ISSUE_SPECIAL))                 lv_sk_t = 5'd6;
  end
end
// After a flush nothing is issued until the next step, so the scoreboard
// stays empty: no second commit error.
Live_R_StepFl:   assert property (lv_sk_fl && !`LV_CS(CMT_FLUSH) |->
                                  (lv_sbd_n == 4'd0) && !`KDUT.cmt_err &&
                                  (`LV_CS(WAIT_TRVK) || `LV_CS(DECODE) || `LV_CS(WAIT_CMT0) ||
                                   `LV_CS(ISSUE_SPECIAL) || `LV_CS(WAIT_FINAL)));
// A NULL special case needs a handle_* to drop while WAIT_CMT0 drains (a
// committed CSR write). After it the scoreboard is empty and nothing
// commits, so a later WAIT_CMT0 keeps its handle_special and the next
// ISSUE_SPECIAL is a step.
Live_R_StepNl:   assert property (lv_sk_nl |->
                                  (lv_sbd_n == 4'd0) && !`KDUT.cmt_err && !`KDUT.trvk_outstanding &&
                                  (`LV_CS(WAIT_FINAL) || `LV_CS(DECODE) || `LV_CS(WAIT_CMT0) ||
                                   `LV_CS(ISSUE_SPECIAL)) &&
                                  (!`LV_CS(WAIT_CMT0) || `KISS.handle_special) &&
                                  (!`LV_CS(ISSUE_SPECIAL) || s0_step));
Live_R_StepPh:   assert property (lv_sk_pe <= 6'(lv_sk_t));
Live_R_StepP:    assert property (lv_sk_pe <= 6'd16);
Live_R_StepRk:   assert property (!lv_idle |->
                                  (17'(lv_cnt_StepK) <= 17'(lv_sk_cur) + 17'd801 * 17'(lv_sk_pe)));
// While an interrupt is pending and enabled no other step can happen except
// in the ISSUE_SPECIAL cycle latched before it arose (special case priority:
// commit error, issue error > irq > sysctl/cmplx); an EXEC trap disables it.
Live_R_IrqStep:  assert property (`KISS.handle_irq |-> (17'(lv_cnt_Irq) <= 17'(lv_cnt_StepK) + 17'd2));
// Progress: in a trap shadow, steps do not count but the shadow ends within
// D_Shadow (it starts the cycle after the trap's own update); outside it
// every step updates (s0_shadow = shadow_q, s1 issues only with s0).
Live_R_ProgSh:   assert property (shadow_q |-> (17'(lv_cnt_Progress) <= 17'(lv_cnt_D_Shadow) + 17'd1));
Live_R_ProgSt:   assert property (!shadow_q && !lv_idle |->
                                  (17'(lv_cnt_Progress) <= 17'(lv_cnt_StepK) + 17'd802));

////////////////////// Covers //////////////////////

// Non-vacuity of the waits the properties exempt or measure.
Cov_Live_Sleep:   cover property (lv_sleep);
Cov_Live_Wake:    cover property (lv_sleep && lv_irq_pend ##1 !lv_sleep);
Cov_Live_IrqStep: cover property (s0_irq);
Cov_Live_AmoDone: cover property (`KDUT.cmplx_instr_done);

////////////////////// Unbounded forms //////////////////////

`ifdef E2E_LIVE_NATIVE
// Always eventually: progress or the WFI idle state; a pending enabled
// interrupt is eventually taken or withdrawn (an instruction ahead of it
// may clear mstatus.MIE; Env_IrqHeld keeps the line itself).
Live_EvProgress: assert property (s_eventually (lv_progress || lv_idle));
Live_EvIrq:      assert property (`KISS.handle_irq |-> s_eventually (s0_irq || !`KISS.handle_irq));
`endif

`undef LV_DWELL
`undef LV_DWELLW
`undef LV_MD
`undef LV_LSU
`undef LV_CPX
`undef LV_HD
`undef LV_MP
`undef LV_TRVK
`undef LV_CS
