// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

//
// ls_pipeline-level checks for the dcache (dcache/README.md):
//
//  1. Eq_*: the dcache cannot suppress or modify any memory access or any
//     other ls_pipeline output. Copy A (DCacheEn = 1) and copy B
//     (DCacheEn = 0) get identical inputs; every output other than the
//     forwarding ports must stay identical.
//  2. Waw_*: a forwarded load result is never visible once it is stale: after
//     a younger instruction writing the same register has issued, or after a
//     flush (the issuer cannot issue in the cycle right after a flush).
//     The watched instruction w is any LS instruction (oracle pick_i).
//  3. Obi_*: a data request waiting for grant is held stable (OBI).
//
module lspfv_top import super_pkg::*; import cheri_pkg::*; import csr_pkg::*; (
  input  logic              clk_i,
  input  logic              rst_ni,

  input  logic              cheri_pmode_i,
  input  logic              tsafe_en_i,
  input  logic              debug_mode_i,
  input  cpu_ctrl_t         cpu_ctrl_i,
  input  logic              flush_i,
  input  logic              us_valid_i,
  input  logic              sel_ira_i,
  input  ir_dec_t           ira_dec_i,
  input  ir_dec_t           irb_dec_i,
  input  full_data2_t       ira_full_data2_i,
  input  full_data2_t       irb_full_data2_i,
  input  logic              cmplx_lsu_req_valid_i,
  input  lsu_req_info_t     cmplx_lsu_req_info_i,
  input  logic              ds_rdy_i,
  input  logic              data_gnt_i,
  input  logic              data_rvalid_i,
  input  logic              data_err_i,
  input  logic              data_sc_fail_i,
  input  logic [MemW-1:0]   data_rdata_i,
  input  logic              data_pmp_err_i,
  input  waw_act_t          waw_act_i,
  input  logic [31:0]       tsmap_rdata_i,
  input  pcc_cap_t          pcc_cap_i,
  input  logic              csr_mstatus_mie_i,
  input  logic [RegW-1:0]   csr_rdata_i,
  input  logic              illegal_csr_insn_i,

  input  logic              pick_i       // oracle: watch this LS instruction
);

`define LSP_OUTS(P) \
  logic             P``lspl_rdy, P``lspl_valid; \
  pl_out_t          P``lspl_output; \
  logic             P``data_req, P``data_we, P``data_is_cap; \
  logic [3:0]       P``data_be, P``data_amo_flag; \
  logic [31:0]      P``data_addr; \
  logic [MemW-1:0]  P``data_wdata; \
  logic [31:0]      P``fwd_act; \
  pl_fwd_t          P``fwd_info; \
  logic [4:0]       P``trvk_addr; \
  logic             P``trvk_en, P``trvk_clrtag, P``trvk_outstanding, P``tsmap_cs; \
  logic [15:0]      P``tsmap_addr; \
  logic             P``csr_access, P``csr_cheri, P``csr_op_en; \
  csr_op_e          P``csr_op; \
  csr_num_e         P``csr_addr; \
  logic [FullW-1:0] P``csr_wdata; \
  logic             P``csr_lsu_wr_req; \
  logic [31:0]      P``csr_lsu_addr;

`define LSP_INST(NAME, P, DC) \
  ls_pipeline #(.CHERIoTEn(1'b1), .LoadFiltEn(1'b1), .EarlyLoad(1'b1), .DCacheEn(DC), \
                .RV32A(1'b1)) NAME ( \
    .clk_i, .rst_ni, .cheri_pmode_i, .tsafe_en_i, .debug_mode_i, .cpu_ctrl_i, .flush_i, \
    .us_valid_i, .lspl_rdy_o(P``lspl_rdy), .sel_ira_i, .ira_dec_i, .irb_dec_i, \
    .ira_full_data2_i, .irb_full_data2_i, .cmplx_lsu_req_valid_i, .cmplx_lsu_req_info_i, \
    .ds_rdy_i, .lspl_valid_o(P``lspl_valid), .lspl_output_o(P``lspl_output), \
    .data_req_o(P``data_req), .data_we_o(P``data_we), .data_be_o(P``data_be), \
    .data_is_cap_o(P``data_is_cap), .data_amo_flag_o(P``data_amo_flag), \
    .data_addr_o(P``data_addr), .data_wdata_o(P``data_wdata), \
    .data_gnt_i, .data_rvalid_i, .data_err_i, .data_sc_fail_i, .data_rdata_i, .data_pmp_err_i, \
    .waw_act_i, .fwd_act_o(P``fwd_act), .fwd_info_o(P``fwd_info), \
    .trvk_addr_o(P``trvk_addr), .trvk_en_o(P``trvk_en), .trvk_clrtag_o(P``trvk_clrtag), \
    .trvk_outstanding_o(P``trvk_outstanding), .tsmap_cs_o(P``tsmap_cs), \
    .tsmap_addr_o(P``tsmap_addr), .tsmap_rdata_i, .pcc_cap_i, .csr_mstatus_mie_i, \
    .csr_access_o(P``csr_access), .csr_cheri_o(P``csr_cheri), .csr_op_en_o(P``csr_op_en), \
    .csr_op_o(P``csr_op), .csr_addr_o(P``csr_addr), .csr_wdata_o(P``csr_wdata), \
    .csr_rdata_i, .illegal_csr_insn_i, \
    .csr_lsu_wr_req_o(P``csr_lsu_wr_req), .csr_lsu_addr_o(P``csr_lsu_addr));

  `LSP_OUTS(a_)
  `LSP_OUTS(b_)
  `LSP_INST(ua, a_, 1'b1)
  `LSP_INST(ub, b_, 1'b0)

  default clocking @(posedge clk_i); endclocking
  default disable iff (!rst_ni);

  // ---------------------------------------------------------------------
  // Environment (issuer, cmplx_unit and data bus); see README §3
  // ---------------------------------------------------------------------
  logic iss, cm_ent, acc, popo, err_q;
  logic [3:0] ls_n;       // LS instructions issued and not yet delivered to commit
  logic [1:0] cm_n;       // complex (AMO) requests entered and not yet delivered
  logic [1:0] bus_out;    // granted data requests without rvalid

  assign iss    = us_valid_i & a_lspl_rdy;
  assign cm_ent = cmplx_lsu_req_valid_i & a_lspl_rdy;
  assign acc    = ua.lsu_req & ua.lsu_req_done;
  assign popo   = a_lspl_valid & ds_rdy_i;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      ls_n    <= '0;
      cm_n    <= '0;
      err_q   <= 1'b0;
      bus_out <= '0;
    end else begin
      // LS instructions and complex requests are never in flight together
      ls_n    <= flush_i ? 4'd0 : ls_n + 4'(iss) - 4'(popo && (cm_n == 2'd0));
      cm_n    <= flush_i ? 2'd0 : cm_n + 2'(cm_ent) - 2'(popo && (cm_n != 2'd0));
      // committer.cmt_err_q
      err_q   <= flush_i ? 1'b0 : (err_q | (popo & a_lspl_output.err));
      bus_out <= bus_out + 2'(a_data_req & data_gnt_i) - 2'(data_rvalid_i);
    end
  end

  // kudu_top ties data_pmp_err_i to 0.
  Env_NoPmp:      assume property (!data_pmp_err_i);
  // The only flush source is cmt_err (ALU/mult pipelines never report err;
  // issuer-side exceptions go through WAIT_CMT0 instead): committer.cmt_err_q
  // is set the cycle after an LS result with err is committed, and the
  // controller enters CMT_FLUSH one cycle later at the earliest. While
  // cmt_err_q is set nothing is committed or issued.
  // LSP_FREE_FLUSH drops this link (flush at any time the issuer is not
  // issuing), to see which results depend on it (README §3).
`ifndef LSP_FREE_FLUSH
  Env_FlushErr:   assume property (flush_i |-> err_q && $past(err_q));
`endif
  Env_ErrNoPop:   assume property (err_q |-> !ds_rdy_i);
  Env_ErrNoIss:   assume property (err_q |-> !us_valid_i && !cmplx_lsu_req_valid_i);
  // Issuer controller: no issue in CMT_FLUSH or in the WAIT_TRVK cycle after it.
  Env_FlushIss:   assume property (flush_i |-> !us_valid_i);
  Env_FlushIss1:  assume property ($past(flush_i) |-> !us_valid_i);
  // Complex (AMO) requests are issued from WAIT_CMPLX, once every earlier
  // instruction has committed; normal issue resumes only after the AMO has
  // committed (WAIT_FINAL). cmplx_unit fixes the request shape.
  Env_CmplxIdle:  assume property (cmplx_lsu_req_valid_i |-> (ls_n == 4'd0) && (cm_n == 2'd0) && !us_valid_i);
  Env_IssNoCm:    assume property (us_valid_i |-> (cm_n == 2'd0));
  Env_CmplxNoC:   assume property (!cmplx_lsu_req_info_i.cache_ok && !cmplx_lsu_req_info_i.is_cap &&
                                   (cmplx_lsu_req_info_i.data_type == 2'b00) &&
                                   (cmplx_lsu_req_info_i.is_load ?
                                      (cmplx_lsu_req_info_i.amo_flag == 4'b0100) && !cmplx_lsu_req_info_i.rf_we :
                                      (cmplx_lsu_req_info_i.amo_flag == 4'b1000) && cmplx_lsu_req_info_i.rf_we));
  // Data bus: one rvalid per granted request, strictly after the grant.
  Env_Rvalid:     assume property (data_rvalid_i |-> bus_out != 2'd0);
  Env_PmodeRigid: assume property ($stable(cheri_pmode_i));

  // ---------------------------------------------------------------------
  // 1. The dcache does not change any non-forwarding output
  // ---------------------------------------------------------------------
  Eq_Bus:   assert property ({a_data_req, a_data_we, a_data_be, a_data_is_cap, a_data_amo_flag,
                              a_data_addr, a_data_wdata} ==
                             {b_data_req, b_data_we, b_data_be, b_data_is_cap, b_data_amo_flag,
                              b_data_addr, b_data_wdata});
  Eq_Rdy:   assert property (a_lspl_rdy == b_lspl_rdy);
  Eq_Out:   assert property ({a_lspl_valid, a_lspl_output} == {b_lspl_valid, b_lspl_output});
  Eq_Trvk:  assert property ({a_trvk_addr, a_trvk_en, a_trvk_clrtag, a_trvk_outstanding,
                              a_tsmap_cs, a_tsmap_addr} ==
                             {b_trvk_addr, b_trvk_en, b_trvk_clrtag, b_trvk_outstanding,
                              b_tsmap_cs, b_tsmap_addr});
  Eq_Csr:   assert property ({a_csr_access, a_csr_cheri, a_csr_op_en, a_csr_op, a_csr_addr,
                              a_csr_wdata, a_csr_lsu_wr_req, a_csr_lsu_addr} ==
                             {b_csr_access, b_csr_cheri, b_csr_op_en, b_csr_op, b_csr_addr,
                              b_csr_wdata, b_csr_lsu_wr_req, b_csr_lsu_addr});

  // ---------------------------------------------------------------------
  // 2. Forwarding is never stale (copy A)
  // ---------------------------------------------------------------------
  // Issue-to-accept pairing: LS instructions reach the LSU in issue order;
  // a complex request is only accepted when none is pending (Env_CmplxIdle).
  logic [3:0] q_n;        // issued LS instructions not yet accepted
  logic       acc_ls;     // this accept belongs to an issued LS instruction
  assign acc_ls = acc && ((q_n != 4'd0) || iss);

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) q_n <= '0;
    else         q_n <= flush_i ? 4'd0 : q_n + 4'(iss) - 4'(acc_ls);
  end

  logic       w_on, w_acc, w_dead, w_stale, w_fl, fwd_w, last_ls;
  logic [3:0] w_pos;
  logic [4:0] w_rd, iss_rd;
  logic       w_new, w_acc_now;

  assign iss_rd    = sel_ira_i ? ira_dec_i.rd : irb_dec_i.rd;
  assign w_new     = !w_on && iss && pick_i;
  // the watched instruction is accepted in this cycle
  assign w_acc_now = acc_ls && ((w_new && (q_n == 4'd0)) ||
                                (w_on && !w_acc && !w_dead && (w_pos == 4'd0)));

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      w_on <= 1'b0; w_acc <= 1'b0; w_dead <= 1'b0; w_stale <= 1'b0; w_fl <= 1'b0;
      w_pos <= '0; w_rd <= '0; fwd_w <= 1'b0; last_ls <= 1'b0;
    end else begin
      if (w_new) begin
        w_on  <= 1'b1;
        w_rd  <= iss_rd;
        w_pos <= (acc_ls && (q_n != 4'd0)) ? q_n - 4'd1 : q_n;
      end else if (w_on && !w_acc && !w_dead && acc_ls && (w_pos != 4'd0)) begin
        w_pos <= w_pos - 4'd1;
      end
      if (w_acc_now) w_acc <= 1'b1;
      if (flush_i && (w_on || w_new) && !w_acc && !w_acc_now) w_dead <= 1'b1;
      // a younger writer of w_rd issued after w
      if (w_on && ((waw_act_i.valid[0] && (waw_act_i.rd0 == w_rd)) ||
                   (waw_act_i.valid[1] && (waw_act_i.rd1 == w_rd)))) w_stale <= 1'b1;
      if (flush_i && (w_on || w_new)) w_fl <= 1'b1;
      // the forwarding registers were last written by w's accept
      if (acc) fwd_w   <= w_acc_now;
      if (acc) last_ls <= acc_ls;
    end
  end

  Waw_NoStale: assert property (a_fwd_info.valid[1] && fwd_w && !$past(flush_i) |->
                                !w_stale && !w_fl);
  Waw_Rd:      assert property (a_fwd_info.valid[1] && fwd_w |-> a_fwd_info.addr1 == w_rd);
  Waw_FromLs:  assert property (a_fwd_info.valid[1] |-> last_ls);
  // fwd_act_o (the issuer's RAW bypass) is exactly the forwarded register
  Waw_Act:     assert property (a_fwd_act == ((a_fwd_info.valid[1] && (a_fwd_info.addr1 != 5'd0)) ?
                                              (32'd1 << a_fwd_info.addr1) : 32'd0));
  Gh_QBound:   assert property (q_n <= 4'd3);

  C_WawFwd:    cover property (a_fwd_info.valid[1] && fwd_w);
  C_WawFwd2:   cover property (a_fwd_info.valid[1] && fwd_w ##1 a_fwd_info.valid[1] && fwd_w);
  C_WawCancel: cover property (a_fwd_info.valid[1] && fwd_w ##1 w_stale && !a_fwd_info.valid[1]);
  C_FlushFwd:  cover property (flush_i && a_fwd_info.valid[1]);
  C_EarlyAcc:  cover property (w_new && w_acc_now);

  // ---------------------------------------------------------------------
  // 3. A data request waiting for grant stays stable (copy A)
  // ---------------------------------------------------------------------
  Obi_ReqHold:   assert property (a_data_req && !data_gnt_i |=> a_data_req);
  Obi_ReqStable: assert property (a_data_req && !data_gnt_i |=>
                                  $stable({a_data_we, a_data_be, a_data_is_cap, a_data_amo_flag,
                                           a_data_addr, a_data_wdata}));
  C_GntWait:     cover property (a_data_req && !data_gnt_i ##1 a_data_req && a_data_we && data_gnt_i);

  // ---------------------------------------------------------------------
  // 4. Induction helpers (copy A) for Waw_FromLs and Obi_ReqStable
  // ---------------------------------------------------------------------
  // Waw_FromLs: a forwarding accept is an LS instruction (acc_ls). The
  // dcache WAW FIFO holds exactly the q_n issued, unaccepted LS
  // instructions; lsu_if holds those plus any unaccepted complex request
  // (cq_n), never both kinds, and a complex request is never cache_ok.
  logic [1:0] cq_n;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) cq_n <= '0;
    else         cq_n <= flush_i ? 2'd0 : cq_n + 2'(cm_ent) - 2'(acc && !acc_ls);
  end

  logic [2:0] lsif_st;
  logic       lsif_wg, lsif_dv;
  assign lsif_st = ua.lsu_if_i.lsif_fsm_q;
  assign lsif_wg = (lsif_st == 3'h1) || (lsif_st == 3'h3);           // DLY0_WGNT, DLY1_WGNT
  assign lsif_dv = ((lsif_st == 3'h2) || (lsif_st == 3'h3)) && ua.lsu_if_i.req_dly_valid;

  Gh_DcWaw:  assert property (3'(ua.genblk1.dcache_i.waw_fifo_i.wr_ptr_q -
                                 ua.genblk1.dcache_i.waw_fifo_i.rd_ptr_q) == q_n[2:0]);
  Gh_Pend:   assert property (4'(lsif_wg) + 4'(lsif_dv) == q_n + 4'(cq_n));
  Gh_CqOne:  assert property (cq_n != 2'd0 |-> (cq_n == 2'd1) && (q_n == 4'd0));
  Gh_CqCm:   assert property (cq_n <= cm_n);
  // accounting: issued and undelivered = unaccepted + accepted-undelivered
  // (a_n); the latter are in the WB FIFO or the LSU's outstanding response.
  logic [2:0] wb_cnt;
  assign wb_cnt = 3'(ua.wb_fifo_i.wr_ptr_q - ua.wb_fifo_i.rd_ptr_q);
  logic [2:0] a_n;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) a_n <= '0;
    else         a_n <= flush_i ? 3'd0 : a_n + 3'(acc) - 3'(popo);
  end
  Gh_Acct:   assert property (5'(ls_n) + 5'(cm_n) == 5'(q_n) + 5'(cq_n) + 5'(a_n));
  Gh_ANwb:   assert property (a_n == wb_cnt + 3'(ua.load_store_unit_i.outstanding_resp_q &&
                                                 (ua.load_store_unit_i.ls_fsm_cs == IDLE)));
  Gh_CmLs:   assert property (cm_n != 2'd0 |-> (ls_n == 4'd0) && (q_n == 4'd0));
  Gh_CqAn:   assert property (cq_n != 2'd0 |-> a_n == 3'd0);
  // the WB FIFO (depth 4) never overflows: a request starts only with at most
  // 2 entries (wr_rdy2), plus at most one earlier response written meanwhile
  Gh_WbMax4: assert property (wb_cnt <= 3'd4);
  Gh_WbOut:  assert property (ua.load_store_unit_i.outstanding_resp_q |-> wb_cnt <= 3'd3);
  // after an error response nothing is outstanding until the flush
  Gh_ErrOut: assert property (ua.resp_err_latched |-> !ua.load_store_unit_i.outstanding_resp_q);
  Gh_ErrBus: assert property (ua.resp_err_latched |-> bus_out == 2'd0);
  Gh_BusOut: assert property (bus_out != 2'd0 |-> ua.load_store_unit_i.outstanding_resp_q);
  Gh_BusKind: assert property (bus_out != 2'd0 |-> !ua.load_store_unit_i.req_err_q &&
                                                   !ua.load_store_unit_i.csr_go_q);
  Gh_CqNoC:  assert property (cq_n != 2'd0 |-> (!lsif_wg || !ua.lsu_if_i.req_hold_q.cache_ok) &&
                                               (!lsif_dv || !ua.lsu_if_i.req_dly_q.cache_ok));

  // Obi_ReqStable: while the LSU is mid-request, lsu_if holds the request in
  // req_hold_q, which equals the LSU's captured copy. After an error
  // response no new request starts (wb_rdy is 0 until the flush), so a
  // flush always finds the LSU idle.

  Gh_LsuWg:   assert property (ua.load_store_unit_i.ls_fsm_cs != IDLE |-> lsif_wg);
  Gh_LsuInfo: assert property (ua.load_store_unit_i.ls_fsm_cs != IDLE |->
                               ua.load_store_unit_i.lsu_req_info_q == ua.lsu_req_info);
  Gh_Mis:     assert property (ua.load_store_unit_i.handle_misaligned_q |->
                               ua.load_store_unit_i.ls_fsm_cs inside {WAIT_RVALID_MIS, WAIT_GNT});
  Gh_NoPmp:   assert property (!ua.load_store_unit_i.pmp_err_q);
  // a non-idle LSU has a response outstanding, and the state matches the
  // split (misaligned) shape of the request it holds
  logic split_req;
  assign split_req = !ua.lsu_req_info.is_cap &&
                     (((ua.lsu_req_info.data_type == 2'b00) && (ua.lsu_req_info.addr[1:0] != 2'b00)) ||
                      ((ua.lsu_req_info.data_type == 2'b01) && (ua.lsu_req_info.addr[1:0] == 2'b11)));
  Gh_LsuOut:  assert property (ua.load_store_unit_i.ls_fsm_cs != IDLE |->
                               ua.load_store_unit_i.outstanding_resp_q);
  Gh_Split:   assert property (ua.load_store_unit_i.ls_fsm_cs != IDLE |->
                               split_req == ((ua.load_store_unit_i.ls_fsm_cs != WAIT_GNT) ||
                                             ua.load_store_unit_i.handle_misaligned_q));
  Gh_MisRv:   assert property (ua.load_store_unit_i.ls_fsm_cs == WAIT_RVALID_MIS |->
                               ua.load_store_unit_i.handle_misaligned_q);
  Gh_MisGnt:  assert property (ua.load_store_unit_i.ls_fsm_cs == WAIT_GNT_MIS |->
                               !ua.load_store_unit_i.handle_misaligned_q);
  Gh_BusGnt:  assert property (ua.load_store_unit_i.ls_fsm_cs inside {WAIT_GNT_MIS, WAIT_GNT} |->
                               bus_out == 2'd0);
  Gh_BusMis:  assert property (ua.load_store_unit_i.ls_fsm_cs == WAIT_RVALID_MIS |-> bus_out == 2'd1);
  Gh_BusOne:  assert property (bus_out <= 2'd1);
  Gh_ErrIdle: assert property (ua.resp_err_latched |-> ua.load_store_unit_i.ls_fsm_cs == IDLE);
  Gh_ErrQ:    assert property (err_q |-> ua.resp_err_latched);
  for (genvar i = 0; i < 4; i++) begin : g_wb_err
    pl_out_t ent;
    assign ent = pl_out_t'(ua.wb_fifo_i.fifo_mem[i]);
    Gh_WbErr: assert property ((3'(2'(2'(i) - ua.wb_fifo_i.rd_ptr_q[1:0])) < wb_cnt) && ent.err
                               |-> ua.resp_err_latched);
  end

  C_LsuMidFlush: cover property (flush_i && (ua.load_store_unit_i.ls_fsm_cs != IDLE));

endmodule
