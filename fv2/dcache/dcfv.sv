// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

//
// Standalone proof of rtl/dcache.sv (dcache/README.md).
//
// The cache snoops the LSU (request accepted = lsu_req_i & lsu_req_done_i,
// one response per request) and forwards load-hit data to the issuer
// (fwd_info_o). It must never forward a value other than the one the load
// reads from memory.
//
// Memory model: one symbolic word address A (rigid) and its content mem_q
// (free initial value). Loads never change memory. A store-type response
// (!is_load, !is_csr) updates mem_q:
//   - good, aligned, non-capability, not SC: exact byte-lane merge of wdata;
//   - anything that may or may not write, or writes a value the cache cannot
//     know (bus/CHERI error, SC, misaligned split, capability store): every
//     word it may touch gets a free value (havoc, hv_i).
// The bus returns mem_q for every good aligned non-capability load of A.
//
module dcfv_top import super_pkg::*; (
  input  logic          clk_i,
  input  logic          rst_ni,

  // dcache inputs (free, constrained by Env_* below)
  input  logic          cache_enable_i,
  input  logic          flush_i,
  input  logic          us_valid_i,
  input  logic          lspl_rdy_i,
  input  lsu_req_info_t lsu_req_dec_i,
  input  logic          lsu_req_i,
  input  lsu_req_info_t lsu_req_info_i,
  input  logic          lsu_req_done_i,
  input  logic          lsu_resp_valid_i,
  input  logic          lsu_resp_err_i,
  input  logic [MemW-1:0] data_rdata_i,
  input  waw_act_t      waw_act_i,

  // memory model
  input  logic [29:0]   sym_a_i,      // the tracked word address (addr[31:2])
  input  logic [31:0]   hv_i          // havoc value
);

  logic [31:0] fwd_act;
  pl_fwd_t     fwd_info;

  dcache dut (
    .clk_i, .rst_ni, .cache_enable_i, .flush_i, .us_valid_i, .lspl_rdy_i,
    .lsu_req_dec_i, .lsu_req_i, .lsu_req_info_i, .lsu_req_done_i,
    .lsu_resp_valid_i, .lsu_resp_err_i, .data_rdata_i, .waw_act_i,
    .fwd_act_o  (fwd_act),
    .fwd_info_o (fwd_info)
  );

  default clocking @(posedge clk_i); endclocking
  default disable iff (!rst_ni);

  // ---------------------------------------------------------------------
  // Reference semantics (written independently of dcache.sv)
  // ---------------------------------------------------------------------

  // Value a load writes to rd, from the memory word it reads.
  function automatic logic [31:0] ref_lext(logic [1:0] dt, logic se, logic [1:0] off,
                                           logic [31:0] w);
    logic [7:0]  b;
    logic [15:0] h;
    b = w[8*off +: 8];
    h = off[1] ? w[31:16] : w[15:0];
    case (dt)
      2'b00:   return w;
      2'b01:   return {{16{se & h[15]}}, h};
      default: return {{24{se & b[7]}}, b};
    endcase
  endfunction

  // Memory word after an aligned store of type dt at byte offset off.
  function automatic logic [31:0] ref_merge(logic [1:0] dt, logic [1:0] off,
                                            logic [31:0] wd, logic [31:0] old);
    logic [3:0]  be;
    logic [31:0] lanes, res;
    case (dt)
      2'b00:   begin be = 4'b1111;                     lanes = wd;             end
      2'b01:   begin be = off[1] ? 4'b1100 : 4'b0011;  lanes = {2{wd[15:0]}};  end
      default: begin be = 4'b0001 << off;              lanes = {4{wd[7:0]}};   end
    endcase
    for (int k = 0; k < 4; k++) res[8*k +: 8] = be[k] ? lanes[8*k +: 8] : old[8*k +: 8];
    return res;
  endfunction

  // Integer access not contained in its aligned word with natural alignment.
  // Capabilities are 8-byte granules (ref_touch).
  function automatic logic ref_mis(lsu_req_info_t r);
    return !r.is_csr && !r.is_cap &&
           (((r.data_type == 2'b00) && (r.addr[1:0] != 2'b00)) ||
            ((r.data_type == 2'b01) && r.addr[0]));
  endfunction

  function automatic logic is_st(lsu_req_info_t r);
    return !r.is_load && !r.is_csr;
  endfunction

  // Could this store-type request write word a?
  function automatic logic ref_touch(lsu_req_info_t r, logic [29:0] a);
    if (r.is_cap)        return (r.addr[31:3] == a[29:1]);
    else if (ref_mis(r)) return (r.addr[31:2] == a) || (r.addr[31:2] + 30'd1 == a);
    else                 return (r.addr[31:2] == a);
  endfunction

  // ---------------------------------------------------------------------
  // LSU protocol monitor
  // ---------------------------------------------------------------------
  logic          acc;      // request accepted
  logic          outst_q;  // accepted, response not yet seen
  lsu_req_info_t rq;       // the accepted request (independent copy)

  assign acc = lsu_req_i & lsu_req_done_i;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      outst_q <= 1'b0;
      rq      <= NULL_LSU_REQ_INFO;
    end else begin
      if (acc)                   outst_q <= 1'b1;
      else if (lsu_resp_valid_i) outst_q <= 1'b0;
      if (acc) rq <= lsu_req_info_i;
    end
  end

  // ---------------------------------------------------------------------
  // Environment (dcache/README.md §3; to be discharged on lsu_if + LSU)
  // ---------------------------------------------------------------------
  // One response per accepted request, strictly after it.
  Env_RspOutst:  assume property (lsu_resp_valid_i |-> outst_q);
  // A new request is accepted only once the previous one has responded
  // (load_store_unit resp_wait), possibly in the same cycle.
  Env_OneOutst:  assume property (acc |-> (!outst_q || lsu_resp_valid_i));
  // Request encodings produced by ls_pipeline / cmplx_unit.
  Env_DtEnc:     assume property (acc |-> lsu_req_info_i.data_type != 2'b11);
  Env_CsrEnc:    assume property (acc && lsu_req_info_i.is_csr |->
                                  !lsu_req_info_i.is_load && !lsu_req_info_i.is_cap &&
                                  (lsu_req_info_i.amo_flag == 4'b0) && !lsu_req_info_i.cache_ok);
  Env_AmoEnc:    assume property (acc && (lsu_req_info_i.amo_flag != 4'b0) |->
                                  $onehot(lsu_req_info_i.amo_flag) && !lsu_req_info_i.is_cap &&
                                  (lsu_req_info_i.data_type == 2'b00) && !lsu_req_info_i.cache_ok &&
                                  (lsu_req_info_i.is_load == (lsu_req_info_i.amo_flag[0] |
                                                              lsu_req_info_i.amo_flag[2])));
  // A misaligned capability access always faults before reaching the bus
  // (check_ls_err), so it never completes without error.
  Env_CapAlign:  assume property (lsu_resp_valid_i && !lsu_resp_err_i && rq.is_cap |->
                                  rq.addr[2:0] == 3'b000);
  // The tracked address is fixed.
  Env_ARigid:    assume property ($stable(sym_a_i));

  // ---------------------------------------------------------------------
  // Memory model
  // ---------------------------------------------------------------------
  logic        rsp, rsp_st, rsp_hv, rsp_ex;
  logic [31:0] mem_q, mem_nxt;

  assign rsp    = lsu_resp_valid_i;
  assign rsp_st = rsp && is_st(rq) && ref_touch(rq, sym_a_i);
  // A store to A whose effect is exact: good, aligned, not capability, not SC.
  assign rsp_ex = rsp_st && !lsu_resp_err_i && !rq.is_cap && !ref_mis(rq) && !rq.amo_flag[1];
  assign rsp_hv = rsp_st && !rsp_ex;

  always_comb begin
    mem_nxt = mem_q;
    if (rsp_ex)      mem_nxt = ref_merge(rq.data_type, rq.addr[1:0], rq.wdata[31:0], mem_q);
    else if (rsp_hv) mem_nxt = hv_i;
  end

  // No reset: the initial memory content is arbitrary.
  always_ff @(posedge clk_i) mem_q <= mem_nxt;

  // The bus returns the memory word for a good aligned load of A. The whole
  // word is returned whatever the size (the cache fills lines from it).
  Env_LoadData:  assume property (rsp && rq.is_load && !rq.is_cap && !ref_mis(rq) &&
                                  !lsu_resp_err_i && (rq.addr[31:2] == sym_a_i) |->
                                  data_rdata_i[31:0] == mem_q);

  // ---------------------------------------------------------------------
  // Checks
  // ---------------------------------------------------------------------

  // Coherence: a valid line holding A holds the memory content of A.
  for (genvar i = 0; i < 4; i++) begin : g_line
    Coh_Line: assert property (dut.line_valid[i] && (dut.tags[i] == sym_a_i) |->
                               dut.cache_mem[i] == mem_q);
  end

  // A load of A that hits gets what it will read from memory: the content
  // after the store responding in this cycle, if any. Excused: that store
  // got an error response (it traps, and the younger load is flushed).
  logic hit, exc;
  assign hit = acc && dut.cache_rd_hit && (lsu_req_info_i.addr[31:2] == sym_a_i);
  assign exc = rsp_st && lsu_resp_err_i;

  Fwd_Hit: assert property (hit && !exc |->
    dut.cache_rdata_ext == ref_lext(lsu_req_info_i.data_type, lsu_req_info_i.sign_ext,
                                    lsu_req_info_i.addr[1:0], mem_nxt));

  // The same at the output: while fwd_info_o.valid[1] is set by a load of A,
  // data1 is that load's result.
  logic        lastA_q, exc_q;
  logic [31:0] exp_q;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      lastA_q <= 1'b0;
      exc_q   <= 1'b0;
      exp_q   <= '0;
    end else if (acc) begin
      lastA_q <= (lsu_req_info_i.addr[31:2] == sym_a_i);
      exc_q   <= exc;
      exp_q   <= ref_lext(lsu_req_info_i.data_type, lsu_req_info_i.sign_ext,
                          lsu_req_info_i.addr[1:0], mem_nxt);
    end
  end

  Fwd_Out:      assert property (fwd_info.valid[1] && lastA_q && !exc_q |->
                                 fwd_info.data1 == OpW'(exp_q));
  // Forwarding only ever comes from a cacheable aligned integer load.
  Fwd_OnlyLoad: assert property (fwd_info.valid[1] |->
                                 rq.is_load && rq.cache_ok && !rq.is_cap && !ref_mis(rq) &&
                                 !rq.is_csr && (rq.amo_flag == 4'b0));
  Fwd_ValidRd:  assert property (fwd_info.valid[1] |-> fwd_info.addr1 == rq.rd);
  Fwd_NoP0:     assert property (!fwd_info.valid[0]);

  // ---------------------------------------------------------------------
  // Induction helpers (state relations between the dcache and the monitor)
  // ---------------------------------------------------------------------
  Inv_ReqQ:    assert property (dut.lsu_req_q == outst_q);
  Inv_InfoQ:   assert property (dut.lsu_req_info_q == rq);
  Inv_UnalQ:   assert property (dut.unaligned_access_q ==
                                (!rq.is_csr && (((rq.data_type == 2'b00) && (rq.addr[1:0] != 2'b00)) ||
                                                ((rq.data_type == 2'b01) && rq.addr[0]))));
  Inv_RdHitQ:  assert property (dut.rd_hit_q |-> rq.is_load && rq.cache_ok && !rq.is_cap);
  Inv_FwdLoad: assert property (fwd_info.valid[1] |-> dut.rd_hit_q);
  // The accepted request satisfies the Env_*Enc encodings.
  Inv_RqEnc:   assert property ((rq.data_type != 2'b11) &&
                                (!rq.is_csr || (!rq.is_load && !rq.is_cap && (rq.amo_flag == 4'b0) &&
                                                !rq.cache_ok)) &&
                                ((rq.amo_flag == 4'b0) ||
                                 ($onehot(rq.amo_flag) && !rq.is_cap && (rq.data_type == 2'b00) &&
                                  !rq.cache_ok && (rq.is_load == (rq.amo_flag[0] | rq.amo_flag[2])))));

  // ---------------------------------------------------------------------
  // Covers (the checks are not vacuous)
  // ---------------------------------------------------------------------
  C_HitLine:      cover property (hit && !dut.byp_tag_match);
  C_HitByp:       cover property (hit && dut.byp_tag_match);
  C_HitByte:      cover property (hit && (lsu_req_info_i.data_type == 2'b10) && (lsu_req_info_i.addr[1:0] == 2'b11));
  C_HitHalfHi:    cover property (hit && (lsu_req_info_i.data_type == 2'b01) && lsu_req_info_i.addr[1]);
  C_FwdOut:       cover property (fwd_info.valid[1] && lastA_q);
  C_PartialUpd:   cover property (rsp_ex && (rq.data_type != 2'b00) && (|dut.update_valid));
  C_HitAfterPart: cover property ((rsp_ex && (rq.data_type == 2'b10)) ##[1:4] hit);
  C_Fill4:        cover property (&dut.line_valid);
  C_Replace:      cover property ((&dut.line_valid) && dut.resp_full_word && (dut.wr_tag_match == 4'b0));
  C_CapInv:       cover property (rsp && rq.is_cap && (|(dut.update_invalid & dut.line_valid)));
  C_HavocA:       cover property (rsp_hv && (|dut.line_valid));
  C_MemChange:    cover property ((rsp_ex && (mem_nxt != mem_q)) ##[1:4] hit);

endmodule
