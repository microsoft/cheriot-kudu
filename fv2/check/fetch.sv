// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Instruction-fetch consistency (README section 4.4, "Instruction fetch").
//
// Sail decodes the bits Kudu issues (insn_bits_of(ir_dec), abs.sv), so the
// rest of the harness would accept a front end that issues the wrong bits for
// a PC (wrong lane, wrong word, stale ALT data). This file ties the issued
// bits to the instruction memory seen on the bus.
//
// Memory model: one frozen symbolic halfword address fch_a (free, never
// changes) holds the frozen symbolic value fch_h. Every fetch response whose
// granted address covers fch_a returns fch_h in that lane; all other data
// stays free. Since fch_a/fch_h are arbitrary, proving the checks below for
// all of them proves that every issued halfword equals the memory halfword
// at its PC, for any memory that is constant while it is fetched (no
// self-modifying code, see README section 6).
//
// Bus errors (E2E_IERR): the fetch word fch_a[31:3] also has a frozen error
// flag fch_e, so an error is a property of the word, like its data. A response
// for that word reports instr_err_i == fch_e and, when there is no error, its
// data lane holds fch_h. Every issued entry's fetch error flags must then match
// memory: errs.fetch_err && !ferr2w is the error of the parcel at pc (Sail's
// fetch_bus_err(PC)), errs.fetch_err && ferr2w that of pc + 2 for a 32-bit
// entry (fetch_bus_err(PC + 2)), and only parcels without an error carry
// memory data. The spec takes these flags as its fetch_bus_err answers
// (spec_instance.sv), as it takes the issued bits as the fetched data.
// Without E2E_IERR, fch_e is 0 (Env_NoInstrErr).
//
// Included from top.sv after inv.sv (uses g_s0n, g_s0e, GS0W).

`define FPF `KDUT.if_stage_i.prefetch_buffer_i
`define KFF `FPF.fifo_i

logic [31:1] fch_a;
logic [15:0] fch_h;
logic        fch_e;
always_ff @(posedge clk_i) begin
  fch_a <= fch_a;
  fch_h <= fch_h;
end
`ifdef E2E_IERR
always_ff @(posedge clk_i) fch_e <= fch_e;
`else
assign fch_e = 1'b0;
`endif

// Bus address of the oldest outstanding request (answered by any response this
// cycle; head of the ghost queue in top.sv), and of the response held in the
// prefetch input register (KuduCfg1, IfRdataBypass = 0: instr_rdata_in is
// instr_rdata_i delayed one cycle; KuduCfg2, IfRdataBypass = 1: it is the bus
// response itself).
logic [31:0] fch_rsp_addr, fch_in_addr;
assign fch_rsp_addr = iq_addr[0];
`ifdef E2E_CFG2
assign fch_in_addr = fch_rsp_addr;
`else
always_ff @(posedge clk_i) begin
  fch_in_addr <= fch_rsp_addr;
end
`endif

// A 64-bit fetch word at word address w with error flag e: for the word
// fch_a[31:3], e is fch_e and, without an error, the lane covering fch_a holds
// fch_h (vacuous for other words).
function automatic logic fch_word_ok(logic [63:0] d, logic e, logic [31:3] w);
  logic [63:0] s;
  s = d >> {fch_a[2:1], 4'b0};
  return (w != fch_a[31:3]) || ((e == fch_e) && (e || (s[15:0] == fch_h)));
endfunction

// The parcel at pc with value v and error flag e.
function automatic logic fch_hw_ok(logic [31:0] pc, logic [15:0] v, logic e);
  return (pc[31:1] != fch_a) || ((e == fch_e) && (e || (v == fch_h)));
endfunction

// An entry at pc with low/high parcels lo/hi. The high parcel only exists for
// a 32-bit entry whose low parcel has no error (Sail stops at the first
// fault); ferr2w is only set on 32-bit entries.
function automatic logic fch_ent_ok(logic [31:0] pc, logic comp, logic [15:0] lo, logic [15:0] hi,
                                   logic ferr, logic f2w);
  logic le, he;
  le = ferr && !f2w;
  he = ferr && f2w;
  return fch_hw_ok(pc, lo, le) && (comp ? !he : (le || fch_hw_ok(pc + 32'd2, hi, he)));
endfunction

// Raw fetch-side entry (fetch_fifo64 out_instr / s0 FIFO; IfCompDecEn = 0, so
// insn is the raw 32 bits at pc, upper half is the next parcel).
function automatic logic fch_raw_ok(super_pkg::ir_reg_t r);
  return fch_ent_ok(r.pc, r.is_comp, r.insn[15:0], r.insn[31:16], r.errs.fetch_err, r.ferr2w);
endfunction

// Decoded entry: c_insn is the raw compressed parcel; a 32-bit insn passes the
// compressed decoder unchanged. These are exactly Sail's insn_bits_of bits.
function automatic logic fch_dec_ok(super_pkg::ir_dec_t d);
  return fch_ent_ok(d.pc, d.is_comp, d.is_comp ? d.c_insn : d.insn[15:0], d.insn[31:16],
                    d.errs.fetch_err, d.ferr2w);
endfunction

Env_FetchMem: assume property (instr_rvalid_i |-> fch_word_ok(instr_rdata_i, instr_err_i, fch_rsp_addr[31:3]));

////////////////////// Checks: issued bits == memory //////////////////////

// Every non-interrupt step: Sail's altFetch reads the low parcel (isRVC) and
// the fetch_bus_err answers in IFERR mode too.
Fetch_Iss0: assert property (s0_upd && !s0_irq |-> fch_dec_ok(s0_dec));
Fetch_Iss1: assert property (s1_upd |-> fch_dec_ok(s1_dec));

C_FetchIss32:  cover property (s0_upd && (s0_mode == MAIN_IDEX) && !s0_dec.is_comp && (s0_dec.pc[31:1] == fch_a));
C_FetchIssC:   cover property (s0_upd && (s0_mode == MAIN_IDEX) &&  s0_dec.is_comp && (s0_dec.pc[31:1] == fch_a));
C_FetchIssHi:  cover property (s0_upd && (s0_mode == MAIN_IDEX) && !s0_dec.is_comp && (s0_dec.pc[31:1] + 31'd1 == fch_a));
C_FetchIssX:   cover property (s0_upd && (s0_mode == MAIN_IDEX) && !s0_dec.is_comp && (s0_dec.pc[2:1] == 2'd3) &&
                               (s0_dec.pc[31:1] + 31'd1 == fch_a));
C_FetchIss1:   cover property (s1_upd && (s1_dec.pc[31:1] == fch_a));
`ifdef E2E_IERR
C_FetchErrLo:  cover property (s0_upd && (s0_mode == MAIN_IFERR) && s0_dec.errs.fetch_err && !s0_dec.ferr2w &&
                               (s0_dec.pc[31:1] == fch_a));
C_FetchErrHi:  cover property (s0_upd && (s0_mode == MAIN_IFERR) && s0_dec.errs.fetch_err && s0_dec.ferr2w &&
                               (s0_dec.pc[31:1] + 31'd1 == fch_a));
C_FetchErrMc:  cover property (s0_upd && s0_dec.errs.fetch_err && (s0_post_mcause == 32'd1));
`endif

////////////////////// Group G (fetch data): helper invariants //////////////////////

// Address bookkeeping. W(x) = x[31:3] is a fetch word address. The fifo
// holds words fifo_base + i (i < fifo_cnt); the input register and the bus
// response (when not discarded by a branch) are the next words, then the held
// or next request.
localparam int FFD = int'(KuduE2eCfg.PrefetchDepth) + (KuduE2eCfg.AltEnable ? 4 : 1);
localparam int FNR = int'(KuduE2eCfg.PrefetchDepth);  // rdata_outstanding_q width (<= 3)
logic [31:3] fch_base, fch_tail, fch_nxt;
logic [3:0]  fch_cnt;
logic        fch_pin;
// Bus requests outstanding (ghost queue iq_* in top.sv, oldest first): entry
// j is rdata_outstanding_q bit fch_in1 + j, and fch_pb[j] says it will be
// kept (not discarded by a branch). fch_npb counts them.
logic [1:0]     fch_in1;
logic [IQD-1:0] fch_pb;
logic [2:0]     fch_npb;
logic [3:0]     fch_disc;  // discard flags, padded (bits >= FNR are never outstanding)
assign fch_disc = 4'({{(4 - FNR){1'b1}}, `FPF.branch_discard_q});
assign fch_base = `KFF.instr_addr_q[31:3];
assign fch_cnt  = 4'($countones(`KFF.valid_q));
assign fch_tail = fch_base + 29'(fch_cnt);
`ifdef E2E_CFG2
// IfRdataBypass = 1: no input register; a response is the head bus request
// (still in iq and rdata_outstanding_q until the clock edge).
assign fch_in1  = 2'd0;
assign fch_pin  = 1'b0;
`else
assign fch_in1  = 2'(`FPF.instr_rvalid_in);
assign fch_pin  = `FPF.instr_rvalid_in && !`FPF.branch_discard_q[0];
`endif
for (genvar j = 0; j < IQD; j++) begin : g_fch_pb
  assign fch_pb[j] = (32'(iq_cnt) > j) && !fch_disc[2'(fch_in1) + 2'(j)];
end
assign fch_npb  = 3'($countones(fch_pb));
assign fch_nxt  = fch_tail + 29'(fch_pin) + 29'(fch_npb);

Inv_G_FVThm:  assert property (((`KFF.valid_q + 1'b1) & `KFF.valid_q) == '0);
// Outstanding requests are exactly the input register and the bus requests
// awaiting a response.
Inv_G_FOut:   assert property ((32'(fch_in1) + 32'(iq_cnt) <= FNR) &&
                               (`FPF.rdata_outstanding_q == FNR'((8'd1 << (32'(fch_in1) + 32'(iq_cnt))) - 8'd1)));
// fifo_ready only requests while the fifo has room for every outstanding
// (or held) response.
Inv_G_FRoom:  assert property (5'(fch_cnt) + 5'($countones(`FPF.rdata_outstanding_q)) +
                               5'(`FPF.valid_req_q) <= 5'(FFD));
Inv_G_FDisc:  assert property ((`FPF.branch_discard_q & ~`FPF.rdata_outstanding_q) == '0);
`ifndef E2E_CFG2
Inv_G_FInD:   assert property (`FPF.instr_rvalid_in |-> fch_word_ok(`FPF.instr_rdata_in, `FPF.instr_err_in,
                                                                 fch_in_addr[31:3]));
Inv_G_FInA:   assert property (fch_pin |-> fch_in_addr[31:3] == fch_tail);
`endif
for (genvar j = 0; j < IQD; j++) begin : g_inv_fbus
  Inv_G_FBusA: assert property (fch_pb[j] |-> iq_addr[j][31:3] ==
                                fch_tail + 29'(fch_pin) + 29'($countones(fch_pb & IQD'((1 << j) - 1))));
end
if (IQD > 1) begin : g_inv_fdp
  // A branch discards every outstanding request, so discarded ones are the
  // oldest.
  Inv_G_FDiscP: assert property (((`FPF.branch_discard_q + 3'd1) & `FPF.branch_discard_q) == '0);
end
// A held request marked for discard was held across a branch, which also
// marked every outstanding request; none is granted before the held one.
Inv_G_FDiscH: assert property (`FPF.valid_req_q && `FPF.discard_req_q |->
                               (`FPF.branch_discard_q == `FPF.rdata_outstanding_q));
// A request is only held if it was made with a free outstanding slot, and
// nothing else is granted while it is held.
Inv_G_FHeldRm: assert property (`FPF.valid_req_q |-> !`FPF.rdata_outstanding_q[FNR-1]);
Inv_G_FHeld:  assert property (`FPF.valid_req_q && !`FPF.discard_req_q |->
                               (`FPF.stored_addr_q[31:3] == fch_nxt) &&
                               (`FPF.fetch_addr_q[31:3] == fch_nxt + 29'd1));
Inv_G_FNext:  assert property (!(`FPF.valid_req_q && !`FPF.discard_req_q) |->
                               `FPF.fetch_addr_q[31:3] == fch_nxt);
for (genvar i = 0; i < FFD; i++) begin : g_inv_fq
  Inv_G_FQD: assert property (`KFF.valid_q[i] |-> fch_word_ok(`KFF.rdata_q[i][63:0], `KFF.err_q[i],
                                                              fch_base + 29'(i)));
end

`ifndef E2E_CFG2
// ALT table (KuduCfg1 only; KuduCfg2 has AltEnable = 0 and no IR s0 buffer):
// a live entry holds the words just below nxt_addr; an IR entry that owns it
// falls through to the first of them.
function automatic logic [31:3] fch_alt_base(int unsigned j);
  return `KFF.gen_alt.alt_table[j].nxt_addr[31:3] -
         29'($countones(`KFF.gen_alt.alt_table[j].valid));
endfunction
for (genvar j = 0; j < 2; j++) begin : g_inv_falt
  Inv_G_FAltThm: assert property (`KFF.alt_status[j] |->
                                  ((`KFF.gen_alt.alt_table[j].valid + 1'b1) & `KFF.gen_alt.alt_table[j].valid) == '0);
  for (genvar k = 0; k < 3; k++) begin : g_k
    Inv_G_FAltD: assert property (`KFF.alt_status[j] && `KFF.gen_alt.alt_table[j].valid[k] |->
                                  fch_word_ok(`KFF.gen_alt.alt_table[j].rdata[k][63:0],
                                              `KFF.gen_alt.alt_table[j].err[k], fch_alt_base(j) + 29'(k)));
  end
end
// Error flags of IR entries are exact except behind an older fetch error:
// with an error in its first word, fetch_fifo64 flags both out_instr0 and
// out_instr1, and later entries are delimited from that word's undefined
// data. An entry with a fetch error always traps at issue and flushes every
// younger entry, so younger entries are never issued and are not checked.
logic [GS0D:0] fch_s0old;  // fch_s0old[i]: an entry older than s0 entry i has a fetch error
logic          fch_ir1old;
assign fch_ir1old   = `KDUT.ir_valid[0] && `KISS.ir0_dec.errs.fetch_err;
assign fch_s0old[0] = fch_ir1old || (`KDUT.ir_valid[1] && `KISS.ir1_dec.errs.fetch_err);
for (genvar i = 0; i < int'(KuduE2eCfg.IrS0Depth); i++) begin : g_inv_fs0
  assign fch_s0old[i+1] = fch_s0old[i] || ((GS0W'(i) < g_s0n) && g_s0e[i].errs.fetch_err);
  Inv_G_FS0D:   assert property (GS0W'(i) < g_s0n && !fch_s0old[i] |-> fch_raw_ok(g_s0e[i]));
  Inv_G_FS0Alt: assert property (GS0W'(i) < g_s0n && g_s0e[i].alt_valid |->
                                 `KFF.alt_status[g_s0e[i].alt_id[0]] &&
                                 (fch_alt_base(g_s0e[i].alt_id[0]) ==
                                  29'((g_s0e[i].pc + (g_s0e[i].is_comp ? 32'd2 : 32'd4)) >> 3)));
end
// An ALT id has at most one in-flight owner (s0 entries, IR0, IR1): an id is
// freed only by cancel/apply/flush of its owner and re-allocated when free.
localparam int FAO = int'(KuduE2eCfg.IrS0Depth) + 2;
for (genvar j = 0; j < 2; j++) begin : g_inv_faltu
  logic [FAO-1:0] own;
  for (genvar i = 0; i < int'(KuduE2eCfg.IrS0Depth); i++) begin : g_o
    assign own[i] = (GS0W'(i) < g_s0n) && g_s0e[i].alt_valid && (g_s0e[i].alt_id[0] == j[0]);
  end
  assign own[FAO-2] = `KDUT.ir_valid[0] && `KISS.ir0_dec.alt_valid && (`KISS.ir0_dec.alt_id[0] == j[0]);
  assign own[FAO-1] = `KDUT.ir_valid[1] && `KISS.ir1_dec.alt_valid && (`KISS.ir1_dec.alt_id[0] == j[0]);
  Inv_G_FAltU: assert property ($countones(own) <= 1);
end
Inv_G_FIr0D:   assert property (`KDUT.ir_valid[0] |-> fch_dec_ok(`KISS.ir0_dec));
Inv_G_FIr1D:   assert property (`KDUT.ir_valid[1] && !fch_ir1old |-> fch_dec_ok(`KISS.ir1_dec));
Inv_G_FIr0Alt: assert property (`KDUT.ir_valid[0] && `KISS.ir0_dec.alt_valid |->
                                `KFF.alt_status[`KISS.ir0_dec.alt_id[0]] &&
                                (fch_alt_base(`KISS.ir0_dec.alt_id[0]) ==
                                 29'((`KISS.ir0_dec.pc + (`KISS.ir0_dec.is_comp ? 32'd2 : 32'd4)) >> 3)));
Inv_G_FIr1Alt: assert property (`KDUT.ir_valid[1] && `KISS.ir1_dec.alt_valid |->
                                `KFF.alt_status[`KISS.ir1_dec.alt_id[0]] &&
                                (fch_alt_base(`KISS.ir1_dec.alt_id[0]) ==
                                 29'((`KISS.ir1_dec.pc + (`KISS.ir1_dec.is_comp ? 32'd2 : 32'd4)) >> 3)));
`else
// KuduCfg2: IR0/IR1 are the only IR entries; their error flags are exact
// except behind an older fetch error (IR1 behind IR0).
logic fch_ir1old;
assign fch_ir1old = `KDUT.ir_valid[0] && `KISS.ir0_dec.errs.fetch_err;
Inv_G_FIr0D:   assert property (`KDUT.ir_valid[0] |-> fch_dec_ok(`KISS.ir0_dec));
Inv_G_FIr1D:   assert property (`KDUT.ir_valid[1] && !fch_ir1old |-> fch_dec_ok(`KISS.ir1_dec));
`endif

`undef KFF
`undef FPF
