// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Wrapper around the generated Sail spec (sail_ibexspec) for Kudu.
// Adapted from cheriot-ibex dv/formal/spec/spec_api.sv (lowRISC contributors /
// University of Oxford, Apache-2.0). Differences from the Ibex version:
//  - The spec is built from CHERIoT-Platform cheriot-sail dii-read-from-file
//    with lowRISC's FV changes ported (e2e_tools/upstream_spec, branch
//    kudu-fv). It has no NMI/mstack; trap_o is the model's spec_trap flag.
//  - int_err_o also covers the model's spec_internal_error and
//    spec_not_implemented flags (upstream internal_error/not_implemented
//    paths, which the port turns into flags). spec_mtcc_unrecoverable is not
//    an error: software can install a tagged, executable MTCC whose address is
//    out of bounds (CSpecialRW does not check bounds), and after a fetch fault
//    the spec takes the trap as defined, like lowRISC cd5f3d3. It is exported
//    as mtcc_unrec_o and checked against Kudu's cheri_fatal_err_o.
//  - No PMP regions (Kudu PMPEnable = 0): pmpcfg/pmpaddr inputs are 0.
//  - The ReadRAM/WriteRAM meta invokes are exported (capability accesses).

typedef struct packed {
  logic       mie;
  logic       mpie;
  logic       tw;
  logic       mprv;
  logic [1:0] mpp;
} kudu_mstatus_t;

module kudu_spec_api (
  input  t_MainMode     main_mode,

  input  t_Capability   regs_i[31:1],

  output logic          wx_en_o,
  output t_Capability   wx_o,
  output logic [4:0]    wx_addr_o,

  input  logic [31:0]   nextpc_i,
  input  logic [31:0]   pc_i,
  output logic [31:0]   pc_o,

  input  logic [31:0]   misa_i,
  input  logic [31:0]   mip_i,

  input  logic [31:0]   mvendor_id_i,
  input  logic [31:0]   march_id_i,
  input  logic [31:0]   mimp_id_i,
  input  logic [31:0]   mhart_id_i,
  input  logic [31:0]   mconfigptr_i,

  input  logic [31:0]   mseccfg_i,
  output logic [31:0]   mseccfg_o,

  input  logic [31:0]   mie_i,
  output logic [31:0]   mie_o,
  input  t_Privilege    priv_i,
  output t_Privilege    priv_o,
  input  kudu_mstatus_t mstatus_i,
  output kudu_mstatus_t mstatus_o,
  input  logic [31:0]   mcause_i,
  output logic [31:0]   mcause_o,
  input  logic [63:0]   mcycle_i,
  output logic [63:0]   mcycle_o,
  input  logic [31:0]   mtval_i,
  output logic [31:0]   mtval_o,
  input  t_Capability   mtvec_i,
  output t_Capability   mtvec_o,
  input  logic [31:0]   mscratch_i,
  output logic [31:0]   mscratch_o,
  input  t_Capability   mepc_i,
  output t_Capability   mepc_o,
  input  logic [31:0]   mshwmb_i,
  output logic [31:0]   mshwmb_o,
  input  logic [31:0]   mshwm_i,
  output logic [31:0]   mshwm_o,
  input  logic [31:0]   mcounteren_i,
  output logic [31:0]   mcounteren_o,
  input  t_Capability   pcc_i,
  output t_Capability   pcc_o,
  input  t_Capability   mscratchc_i,
  output t_Capability   mscratchc_o,
  input  t_Capability   mtdc_i,
  output t_Capability   mtdc_o,

  input  logic [31:0]   insn_bits,
  output logic          int_err_o,
  output logic          trap_o,
  output logic          mtcc_unrec_o,

  output logic          mem_read_o,
  output logic          mem_read_snd_gran_o,
  output logic [31:0]   mem_read_fst_addr_o,
  output logic [31:0]   mem_read_snd_addr_o,
  input  logic [31:0]   mem_read_fst_rdata_i,
  input  logic [31:0]   mem_read_snd_rdata_i,
  input  logic          mem_read_tag_i,
  output logic          mem_read_cap_o,

  output logic          mem_revoke_en_o,
  output logic [31:0]   mem_revoke_granule_o,
  input  logic          mem_revoke_i,

  // SC.W: the reservation check (match_reservation, kudu-fv A port). The
  // outcome is an input: Kudu's memory holds the reservation.
  output logic          mem_sc_o,
  output logic [31:0]   mem_sc_addr_o,
  input  logic          mem_sc_ok_i,

  // Instruction-bus access faults (kudu-fv fetch_bus_err, E2E_IERR builds
  // only): the bus error of the parcel at PC (lo) and at PC + 2 (hi). altFetch
  // always queries PC first and PC + 2 second, so invoke slot 0 is lo and
  // slot 1 is hi.
  input  logic          fetch_err_lo_i,
  input  logic          fetch_err_hi_i,

  // Data-bus access faults (kudu-fv data_rd_err/data_wr_err, E2E_DERR builds
  // only): the bus error of each word access, invoke slot 0 = first word,
  // slot 1 = second word (call order; an AMO reads with rd slot 0 and writes
  // with wr slot 0). *_err_o: the word was accessed and faulted (0 without
  // E2E_DERR).
  input  logic [1:0]    data_rd_err_i,
  input  logic [1:0]    data_wr_err_i,
  output logic [1:0]    data_rd_err_o,
  output logic [1:0]    data_wr_err_o,

  output logic          mem_write_o,
  output logic          mem_write_snd_gran_o,
  output logic [31:0]   mem_write_fst_addr_o,
  output logic [31:0]   mem_write_snd_addr_o,
  output logic [31:0]   mem_write_fst_wdata_o,
  output logic [31:0]   mem_write_snd_wdata_o,
  output logic [3:0]    mem_write_fst_be_o,
  output logic [3:0]    mem_write_snd_be_o,
  output logic          mem_write_tag_o,
  output logic          mem_write_cap_o
);

bit          wC_sail_invoke[0:0];
logic [63:0] wC_sail_invoke_arg_0[0:0];
t_Capability wC_sail_invoke_arg_1[0:0];
bit          wX_sail_invoke[0:0];
logic [63:0] wX_sail_invoke_arg_0[0:0];
logic [31:0] wX_sail_invoke_arg_1[0:0];
assign wx_en_o   = wX_sail_invoke[0] | wC_sail_invoke[0];
assign wx_addr_o = wX_sail_invoke[0] ? wX_sail_invoke_arg_0[0][4:0] : wC_sail_invoke_arg_0[0][4:0];
assign wx_o      = wX_sail_invoke[0] ? dataCap(wX_sail_invoke_arg_1[0]) :
                                       encodeDecodePermsOf(wC_sail_invoke_arg_1[0]);

bit          write_ram_sail_invoke[1:0];
logic [31:0] write_ram_sail_invoke_arg_1[1:0];
logic [31:0] write_ram_sail_invoke_arg_2[1:0];
logic [3:0]  write_ram_sail_invoke_arg_3[1:0];
assign mem_write_o           = write_ram_sail_invoke[0];
assign mem_write_snd_gran_o  = write_ram_sail_invoke[1];
assign mem_write_fst_addr_o  = write_ram_sail_invoke_arg_1[0];
assign mem_write_snd_addr_o  = write_ram_sail_invoke_arg_1[1];
assign mem_write_fst_wdata_o = write_ram_sail_invoke_arg_2[0];
assign mem_write_snd_wdata_o = write_ram_sail_invoke_arg_2[1];
assign mem_write_fst_be_o    = write_ram_sail_invoke_arg_3[0];
assign mem_write_snd_be_o    = write_ram_sail_invoke_arg_3[1];

bit          read_ram_sail_invoke[1:0];
logic [31:0] read_ram_sail_invoke_ret[1:0];
logic [31:0] read_ram_sail_invoke_arg_1[1:0];
assign mem_read_o          = read_ram_sail_invoke[0];
assign mem_read_snd_gran_o = read_ram_sail_invoke[1];
assign mem_read_fst_addr_o = read_ram_sail_invoke_arg_1[0];
assign mem_read_snd_addr_o = read_ram_sail_invoke_arg_1[1];
assign read_ram_sail_invoke_ret[0] = mem_read_fst_rdata_i;
assign read_ram_sail_invoke_ret[1] = mem_read_snd_rdata_i;

bit          mem_read_cap_revoked_sail_invoke[0:0];
bit          mem_read_cap_revoked_sail_invoke_ret[0:0];
logic [31:0] mem_read_cap_revoked_sail_invoke_arg_0[0:0];
assign mem_revoke_en_o      = mem_read_cap_revoked_sail_invoke[0];
assign mem_revoke_granule_o = mem_read_cap_revoked_sail_invoke_arg_0[0];
assign mem_read_cap_revoked_sail_invoke_ret[0] = mem_revoke_i;

bit          match_reservation_sail_invoke[0:0];
bit          match_reservation_sail_invoke_ret[0:0];
logic [31:0] match_reservation_sail_invoke_arg_0[0:0];
assign mem_sc_o      = match_reservation_sail_invoke[0];
assign mem_sc_addr_o = match_reservation_sail_invoke_arg_0[0];
assign match_reservation_sail_invoke_ret[0] = mem_sc_ok_i;

`ifdef E2E_IERR
bit          fetch_bus_err_sail_invoke[1:0];
bit          fetch_bus_err_sail_invoke_ret[1:0];
logic [31:0] fetch_bus_err_sail_invoke_arg_0[1:0];
assign fetch_bus_err_sail_invoke_ret[0] = fetch_err_lo_i;
assign fetch_bus_err_sail_invoke_ret[1] = fetch_err_hi_i;
`endif

`ifdef E2E_DERR
bit          data_rd_err_sail_invoke[1:0];
bit          data_rd_err_sail_invoke_ret[1:0];
logic [31:0] data_rd_err_sail_invoke_arg_0[1:0];
bit          data_wr_err_sail_invoke[1:0];
bit          data_wr_err_sail_invoke_ret[1:0];
logic [31:0] data_wr_err_sail_invoke_arg_0[1:0];
for (genvar k = 0; k < 2; k++) begin : g_derr
  assign data_rd_err_sail_invoke_ret[k] = data_rd_err_i[k];
  assign data_wr_err_sail_invoke_ret[k] = data_wr_err_i[k];
  assign data_rd_err_o[k] = data_rd_err_sail_invoke[k] && data_rd_err_i[k];
  assign data_wr_err_o[k] = data_wr_err_sail_invoke[k] && data_wr_err_i[k];
end
`else
assign data_rd_err_o = '0;
assign data_wr_err_o = '0;
`endif

bit __WriteRAM_Meta_sail_invoke[0:0];
bit __WriteRAM_Meta_sail_invoke_arg_2[0:0];
logic [127:0] __WriteRAM_Meta_sail_invoke_arg_1[0:0];
assign mem_write_tag_o = __WriteRAM_Meta_sail_invoke_arg_2[0];
// Every Sail store writes tag metadata (integer stores clear it), so only an
// 8-byte (capability-sized) metadata write marks a capability store.
assign mem_write_cap_o = __WriteRAM_Meta_sail_invoke[0] && (__WriteRAM_Meta_sail_invoke_arg_1[0] == 128'd8);
bit __ReadRAM_Meta_sail_invoke[0:0];
bit __ReadRAM_Meta_sail_invoke_ret[0:0];
logic [127:0] __ReadRAM_Meta_sail_invoke_arg_1[0:0];
assign __ReadRAM_Meta_sail_invoke_ret[0] = mem_read_tag_i;
// Every Sail load reads tag metadata (checked_mem_read), so only an 8-byte
// (capability-sized) read marks a capability load.
assign mem_read_cap_o = __ReadRAM_Meta_sail_invoke[0] && (__ReadRAM_Meta_sail_invoke_arg_1[0] == 128'd8);

t_MainResult main_result;

t_Mstatus mstatus_out;
assign mstatus_o.mie  = mstatus_out.bits[3];
assign mstatus_o.mpie = mstatus_out.bits[7];
assign mstatus_o.tw   = mstatus_out.bits[21];
assign mstatus_o.mprv = mstatus_out.bits[17];
assign mstatus_o.mpp  = mstatus_out.bits[12:11];

t_Mcause mcause_out;
assign mcause_o = mcause_out.bits;

t_Minterrupts mie_out;
assign mie_o = mie_out.bits;

t_Counteren mcounteren_out;
assign mcounteren_o = mcounteren_out.bits;

// No PMP regions; the stub's sail_sys_pmp_count returns 0.
t_Pmpcfg_ent pmpcfg_n_in[63:0];
logic [31:0] pmpaddr_n_in[63:0];
t_Pmpcfg_ent pmpcfg_n_out[63:0];
logic [31:0] pmpaddr_n_out[63:0];
for (genvar i = 0; i < 64; i++) begin : g_pmp_zero
  assign pmpcfg_n_in[i]  = '{bits: 0};
  assign pmpaddr_n_in[i] = 0;
end

t_Mseccfg_ent mseccfg_out;
assign mseccfg_o = mseccfg_out.bits;

bit          spec_trap_out;
bit          spec_internal_error_out;
bit          spec_not_implemented_out;
bit          spec_mtcc_unrecoverable_out;
assign trap_o = spec_trap_out;
assign mtcc_unrec_o = spec_mtcc_unrecoverable_out;

sail_ibexspec spec_i (
    .cur_inst_in(insn_bits),
    .cur_inst_out(),
    .cur_privilege_in(priv_i),
    .cur_privilege_out(priv_o),
    .instbits_in(insn_bits),
    .instbits_out(),
    .marchid_in(march_id_i),
    .marchid_out(),
    .mcause_in('{bits: mcause_i}),
    .mcause_out,
    .mcounteren_in('{bits: mcounteren_i}),
    .mcounteren_out,
    .mcountinhibit_in(),
    .mcountinhibit_out(),
    .mcycle_in(mcycle_i),
    .mcycle_out(mcycle_o),
    .medeleg_in('{bits: 32'h0}),
    .medeleg_out(),
    .menvcfg_in('{bits: 32'h0}),
    .menvcfg_out(),
    .MEPCC_in(mepc_i),
    .MEPCC_out(mepc_o),
    .mhartid_in(mhart_id_i),
    .mhartid_out(),
    .mideleg_in(),
    .mideleg_out(),
    .mie_in('{bits: mie_i}),
    .mie_out,
    .mimpid_in(mimp_id_i),
    .mimpid_out(),
    .minstret_in(),
    .minstret_out(),
    .minstret_increment_in(),
    .minstret_increment_out(),
    .mip_in('{bits: mip_i}),
    .mip_out(),
    .spec_trap_in(1'b0),
    .spec_trap_out,
    .spec_mtcc_unrecoverable_in(1'b0),
    .spec_mtcc_unrecoverable_out,
    .spec_internal_error_in(1'b0),
    .spec_internal_error_out,
    .spec_not_implemented_in(1'b0),
    .spec_not_implemented_out,
    .misa_in('{bits: misa_i}),
    .misa_out(),
    .mscratch_in(mscratch_i),
    .mscratch_out(mscratch_o),
    .MScratchC_in(mscratchc_i),
    .MScratchC_out(mscratchc_o),
    .MTDC_in(mtdc_i),
    .MTDC_out(mtdc_o),
    .mstatus_in('{bits:
        (32'(mstatus_i.mie)  << 3) |
        (32'(mstatus_i.mpie) << 7) |
        (32'(mstatus_i.tw)   << 21) |
        (32'(mstatus_i.mprv) << 17) |
        (32'(mstatus_i.mpp)  << 11)
    }),
    .mstatus_out,
    .mstatush_in('{bits: 32'b0}),
    .mstatush_out(),
    .mtval_in(mtval_i),
    .mtval_out(mtval_o),
    .MTCC_in(mtvec_i),
    .MTCC_out(mtvec_o),
    .MSHWMB_in(mshwmb_i),
    .MSHWMB_out(mshwmb_o),
    .MSHWM_in(mshwm_i),
    .MSHWM_out(mshwm_o),
    .mvendorid_in(mvendor_id_i),
    .mvendorid_out(),
    .nextPC_in(nextpc_i),
    .nextPC_out(pc_o),
    .nextPCC_in(pcc_i),
    .nextPCC_out(pcc_o),
    .PC_in(pc_i),
    .PC_out(),
    .PCC_in(pcc_i),
    .PCC_out(),
    .mseccfg_in('{bits: mseccfg_i}),
    .mseccfg_out,
    .mseccfgh_in(32'h0),
    .mseccfgh_out(),
    .pmpaddr_n_in,
    .pmpaddr_n_out,
    .pmpcfg_n_in,
    .pmpcfg_n_out,
    .scause_in(),
    .scause_out(),
    .scounteren_in(),
    .scounteren_out(),
    .sedeleg_in(),
    .sedeleg_out(),
    .senvcfg_in(),
    .senvcfg_out(),
    .sepc_in(),
    .sepc_out(),
    .sideleg_in(),
    .sideleg_out(),
    .sscratch_in(),
    .sscratch_out(),
    .stval_in(),
    .stval_out(),
    .stvec_in(),
    .stvec_out(),
    .tselect_in(),
    .tselect_out(),
    .x1_in(regs_i[1]),
    .x1_out(),
    .x2_in(regs_i[2]),
    .x2_out(),
    .x3_in(regs_i[3]),
    .x3_out(),
    .x4_in(regs_i[4]),
    .x4_out(),
    .x5_in(regs_i[5]),
    .x5_out(),
    .x6_in(regs_i[6]),
    .x6_out(),
    .x7_in(regs_i[7]),
    .x7_out(),
    .x8_in(regs_i[8]),
    .x8_out(),
    .x9_in(regs_i[9]),
    .x9_out(),
    .x10_in(regs_i[10]),
    .x10_out(),
    .x11_in(regs_i[11]),
    .x11_out(),
    .x12_in(regs_i[12]),
    .x12_out(),
    .x13_in(regs_i[13]),
    .x13_out(),
    .x14_in(regs_i[14]),
    .x14_out(),
    .x15_in(regs_i[15]),
    .x15_out(),
    .x16_in(regs_i[16]),
    .x16_out(),
    .x17_in(regs_i[17]),
    .x17_out(),
    .x18_in(regs_i[18]),
    .x18_out(),
    .x19_in(regs_i[19]),
    .x19_out(),
    .x20_in(regs_i[20]),
    .x20_out(),
    .x21_in(regs_i[21]),
    .x21_out(),
    .x22_in(regs_i[22]),
    .x22_out(),
    .x23_in(regs_i[23]),
    .x23_out(),
    .x24_in(regs_i[24]),
    .x24_out(),
    .x25_in(regs_i[25]),
    .x25_out(),
    .x26_in(regs_i[26]),
    .x26_out(),
    .x27_in(regs_i[27]),
    .x27_out(),
    .x28_in(regs_i[28]),
    .x28_out(),
    .x29_in(regs_i[29]),
    .x29_out(),
    .x30_in(regs_i[30]),
    .x30_out(),
    .x31_in(regs_i[31]),
    .x31_out(),

    .wX_sail_invoke,
    .wX_sail_invoke_ret(),
    .wX_sail_invoke_arg_0,
    .wX_sail_invoke_arg_1,

    .wC_sail_invoke,
    .wC_sail_invoke_ret(),
    .wC_sail_invoke_arg_0,
    .wC_sail_invoke_arg_1,

    .write_ram_sail_invoke,
    .write_ram_sail_invoke_ret(),
    .write_ram_sail_invoke_arg_0(),
    .write_ram_sail_invoke_arg_1,
    .write_ram_sail_invoke_arg_2,
    .write_ram_sail_invoke_arg_3,

    .read_ram_sail_invoke,
    .read_ram_sail_invoke_ret,
    .read_ram_sail_invoke_arg_0(),
    .read_ram_sail_invoke_arg_1,

    .mem_read_cap_revoked_sail_invoke,
    .mem_read_cap_revoked_sail_invoke_ret,
    .mem_read_cap_revoked_sail_invoke_arg_0,

    .match_reservation_sail_invoke,
    .match_reservation_sail_invoke_ret,
    .match_reservation_sail_invoke_arg_0,
`ifdef E2E_IERR
    .fetch_bus_err_sail_invoke,
    .fetch_bus_err_sail_invoke_ret,
    .fetch_bus_err_sail_invoke_arg_0,
`endif
`ifdef E2E_DERR
    .data_rd_err_sail_invoke,
    .data_rd_err_sail_invoke_ret,
    .data_rd_err_sail_invoke_arg_0,
    .data_wr_err_sail_invoke,
    .data_wr_err_sail_invoke_ret,
    .data_wr_err_sail_invoke_arg_0,
`endif

    .__ReadRAM_Meta_sail_invoke,
    .__ReadRAM_Meta_sail_invoke_ret,
    .__ReadRAM_Meta_sail_invoke_arg_0(),
    .__ReadRAM_Meta_sail_invoke_arg_1,
    .__WriteRAM_Meta_sail_invoke,
    .__WriteRAM_Meta_sail_invoke_ret(),
    .__WriteRAM_Meta_sail_invoke_arg_0(),
    .__WriteRAM_Meta_sail_invoke_arg_1,
    .__WriteRAM_Meta_sail_invoke_arg_2,

    .main_result(main_result),
    .insn_bits(insn_bits),
    .mode(main_mode)
);

assign int_err_o = spec_i.sail_reached_unreachable |
                   spec_i.sail_have_exception |
                   (main_result != MAINRES_OK) |
                   spec_internal_error_out |
                   spec_not_implemented_out;

endmodule
