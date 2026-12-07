// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

import "DPI-C" function byte unsigned sparse_mem_read_data( input int unsigned addr);
import "DPI-C" function byte unsigned sparse_mem_read_tag( input int unsigned addr);
import "DPI-C" function void sparse_mem_write_data( input int unsigned addr, input byte unsigned data);
import "DPI-C" function void sparse_mem_write_tag( input int unsigned addr, input byte unsigned tag);
import "DPI-C" function int sparse_mem_dump( input string filename);

//
// data interface/memory model
//
module data_mem_model import kudu_dv_pkg::*; # (
  parameter bit UnalignedFetch = 1'b0,
  parameter bit UseSparseMem   = 1'b0
) (
  input  logic              clk,
  input  logic              rst_n,

  input  sys_cfg_t          sys_cfg,
  input  logic              instr_err_enable,
  input  logic              data_err_enable,

  input  logic              instr_req,
  input  logic [31:0]       instr_addr,
                            
  output logic              instr_gnt,
  output logic              instr_rvalid,
  output logic [63:0]       instr_rdata,
  output logic              instr_err,
 
  input  logic              data_req,
  input  logic              data_we,
  input  logic [3:0]        data_be,
  input  logic              data_is_cap,
  input  logic [3:0]        data_amo_flag,
  input  logic [31:0]       data_addr,
  input  logic [64:0]       data_wdata,
  input  logic [7:0]        data_flag,

  output logic              data_gnt,
  output logic              data_rvalid,
  output logic [64:0]       data_rdata,
  output logic              data_err,
  output logic              data_sc_fail,
  output mem_cmd_t          data_resp_info,

  input  logic              tsmap_cs,
  input  logic [15:0]       tsmap_addr,
  output logic [31:0]       tsmap_rdata,
 
  input  logic              intr_enable,
  output logic [17:0]       irq,
  input  logic              dbg_req_enable,
  output logic              debug_req,
  output logic              pmode_mmio,
  output logic              uart_stop_sim
);

  function automatic logic [64:0] read_mem_dpi (logic [31:0] address);
    logic [31:0] addr64;
    logic        tag;
    logic [7:0][7:0] bytes;

    addr64 = {address[31:3], 3'b000};

    tag = sparse_mem_read_tag(addr64);
    for (int i = 0; i < 8; i++) bytes[i] = sparse_mem_read_data(addr64+i);

    return {tag, bytes};
  endfunction
 
  function automatic logic write_mem_dpi (logic [31:0] address, logic [64:0] data, logic is_cap, logic [3:0] be);
    logic [31:0] addr64, addr32;
    logic [7:0]  tag;
    logic [7:0][7:0] bytes;

    tag    = data[64];
    bytes  = data[63:0];
    addr64 = {address[31:3], 3'b000};
    addr32 = {address[31:2], 2'b00};

    sparse_mem_write_tag(addr64, tag);

    if (is_cap) begin
      for (int i = 0; i < 8; i++) sparse_mem_write_data(addr64+i, bytes[i]);
    end else begin
      for (int i = 0; i < 4; i++) begin
        if (be[i]) sparse_mem_write_data(addr32+i, bytes[i]);
      end
    end

    return 0;
  endfunction

  // we only support DW=65 now
  localparam int unsigned DW = 65;

  localparam int unsigned DRAM_AW32   = 16; 
  localparam int unsigned DRAM_AW     = DRAM_AW32-1; 

  localparam int unsigned TSRAM_AW    = 10; 
  localparam int unsigned NMMRI       = 128/32;
  localparam int unsigned NMMRO       = 64/32;

  localparam int unsigned DBGROM_AW   = 10; 

  logic          mem_cs;
  logic          mem_is_cap;
  logic [3:0]    mem_amo_flag;
  logic          mem_we;
  logic [3:0]    mem_be;
  logic [29:0]   mem_addr32;
  logic [DW-1:0] mem_wdata;
  logic [DW-1:0] mem_rdata;
  logic          mem_err;
  logic          mem_sc_fail;

  logic [3:0]    err_enable_vec; 
  logic [17:0]   intr_ack, intr_mask;
  logic          debug_req_mmio, debug_ack;

  // simple unified memory system model
  logic [DW-1:0]      dram[0:2**DRAM_AW-1];
  logic [DRAM_AW-1:0] dram_addr;
  logic [DW-1:0]      dram_rdata;
  logic               dram_sel, dram_cs;
  logic               dram_err_schd;

  logic [31:0]         tsram[0:2**TSRAM_AW-1];
  logic [TSRAM_AW-1:0] tsram_p0_addr32;
  logic [31:0]         tsram_p0_rdata;
  logic                tsram_p0_sel, tsram_p0_cs;
  logic                tsram_p0_err_schd;
  logic [TSRAM_AW-1:0] tsram_p1_addr32;

  logic [31:0]         mmreg_rdata;
  logic                mmreg_sel, mmreg_cs;
  logic [7:0]          mmreg_addr32;

  logic                uart_cs0, uart_cs1;
  logic [7:0]          uart_addr32;

  logic [7:0]          mem_flag;

  logic [DW-1:0]        dbgrom[0:2**DBGROM_AW-1];
  logic [DBGROM_AW-1:0] dbgrom_addr;
  logic [DW-1:0]        dbgrom_rdata;
  logic                 dbgrom_sel, dbgrom_cs;


  ////////////////////////////////////////////////////////////////////////////////////////
  //  Data access port
  ////////////////////////////////////////////////////////////////////////////////////////

  mem_obi_if #(
    .DW         (DW),
    .sample_delay (1)
  ) u_data_if (
    .clk_i          (clk),
    .rst_ni         (rst_n),
    .GNT_WMAX       (sys_cfg.data_gnt_wmax),
    .RESP_WMAX      (sys_cfg.data_resp_wmax),
    .data_req       (data_req),
    .data_we        (data_we),
    .data_be        (data_be),
    .data_is_cap    (data_is_cap),
    .data_amo_flag  (data_amo_flag),
    .data_addr      (data_addr),
    .data_wdata     (data_wdata),
    .data_flag      (data_flag),
    .data_gnt       (data_gnt),
    .data_rvalid    (data_rvalid),
    .data_rdata     (data_rdata),
    .data_err       (data_err),
    .data_sc_fail   (data_sc_fail),
    .data_resp_info (data_resp_info),
    .mem_cs         (mem_cs),
    .mem_is_cap     (mem_is_cap),
    .mem_amo_flag   (mem_amo_flag),
    .mem_we         (mem_we),
    .mem_be         (mem_be),
    .mem_flag       (mem_flag),
    .mem_addr32     (mem_addr32),
    .mem_wdata      (mem_wdata),
    .mem_rdata      (mem_rdata),
    .mem_err        (mem_err),
    .mem_sc_fail    (mem_sc_fail)
  );

  if (UseSparseMem) begin : g_data_rw_dpi
    // QQQ let's worry about lr/sc later
    assign mem_err     = 1'b0;
    assign mem_sc_fail = 1'b1;

    assign debug_req_mmio = 1'b0;
    assign pmode_mmio = 1'b0;

    always @(posedge clk, negedge rst_n) begin
      if (~rst_n) begin
        mem_rdata <= '0;
      end else begin
        if (mem_cs & ~mem_we) begin // reads
          logic [64:0] rdata_tmp;
          rdata_tmp = read_mem_dpi({mem_addr32[29:1], 3'b000});
          // $display("---------read_mem_dpi: %x, %x", {mem_addr32[29:1], 3'b000}, rdata_tmp);
          mem_rdata <= mem_is_cap ? rdata_tmp :
                       mem_addr32[0] ? {33'h0, rdata_tmp[63:32]} : 
                       {33'h0, rdata_tmp[31:0]};
        end else if (mem_cs & mem_we) begin // writes
          write_mem_dpi({mem_addr32, 2'b00}, mem_wdata, mem_is_cap, mem_be);
          // $display("=========write_mem_dpi: %x, %x, %x, %x",  {mem_addr32[29:1], 3'b000}, mem_wdata, mem_is_cap, mem_be);
        end
      end
    end

    always @(posedge clk, negedge rst_n) begin
      if (~rst_n) begin
        tsmap_rdata <= 32'h0;
      end else begin
        if (tsmap_cs) begin
          logic [64:0] rdata_tmp;
          logic [31:0] addr_tmp;
          addr_tmp = {tsmap_addr[TSRAM_AW-1:1], 3'b000 } + 32'h8300_0000;
          rdata_tmp = read_mem_dpi(addr_tmp);             
          tsmap_rdata <= tsmap_addr[0] ? rdata_tmp[63:32] : rdata_tmp[31:0];
        end else 
          tsmap_rdata <= 32'h0;
      end
    end

  end else begin : g_data_rw
    //
    // memory signals (sampled @posedge clk)
    //
    logic dram_sel_q, tsram_p0_sel_q, mmreg_sel_q, dbgrom_sel_q;
    logic dram_word_sel;
    logic dbgrom_word_sel;
    logic mem_req_isr;
    logic dram_lr_status_q;
    logic mem_sel_err, mem_single_err;

    int unsigned cfg_data_err_addr;
    logic        cfg_data_err_addr_valid;

    assign mem_req_isr  = mem_cs & ({mem_addr32[29:10], 12'h0} == 32'h8000_0000) ;

    assign mem_rdata = dram_sel_q ? dram_rdata : (tsram_p0_sel_q ? {33'h0, tsram_p0_rdata} : 
                                                 (mmreg_sel_q ? {33'h0, mmreg_rdata} : 
                                                 (dbgrom_sel_q ? {1'h0, dbgrom_rdata} : 
                                                 65'h0)));

    assign mem_sc_fail = dram_sel ? ~dram_lr_status_q : 1'b0;

    // mem_err is in the mem_cs
    assign mem_err = mem_sel_err || mem_single_err || 
                     (~mem_req_isr & dram_sel & dram_err_schd) || (tsram_p0_sel & tsram_p0_err_schd);

    assign mem_sel_err = mem_cs & (~dram_sel & ~tsram_p0_sel & ~uart_cs0 & ~uart_cs1 & ~mmreg_sel);


    assign cfg_data_err_addr_valid = sys_cfg.data_err_addr[32];
    assign cfg_data_err_addr       = sys_cfg.data_err_addr[31:0];
    assign mem_single_err          = cfg_data_err_addr_valid & mem_cs &
                                     ({mem_addr32, 2'b00} == cfg_data_err_addr);

    always @(posedge clk, negedge rst_n) begin
      if (~rst_n) begin
        dram_sel_q        <= 1'b0;
        tsram_p0_sel_q    <= 1'b0;
        mmreg_sel_q       <= 1'b0;
        dbgrom_sel_q      <= 1'b0;
        dram_lr_status_q  <= 1'b0;
      end else begin
        dram_sel_q        <= dram_sel;
        tsram_p0_sel_q    <= tsram_p0_sel;
        mmreg_sel_q       <= mmreg_sel;  
        dbgrom_sel_q      <= dbgrom_sel;

        if (dram_cs & ~mem_we & mem_amo_flag[0])
          dram_lr_status_q <= 1'b1;
        else if (dram_cs & mem_we)
          dram_lr_status_q <= 1'b0;

      end
    end

    //
    // DRAM (data RAM)
    // starting at 0x8000_0000
    //
    // don't generate memory access if
    //   - responds with an error, or
    //   - accesses from stkz is supposed to be ignored.
    assign dram_addr   = mem_addr32[DRAM_AW:1]; 
    assign dram_sel    = mem_cs & mem_addr32[29] & (mem_addr32[28:DRAM_AW32+1] == 0);   
    assign dram_cs     = dram_sel & ~mem_err;   

    assign dram_word_sel = mem_addr32[0];

    always @(posedge clk) begin
      if (dram_cs && mem_we && mem_is_cap) begin
        dram[dram_addr] <= mem_wdata;
      end else if (dram_cs && mem_we && (~mem_amo_flag[1] | dram_lr_status_q) && dram_word_sel) begin
        if(mem_be[0])
          dram[dram_addr][39:32]  <= mem_wdata[7:0];
        if(mem_be[1])
          dram[dram_addr][47:40] <= mem_wdata[15:8];
        if(mem_be[2])
          dram[dram_addr][55:48] <= mem_wdata[23:16];
        if(mem_be[3])
          dram[dram_addr][63:56] <= mem_wdata[31:24];
      end else if (dram_cs && mem_we && (~mem_amo_flag[1] | dram_lr_status_q)) begin
        if(mem_be[0])
          dram[dram_addr][7:0]  <= mem_wdata[7:0];
        if(mem_be[1])
          dram[dram_addr][15:8] <= mem_wdata[15:8];
        if(mem_be[2])
          dram[dram_addr][23:16] <= mem_wdata[23:16];
        if(mem_be[3])
          dram[dram_addr][31:24] <= mem_wdata[31:24];
      end
       
        // CPU should always take care of driving the tag bit
      if (dram_cs && mem_we) dram[dram_addr][64]  <= mem_wdata[64];

      if (dram_cs && ~mem_we && mem_is_cap)
        dram_rdata <= dram[dram_addr];  
      else if (dram_cs && ~mem_we && dram_word_sel)
        dram_rdata <= {33'h0, dram[dram_addr][63:32]};  
      else if (dram_cs && ~mem_we)
        dram_rdata <= {33'h0, dram[dram_addr][31:0]};  

    end

    always @(negedge clk, negedge rst_n) begin
      if (~rst_n) begin
        dram_err_schd    <= 1'b0;
      end else begin
        if (~(data_err_enable & err_enable_vec[1]))
          dram_err_schd <= 1'b0;
        else if (dram_sel)
          dram_err_schd <= (sys_cfg.data_err_rate == 0) ? 1'b0 : 
                           ($urandom()%(2**(8-sys_cfg.data_err_rate))==0);

      end
    end 

    //
    // TSRAM (dual port RAM)
    //
    // starting at 0x8300_0000 byte address 
    assign tsram_p0_addr32 = mem_addr32[TSRAM_AW-1:0];
    assign tsram_p0_sel    = mem_cs && (mem_addr32[29:22] == 8'h83) && 
                             (mem_addr32[21] == 0) && (mem_addr32[20:DRAM_AW+2] == 0);
    assign tsram_p0_cs     = tsram_p0_sel & ~mem_err;

    assign tsram_p1_addr32 = tsmap_addr[TSRAM_AW-1:0];

    always @(posedge clk, negedge rst_n) begin
      int i;
      if (~rst_n) begin
        for (i=0; i<2**TSRAM_AW; i++) tsram[i] = 32'h0; // initialize tsram to match sail
      end else begin
        if (tsram_p0_cs && mem_we) begin
          // p0 read/write
          if(mem_be[0])
            tsram[tsram_p0_addr32][7:0]  <= mem_wdata[7:0];
          if(mem_be[1])
            tsram[tsram_p0_addr32][15:8] <= mem_wdata[15:8];
          if(mem_be[2])
            tsram[tsram_p0_addr32][23:16] <= mem_wdata[23:16];
          if(mem_be[3])
            tsram[tsram_p0_addr32][31:24] <= mem_wdata[31:24];
        end else if (tsram_p0_cs)
          tsram_p0_rdata <= tsram[tsram_p0_addr32];  

          // p1 readonly
        if (tsmap_cs)
          tsmap_rdata <= tsram[tsram_p1_addr32];
        else 
          tsmap_rdata <= 32'h0;
      end
    end

    always @(negedge clk, negedge rst_n) begin
      if (~rst_n) begin
        tsram_p0_err_schd <= 1'b0;
      end else begin
        if (~data_err_enable)
          tsram_p0_err_schd <= 1'b0;
        else if (tsram_p0_sel)
          tsram_p0_err_schd <= (sys_cfg.data_err_rate == 0) ? 1'b0 : 
                               ($urandom()%(2**(8-sys_cfg.data_err_rate))==0);
      end
    end 
   
    //
    // MMREG (memory-mapped registers)
    //
    // 0x8380_0000: scratch register 0,1
    // 0x8380_0100: TB error_enable, Intr_ack
    // 0x8380_0140: Debug ROM communication registers
    // 
    //
    logic [64:0] tbre_ctrl_vec;
    logic        tbre_stat, tbre_stat_q;
    logic [7:0]  tbre_flag;
    logic        tbre_done;
    logic [30:0] tbre_epoch;
    logic [7:0]  mmreg_addr32_q;
    logic        tbre_err;
    logic [31:0] scratch_reg0, scratch_reg1;
    logic [7:0]  dbg_req_cnt, dbg_ack_cnt;
    logic [31:0] dcsr_r, dcsr_w;
    logic        tmatch_ctrl0, tmatch_ctrl1;
    logic [31:0] tmatch_val0, tmatch_val1;
    logic        pre_pmode;

    // starting at 0x8380_0000 byte address 
    assign mmreg_addr32 = mem_addr32[7:0];
    assign mmreg_sel    = mem_cs && (mem_addr32[29:22] == 8'h83) && 
                          (mem_addr32[21] == 1) && (mem_addr32[20:8] == 0);
    assign mmreg_cs     = mmreg_sel;

    always_comb begin
      case (mmreg_addr32_q[7:0])
        8'h00: mmreg_rdata = scratch_reg0;  
        8'h01: mmreg_rdata = scratch_reg1;  
        8'h50: mmreg_rdata = {dbg_req_cnt, dbg_ack_cnt, 16'h0};
        8'h51: mmreg_rdata = dcsr_r;       // test read, debug rom write
        8'h52: mmreg_rdata = dcsr_w;       // test write, debug rom read
        8'h53: mmreg_rdata = {29'h0, tmatch_ctrl0, 2'b00};
        8'h54: mmreg_rdata = {29'h0, tmatch_ctrl1, 2'b00};
        8'h55: mmreg_rdata = tmatch_val0;
        8'h56: mmreg_rdata = tmatch_val1;
        8'h60: mmreg_rdata = {31'h0, pmode_mmio};
        default: mmreg_rdata = 32'hdead_beef; 
      endcase
    end
    
    always @(posedge clk, negedge rst_n) begin
      if (~rst_n) begin
        mmreg_addr32_q    <= 0;
        intr_ack          <= 18'h0;
        intr_mask         <= {18{1'b1}};
        debug_req_mmio    <= 1'b0;
        err_enable_vec    <= 4'h0;
        scratch_reg0      <= 32'h0; 
        scratch_reg1      <= 32'h0;
        dbg_req_cnt       <= 8'h0; 
        dbg_ack_cnt       <= 8'h0; 
        dcsr_r            <= 32'h0;
        dcsr_w            <= 32'h0;
        tmatch_ctrl0      <= 1'b0;
        tmatch_ctrl1      <= 1'b0;
        tmatch_val0       <= 32'h0;
        tmatch_val1       <= 32'h0;
        pmode_mmio        <= 1'b0;
        pre_pmode         <= 1'b0;
      end
      else begin
        mmreg_addr32_q <= mmreg_addr32;

        if (tbre_done) tbre_epoch <= tbre_epoch + 1;

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h00))  // 0x8380_0000
          scratch_reg0 <= mem_wdata[31:0];
        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h01))  // 0x8380_0004
          scratch_reg1 <= mem_wdata[31:0];

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h40))  // 0x8380_0100
          err_enable_vec <= mem_wdata[3:0];

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h41))  // 0x8380_0104
          intr_ack <= mem_wdata[17:0];
        else
          intr_ack <= 18'h0;

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h42))  // 0x8380_0108
          intr_mask <= mem_wdata[17:0];

        // debug related registers
        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h50))  begin // 0x8380_0140
          debug_req_mmio  <= mem_wdata[0];
          debug_ack       <= 1'b1;
          dbg_req_cnt     <= dbg_req_cnt + {7'h0, mem_wdata[0]};
          dbg_ack_cnt     <= dbg_ack_cnt + {7'h0, ~mem_wdata[0]};
        end else begin
          debug_ack       <= 1'b0;
        end

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h51))  // 0x8380_0144
          dcsr_r  <= mem_wdata;

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h52))  // 0x8380_0148
          dcsr_w  <= mem_wdata;

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h53))  // 0x8380_014c
          tmatch_ctrl0  <= mem_wdata[2];

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h54))  // 0x8380_0150
          tmatch_ctrl1  <= mem_wdata[2];

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h55))  // 0x8380_0154
          tmatch_val0  <= mem_wdata;

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h56))  // 0x8380_0158
          tmatch_val1  <= mem_wdata;

        if (mmreg_cs && mem_we && (mmreg_addr32 == 'h60))  // 0x8380_0180
          pre_pmode    <= mem_wdata[0];

        // delay pmode_mmmio to make sure it's one cycle behind rvalid
        // otherwise pmode might switch in the 2nd check phase of the store operation
        pmode_mmio <= pre_pmode;

      end
    end // always

  end  // g_data_rw (no dpi)
 
  //
  // 0x8380_0200: UART (also aliased to 0x1000_0000)
  //
  assign uart_addr32 = mem_addr32[7:0];
  assign uart_cs0    = mem_cs && (mem_addr32[29:22] == 8'h83) && (mem_addr32[21:8] == 14'h2000);
  assign uart_cs1    = mem_cs && (mem_addr32[29:22] == 8'h10) && (mem_addr32[21:8] == 14'h0000);

`ifdef RISCV_TEST_SUITE
  localparam bit RiscvTestSuiteDefault = 1'b1;
`else
  localparam bit RiscvTestSuiteDefault = 1'b0;
`endif

  logic tohost_cs0, tohost_cs1;
  assign tohost_cs0   = mem_cs && (mem_addr32[29:0] == 30'h2000_2000);
  assign tohost_cs1   = mem_cs && (mem_addr32[29:0] == 30'h2000_2001);

  // tohost print out pass/fail message
  //   - pass:  0x01 to cs0,  followed by 0x0 to cs1 
  //   - fail:  any value not 0x01 to cs0, followed by 0x0 to cs1 
  initial begin
    uart_stop_sim = 1'b0;
    @(posedge rst_n);

    if (RiscvTestSuiteDefault || $test$plusargs("RISCV_TEST_SUITE")) begin
      while (1) begin
        @(posedge clk);
        if (tohost_cs0 && (mem_wdata == 32'h1)) begin
          while (~tohost_cs1) @(posedge clk);
          if (tohost_cs1 && (mem_wdata == 32'h0)) begin
            $display("RISCV Test passed :)");
            uart_stop_sim = 1'b1;
            repeat (100) @(posedge clk);
          end
        end else if (tohost_cs0) begin
          while (~tohost_cs1) @(posedge clk);
          if (tohost_cs1 && (mem_wdata == 32'h0)) begin
            $display("RISCV Test failed :(");
            uart_stop_sim = 1'b1;
            repeat(100) @(posedge clk);
          end
        end
      end
    end else begin
      // UART printout
      while (1) begin
        @(posedge clk);
        if ((uart_cs0 && mem_we && (uart_addr32 == 'h80)) ||
            (uart_cs1 && mem_we && (uart_addr32 == 'h00)))
          if (mem_wdata[7])
            uart_stop_sim = 1'b1;
          else
            $write("%c", mem_wdata[7:0]);
      end
    end
  end

  //
  // Debug ROM
  // starting at 0x8400_0000
  //
  assign dbgrom_addr   = mem_addr32[DRAM_AW:1]; 
  assign dbgrom_sel    = mem_cs & (mem_addr32[29:24] == 6'h21) && (mem_addr32[23:DRAM_AW32+1] == 0);   
  assign dbgrom_cs     = dbgrom_sel & ~mem_err;   

  assign dbgrom_word_sel = mem_addr32[0];

  always @(posedge clk) begin
    if (dbgrom_cs && ~mem_we && mem_is_cap)
      dbgrom_rdata <= dbgrom[dbgrom_addr];  
    else if (dbgrom_cs && ~mem_we && dbgrom_word_sel)
      dbgrom_rdata <= {33'h0, dbgrom[dbgrom_addr][63:32]};  
    else if (dbgrom_cs && ~mem_we)
      dbgrom_rdata <= {33'h0, dbgrom[dbgrom_addr][31:0]};  
  end

  ////////////////////////////////////////////////////////////////////////////////////////
  //  Instruction fetch port
  ////////////////////////////////////////////////////////////////////////////////////////
  logic          instr_mem_cs;
  logic [29:0]   instr_mem_addr32;
  logic [63:0]   instr_mem_rdata;
  logic          instr_mem_err;

  mem_obi_if #(
    .DW         (64),
    .sample_delay (2)
  ) u_instr_if (
    .clk_i          (clk),
    .rst_ni         (rst_n),
    .GNT_WMAX       (sys_cfg.instr_gnt_wmax),
    .RESP_WMAX      (sys_cfg.instr_resp_wmax),
    .data_req       (instr_req),
    .data_we        (1'b0),
    .data_be        (4'hf),
    .data_is_cap    (1'b0),
    .data_amo_flag  (4'h0),
    .data_addr      (instr_addr),
    .data_wdata     (64'h0),
    .data_flag      (8'h0),
    .data_gnt       (instr_gnt),
    .data_rvalid    (instr_rvalid),
    .data_rdata     (instr_rdata),
    .data_err       (instr_err),
    .data_sc_fail   (),
    .data_resp_info (),
    .mem_cs         (instr_mem_cs),
    .mem_is_cap     (),
    .mem_amo_flag   (),
    .mem_we         (),
    .mem_be         (),
    .mem_flag       (),
    .mem_addr32     (instr_mem_addr32),
    .mem_wdata      (),
    .mem_rdata      (instr_mem_rdata),
    .mem_err        (instr_mem_err),
    .mem_sc_fail    (1'b0)
  );


  if (UseSparseMem) begin : g_instr_rd_dpi
    // DII sim uses a sparse memory model spanns the entire address range, thus address decoding needed
    always @(posedge clk, negedge rst_n) begin
      if (~rst_n) begin
        instr_mem_rdata <= 0;
      end else begin
        instr_mem_rdata <= read_mem_dpi({instr_mem_addr32, 2'b00});
      end
    end

    assign instr_mem_err = 1'b0;

  end else begin : g_instr_rd

    logic instr_dram_sel, instr_dbgrom_sel;
    logic instr_dram_sel_q, instr_dbgrom_sel_q;

    logic [63:0] instr_dram_rdata, instr_dbgrom_rdata;

    logic [DRAM_AW-1:0]   instr_dram_addr; 
    logic [DBGROM_AW-1:0] instr_dbgrom_addr;

    logic instr_req_isr, instr_err_schd;

    assign instr_mem_rdata = instr_dram_sel_q ? instr_dram_rdata : 
                             instr_dbgrom_sel_q ? instr_dbgrom_rdata : 64'h0;

    // +sys_cfg.instr_err_addr=<hex>: return a bus error for fetches of that 64-bit word
    int unsigned cfg_instr_err_addr;
    logic        cfg_instr_err_addr_valid;

    assign cfg_instr_err_addr_valid = sys_cfg.instr_err_addr[32];
    assign cfg_instr_err_addr       = sys_cfg.instr_err_addr[31:0];
    assign instr_single_err         = cfg_instr_err_addr_valid & instr_mem_cs &
                                      ({instr_mem_addr32, 2'b00} == cfg_instr_err_addr);

    assign instr_req_isr = instr_mem_cs & ({instr_mem_addr32[29:10], 12'h0} == 32'h8000_0000) ;
    assign instr_mem_err = instr_mem_cs & ((~instr_dram_sel & ~instr_dbgrom_sel)  | instr_single_err |
                                           (instr_dram_sel & ~instr_req_isr &instr_err_schd));

    assign instr_dram_sel    = instr_mem_cs & instr_mem_addr32[29] & (instr_mem_addr32[28:DRAM_AW32+1] == 0);   
    assign instr_dram_addr   = instr_mem_addr32[DRAM_AW-1:1];

    assign instr_dbgrom_addr = instr_mem_addr32[DRAM_AW:1]; 
    assign instr_dbgrom_sel  = instr_mem_cs & (instr_mem_addr32[29:24] == 6'h21) && (instr_mem_addr32[23:DRAM_AW32+1] == 0);   
   
    always @(posedge clk, negedge rst_n) begin
      if (~rst_n) begin
        instr_dram_sel_q     <= 1'b0;
        instr_dbgrom_sel_q   <= 1'b0;
      end else begin
        instr_dram_sel_q     <= instr_dram_sel;
        instr_dbgrom_sel_q   <= instr_dbgrom_sel;

      end
    end 

    always @(posedge clk, negedge rst_n) begin
      if (~rst_n) begin
        instr_dram_rdata   <= 0;
        instr_dbgrom_rdata <= 0;
      end else begin
        if (instr_dram_sel & (~instr_mem_addr32[0] | ~UnalignedFetch)) 
          instr_dram_rdata <= dram[instr_dram_addr];
        else if  (instr_dram_sel & instr_mem_addr32[0])
          instr_dram_rdata <= {dram[instr_dram_addr+1][31:0], dram[instr_dram_addr][63:32]};

        if (instr_dbgrom_sel  & (~instr_mem_addr32[0] | ~UnalignedFetch))
          instr_dbgrom_rdata <= dbgrom[instr_dbgrom_addr];  
        else if  (instr_dbgrom_sel & instr_mem_addr32[0])
          instr_dbgrom_rdata <= {dbgrom[instr_dbgrom_addr+1][31:0], dbgrom[instr_dbgrom_addr][63:32]};
        
      end
    end

    always @(negedge clk, negedge rst_n) begin
      if (~rst_n) begin
        instr_err_schd    <= 1'b0;
      end else begin
        if (~(instr_err_enable & err_enable_vec[0]))
          instr_err_schd <= 1'b0;
        else if (instr_dram_sel)
          instr_err_schd <= (sys_cfg.instr_err_rate == 0) ? 1'b0 : 
                           ($urandom()%(2**(8-sys_cfg.instr_err_rate))==0);
      end
    end 

  end   // g_instr_rd

  //
  // Interrupt generation
  // 

  logic [17:0] intr_vec;
  logic        debug_req_rand;
  logic        irq_state;

  // drive the DUT from a clocked process so stimulus changes only in the NBA region of a clock
  // edge (Verilator lets same-edge flops see NBAs/assignments made by @(posedge clk) coroutines)
  logic [17:0] intr_vec_q;
  logic        debug_req_rand_q;

  always_ff @(posedge clk, negedge rst_n) begin
    if (~rst_n) begin
      intr_vec_q       <= 18'h0;
      debug_req_rand_q <= 1'b0;
    end else begin
      intr_vec_q       <= intr_vec;
      debug_req_rand_q <= debug_req_rand;
    end
  end

  assign irq = {18{intr_enable}} & intr_vec_q;

  initial begin
    int nwait;
    logic [31:0] rand1, rand2;

    intr_vec = 18'h0;
    irq_state = 1'b0;

    @(posedge rst_n);
    repeat (100) @(posedge clk);

    // irq state machine
    while (1) begin
      case (irq_state)
        0: begin       
          rand1 = $urandom();
          rand2 = $urandom();
          if (intr_enable && (sys_cfg.intr_rate != 0)) begin
            nwait = ((rand1 % (2** (7- sys_cfg.intr_rate))) + 1) * 10;   // wait at least 10 clk cycles
            repeat (nwait) @(posedge clk);
            intr_vec = ~intr_mask & rand2[17:0]; 
            if (intr_vec != 0) irq_state = 1;
          end else begin
            @(posedge clk);
          end
        end
        default: begin    // 
          intr_vec &= ~intr_ack;
          @(posedge clk);
          if (intr_vec == 0) irq_state = 0;
        end
      endcase
    end   
  end

  //
  // Debug request generaton
  //
  logic dbg_state;

  assign debug_req = debug_req_mmio | (dbg_req_enable & debug_req_rand_q);

  initial begin
    int nwait;
    logic [31:0] rand1, rand2;

    debug_req_rand = 1'b0;
    dbg_state = 1'b0;
    @(posedge rst_n);
    repeat (100) @(posedge clk);

    // irq state machine
    while (1) begin
      case (dbg_state)
        0: begin       
          rand1 = $urandom();
          rand2 = $urandom();
          if (dbg_req_enable && (sys_cfg.dbg_req_rate != 0)) begin
            nwait = ((rand1 % (2** (7- sys_cfg.dbg_req_rate))) + 1) * 10;   // wait at least 10 clk cycles
            repeat (nwait) @(posedge clk);
            debug_req_rand = rand2[0]; 
            if (debug_req_rand != 0) dbg_state = 1;
          end else begin
            @(posedge clk);
          end
        end
        default: begin    // 
          if (debug_ack) begin
            debug_req_rand = 1'b0;
            dbg_state      = 1'b0;
          end
          @(posedge clk);
        end
      endcase
    end   
  end

endmodule
