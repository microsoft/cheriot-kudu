// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// Pipelined (plStageNum=5, as in multdiv32) Wallace product == $past(a*b).
// A_Comb is the combinational equivalence proven by Conformal LEC (mullec).
module mulpipe (
  input logic clk_i, rst_ni, en_i,
  input logic signed [32:0] a, b
);
  logic signed [65:0] p5, p0;
  signed_mult_33x33_wallace #(.plStageNum(5)) u5 (.clk_i, .rst_ni, .en_i, .a, .b, .product(p5));
  signed_mult_33x33_wallace #(.plStageNum(0)) u0 (.clk_i, .rst_ni, .en_i(1'b1), .a, .b, .product(p0));
  default clocking @(posedge clk_i); endclocking
  A_Comb:    assume property (p0 == 66'(a) * 66'(b));
  P_Pipe:    assert property ($past(rst_ni) && $past(en_i) |-> p5 == $past(p0));
  P_MulProd: assert property ($past(rst_ni) && $past(en_i) |-> p5 == $past(66'(a) * 66'(b)));
  P_Hold:    assert property ($past(rst_ni) && !$past(en_i) |-> $stable(p5));
endmodule
