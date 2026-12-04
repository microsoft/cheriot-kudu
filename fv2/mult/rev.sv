// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
module mulwrap (
  input  logic signed [32:0] a,
  input  logic signed [32:0] b,
  output logic signed [65:0] product
);
  signed_mult_33x33_wallace #(.plStageNum(0)) u (
    .clk_i(1'b0), .rst_ni(1'b1), .en_i(1'b1), .a, .b, .product);
endmodule
