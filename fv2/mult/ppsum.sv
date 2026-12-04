// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// Verbatim RTL partial-product generation (multdiv32.sv lines 64-90), summed.
module mulwrap (
  input  logic signed [32:0] a,
  input  logic signed [32:0] b,
  output logic signed [65:0] product
);
  localparam int W = 66;
  logic [W-1:0] a_ext;
  assign a_ext = {{33{a[32]}}, a};
  logic [W-1:0] partial_product [0:32];
  for (genvar i = 0; i < 32; i++) begin : gen_pp
    assign partial_product[i] = b[i] ? (a_ext << i) : '0;
  end
  logic [W-1:0] sign_partial_product;
  assign sign_partial_product = a_ext << 32;
  assign partial_product[32] = b[32] ? (~sign_partial_product + {{W-1{1'b0}}, 1'b1}) : '0;
  always_comb begin
    logic [W-1:0] s;
    s = '0;
    for (int i = 0; i < 33; i++) s = s + partial_product[i];
    product = $signed(s);
  end
endmodule
