// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
module mulwrap (
  input  logic signed [32:0] a,
  input  logic signed [32:0] b,
  output logic signed [65:0] product
);
  logic [65:0] a_ext;
  assign a_ext = {{33{a[32]}}, a};
  always_comb begin
    logic [65:0] s;
    s = '0;
    for (int i = 0; i < 32; i++) s = s + (b[i] ? (a_ext << i) : 66'd0);
    product = $signed(s);
  end
endmodule
