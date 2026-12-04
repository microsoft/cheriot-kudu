// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// The narrowed execute_MUL product equals the original 256-bit one whenever
// both operands are sign/zero extensions of 32-bit values (as execute_MUL builds them).
module mulnarrow (input logic clk_i, rst_ni, input logic [127:0] x, y);
  logic [127:0] orig, narrow;
  assign orig   = {unsigned'(256'(signed'({x}))) * unsigned'(256'(signed'({y})))}[127:0];
  assign narrow = unsigned'(128'(66'(signed'(x[32:0])) * 66'(signed'(y[32:0]))));
  default clocking @(posedge clk_i); endclocking
  A_x: assume property (x == unsigned'(128'(signed'(x[32:0]))));
  A_y: assume property (y == unsigned'(128'(signed'(y[32:0]))));
  P_eq:   assert property (orig == narrow);
  P_eq64: assert property (orig[63:0] == narrow[63:0]);
endmodule
