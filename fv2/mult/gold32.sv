// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
module mulwrap (
  input  logic signed [32:0] a,
  input  logic signed [32:0] b,
  output logic signed [65:0] product
);
  assign product = $signed(66'(a) * {34'b0, b[31:0]});
endmodule
