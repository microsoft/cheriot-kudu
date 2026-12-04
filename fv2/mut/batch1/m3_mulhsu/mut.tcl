# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# m3_mulhsu: MULHSU decoded signed x signed (mult_pipeline.sv). BMC escapee.
# step (was gateS2.sh): caught MulIss_C[3], MulEx2Data with the real multiplier
set cfg(step,re) {\.(g_inv_miss\[(1|2|3|4)\]\.Inv_H_MulIss_C|Inv_H_MulData|Inv_H_MulEx2Data|Cmt_Wr|Reg_Cont[01]_Rs[12])$}
# step3 (was gateS3.sh + steprun3.tcl): s2mull recipe, product cut by stopat
# (Env_MulLemma active): caught MulIss_C[3]
set cfg(step3,re) {\.(g_inv_miss\[(1|2|3|4)\]\.Inv_H_MulIss_C)$}
set cfg(step3,stopat) dut.mult_pipeline_i.genblk3.multdiv32_i.gen_no_dw_mult.mult33_i.product
