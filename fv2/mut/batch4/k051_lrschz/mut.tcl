# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# k051_lrschz: KUDU-051 reversed: OPCODE_AMO dropped from rs_cheri (ir_decoder.sv), so LR/SC/AMO are not held behind a pending revocation tag clear of their source register.
set act "$I.cheri_pmode && (($I.ir_valid_i\[0\] && ($I.ir0_dec.insn\[6:0\] == 7'h2f) && (|(($I.ir0_reg_rd_req | $I.ir0_reg_wr_req) & $I.ir0_cheri_trsv_st))) || ($I.ir_valid_i\[1\] && ($I.ir1_dec.insn\[6:0\] == 7'h2f) && (|(($I.ir1_reg_rd_req | $I.ir1_reg_wr_req) & $I.ir1_cheri_trsv_st))))"
set pre {\.(Cmt_Wr|Cmt_NoWr|Cmt_Trap|Mem_[A-Za-z0-9]+|Reg_Cont[01]_Rs[12]|Special_TrapExec|Special_Post_Mcause|Special_Post_Mtval)$}
