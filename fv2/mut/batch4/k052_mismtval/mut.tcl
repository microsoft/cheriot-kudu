# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# k052_mismtval: KUDU-052 analogue: misaligned 2nd-half addr_last latches the 1st word's address.
set act "($L.ls_fsm_cs == 2) && $L.data_rvalid_i && $L.data_gnt_i && !$L.data_err_i && !$L.pmp_err_q"
set pre {\.(Cmt_Trap|Special_Post_Mcause|Special_Post_Mtval|Special_State_Mtval|Special_TrapExec|Inv_F_LsuCause|Inv_F_CurAddr|Inv_F_LsqAddr|Inv_F_CurCause|Inv_F_LsqCause|Inv_F_RespTrap|Mem_GoTrap|Mem_TrapRead)$}
