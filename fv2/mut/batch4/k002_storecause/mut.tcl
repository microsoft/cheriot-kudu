# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# k002_storecause: KUDU-002 reversed: store data-bus error reported as load access fault.
set act "!$L.lschk_err_final.any_fault && $L.data_or_pmp_err && !($L.lsu_req_info_q.is_load && ($L.lsu_req_info_q.amo_flag\[3:2\] == 2'b00))"
set pre {\.(Cmt_Trap|Special_Post_Mcause|Special_State_Mcause|Special_Post_Mtval|Special_TrapExec|Inv_F_LsuCause|Inv_F_CurCause|Inv_F_LsqCause|Inv_F_RespTrap|Mem_GoTrap|Mem_TrapRead)$}
