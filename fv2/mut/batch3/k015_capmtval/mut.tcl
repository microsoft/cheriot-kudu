# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# k015_capmtval: KUDU-015 reversed: LSU mtval for a cap/AMO fault is addr_last_q.
set act "$L.lschk_err_final.any_fault && $L.ls_err_cause\[5\] && ($L.lsu_req_info_q.is_cap || (|$L.lsu_req_info_q.amo_flag)) && ($L.addr_last_q != $L.lsu_req_info_q.addr)"
set pre {\.(Inv_F_LsuCause|Inv_F_CurCause|Inv_F_LsqCause|Inv_F_RespTrap|Mem_GoTrap|Cmt_Trap|Special_Post_Mtval|Special_State_Mtval)$}
# bmc2 (was tmpl_k015b.tcl, runF)
set cfg(bmc2,re) {\.(Special_Post_Mtval|Special_State_Mtval|Special_Post_Mcause|Cmt_Trap)$}
set cfg(bmc2,len) 30
set cfg(bmc2,limit) 120m
