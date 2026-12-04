# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# k034_umodepriv: KUDU-034 reversed: MRET (and WFI with mstatus.TW) outside M-mode no longer raise an illegal-instruction trap.
set act "$I.ir_valid_i\[0\] && ($I.priv_mode_i != 2'b11) && ($I.ir0_dec.sysctl.mret || ($I.ir0_dec.sysctl.wfi && $I.csr_mstatus_tw_i))"
set pre {\.(Special_[A-Za-z_]+|Exc_[A-Za-z]+|PC_[A-Za-z0-9]+|Cmt_Trap|Local_[A-Za-z0-9]+|Inv_F_Priv|Inv_A_Priv|Inv_B_PastPriv)$}
# deep (was tmpl_k034b.tcl part (a), runE_k034b): caught Special_Post_Mcause
set cfg(deep,re) {\.(Special_TrapSysctl|Special_Post_Mcause|Special_Post_Priv|Special_Post_Mtval|Exc_HandlerPC|Cmt_Trap)$}
set cfg(deep,limit) 20m
# deep1 (was tmpl_k034deep.tcl, runE_deep1): no result (4 undetermined, killed)
set cfg(deep1,re) {\.(Special_State_Priv|Cmt_Trap|Special_State_Mcause|Special_State_Mstatus|PC_Cont0|Exc_HandlerPC)$}
set cfg(deep1,limit) 40m
# bmc2 (was tmpl_k034c.tcl, runG): Special_TrapSysctl 12, Special_Post_Mcause 13
set cfg(bmc2,re) {\.(Special_TrapSysctl|Special_Post_Mcause)$}
set cfg(bmc2,len) 40
set cfg(bmc2,limit) 120m
