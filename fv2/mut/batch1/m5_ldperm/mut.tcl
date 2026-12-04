# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# m5_ldperm: load-permission fault removed (cheri_pkg.sv). BMC escapee.
# step (was gateS.sh / goS.sh 1): 10 cex at length 3
set cfg(step,re) {\.(Mem_TrapRead|Mem_GoTrap|Cmt_Trap|Cmt_NoWr|CSR_Post_Mcause|CSR_Post_Mtval|Inv_F_LsqTrap|Inv_F_LsqCause|Inv_F_CurTrap|Inv_F_CurCause|Inv_F_LsuCause|Inv_F_RespTrap)$}
