# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# m8_candperm: CAndPerm keeps cs1 perms (cheri_alu.sv). Caught by bmc12.
# step (was gateS2.sh; not needed, BMC caught it)
set cfg(step,re) {\.(Reg_Cont[01]_Rs[12]|Cmt_Wr|Inv_A_AluCap[01]|Inv_A_AluWbWF[01]|Inv_B_RegWF)$}
