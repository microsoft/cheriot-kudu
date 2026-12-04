# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# n1_basebound: cheri_pkg base violation uses <= instead of <. BMC escapee.
# step (was gateStep.sh; run only for BMC escapees)
set cfg(step,re) {\.(g_cmt\[[01]\]\.Cmt_Trap|Mem_GoTrap|Inv_F_CurTrap|Inv_F_RespTrap|g_inv_lsqf\[0\]\.Inv_F_LsqTrap)$}
