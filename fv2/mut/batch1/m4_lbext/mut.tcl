# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# m4_lbext: LB zero-extends (load_store_unit.sv). Caught by bmc12.
# step (was gateS2.sh; not needed, BMC caught it)
set cfg(step,re) {\.(Inv_H_LsWbData|Cmt_Wr|Reg_Cont[01]_Rs[12]|Inv_F_LsqDec|Inv_F_CurDec|Inv_E_LsqDec)$}
