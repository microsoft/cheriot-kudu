# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# m7_fwd: rf_raddr_match[i][1] (forwarding match of the second read port) forced to 0 (issuer.sv). Caught by bmc12.
# step (was gateS2.sh; not needed, BMC caught it)
set cfg(step,re) {\.(Reg_Cont[01]_Rs[12]|Inv_H_IssueRd[01]|Inv_H_RegPend|Inv_H_MulFwd|Inv_A_FwdWF|Inv_A_FwdUniq|Cmt_Wr)$}
