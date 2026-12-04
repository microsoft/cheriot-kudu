# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# m6_mret: MRET sets mie = 1 instead of mpie (cs_registers.sv). BMC escapee.
# step (was gateS2.sh): no cex (CSR_Post_* check CSR instructions only)
set cfg(step,re) {\.(CSR_Post_Mstatus|CSR_Post_Mie|CSR_Post_Priv|Inv_B_PastMie|Inv_E_Mie|Inv_E_WmieFsm|Special_Post_Pcc|Special_State_Pcc|PC_Cont[01])$}
# step3 (was gateS3.sh): no cex
set cfg(step3,re) {\.(CSR_Post_Mstatus|CSR_Post_Mie|Inv_B_PastMie|Inv_E_Mie|Inv_E_WmieFsm|CSR_Post_Priv|PC_Cont[01])$}
# step4 (was gateS4.sh + steprun4.tcl): caught Special_Post_Mstatus
set cfg(step4,re) {\.(Special_Post_Mstatus|Special_State_Mstatus|Special_Post_Priv|Special_Post_Mie)$}
