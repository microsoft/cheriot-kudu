# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# n7_irqmie: interrupts taken regardless of mstatus.MIE (issuer.sv). BMC escapee.
# step (was gateStep.sh; run only for BMC escapees)
set cfg(step,re) {\.(Special_TrapIrq|Special_Post_Mstatus|Special_Post_Mcause|Exc_HandlerPC)$}
