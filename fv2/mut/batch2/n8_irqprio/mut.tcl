# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# n8_irqprio: external interrupt loses priority to software (issuer.sv). BMC escapee.
# step (was gateStep.sh; run only for BMC escapees)
set cfg(step,re) {\.(Special_Post_Mcause|Exc_HandlerPC|Special_TrapIrq)$}
