# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# n4_jalsentry: JAL link sentry IE/ID seal types swapped (cheri_alu.sv). Caught by bmc12.
# step (was gateStep.sh; run only for BMC escapees)
set cfg(step,re) {\.g_inv_aiss[01]\[26\]\.g_c\.Inv_H_AluIss_C$}
