# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# n3_cunsealgl: CUnseal GL taken from cs1 only (cheri_alu.sv). Caught by bmc12.
# step (was gateStep.sh; run only for BMC escapees)
set cfg(step,re) {\.g_inv_aisx[01]\[5\]\.Inv_H_AluIss_X$}
