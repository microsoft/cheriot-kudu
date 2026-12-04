# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# n2_csealse: CSeal ignores cs2's SE permission (cheri_alu.sv). BMC escapee.
# step (was gateStep.sh; run only for BMC escapees)
set cfg(step,re) {\.g_inv_aisx[01]\[4\]\.Inv_H_AluIss_X$}
