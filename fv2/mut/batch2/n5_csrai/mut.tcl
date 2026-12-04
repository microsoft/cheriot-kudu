# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# n5_csrai: C.SRAI expands with funct7 bit 30 cleared, i.e. as SRLI (compressed_decoder.sv). Caught by bmc12.
# step (was gateStep.sh; run only for BMC escapees)
set cfg(step,re) {\.g_inv_aiss[01]\[(5|27)\]\.g_c\.Inv_H_AluIss_C$}
