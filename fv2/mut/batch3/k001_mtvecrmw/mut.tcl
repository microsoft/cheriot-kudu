# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# k001_mtvecrmw: KUDU-001 reversed: mtvec/mepc CSRS/CSRC write uses the raw operand.
set act "($CS.rv32_mtvec_wr || $CS.rv32_mepc_wr || $CS.rv32_depc_wr || $CS.cheri_mtcc_wr || $CS.cheri_mepcc_wr || $CS.cheri_depcc_wr) && ($CS.csr_wdata32 != $CS.csr_wdata_i\[31:0\])"
set pre {\.(CSR_Post_Mtvec|CSR_Post_Mepc|Special_Post_Mtvec|Special_Post_Mepc|Special_State_Mtvec|Special_State_Mepc)$}
