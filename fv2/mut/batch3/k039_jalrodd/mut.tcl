# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# k039_jalrodd: KUDU-039 reversed: JALR target bit 0 not cleared.
set act "$I.ir0_nxt_pc_q\[0\]"
set pre {\.(Inv_G_EvenNxt|Inv_G_NxtPc|Inv_G_Ir0Pc|Inv_G_PcNone[A-Za-z0-9]+|Special_Post_Mepc|Special_State_Mepc|Exc_[A-Za-z]+|PC_[A-Za-z0-9]+)$}
