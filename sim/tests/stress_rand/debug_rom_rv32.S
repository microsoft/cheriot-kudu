# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Transparent debug ROM for stress_rand in legacy mode (+PMODE=0): acknowledge
# the random debug request (any write to 0x8380_0140) and return.  dcsr.ebreaku
# and dcsr.prv are toggled briefly for coverage and restored before dret.
# Entry 0x8400_0000 = halt, 0x8400_0008 = exception in debug mode.

.option norvc
.section .text
.globl _start
_start:
    csrw  dscratch0, x5
    j     1f
    j     1f                # debug-mode exception entry
1:
    li    x5, 0x83800140
    sw    x0, 0(x5)
    lui   x5, 1             # dcsr.ebreaku (bit 12)
    csrrs x5, dcsr, x5      # x5 = original dcsr; set ebreaku
    csrrci x0, dcsr, 3      # dcsr.prv = U
    csrw  dcsr, x5          # restore dcsr before dret
    csrr  x5, dscratch0
    dret
