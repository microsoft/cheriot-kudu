# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Transparent debug ROM for stress_rand: acknowledge the random debug request
# (any write to 0x8380_0140) and return.  dcsr.ebreaku/prv are toggled
# briefly for coverage and then restored, so dret resumes in the interrupted
# privilege level without single-stepping.
# Entry 0x8400_0000 = halt, 0x8400_0008 = exception in debug mode.

.option norvc
.section .text
.globl _start
_start:
    cspecialw 25, c5        # dscratch0
    j     1f
    j     1f                # debug-mode exception entry
1:
    li    x5, 0x83800140
    csw   x0, 0(c5)
    lui   x5, 1             # dcsr.ebreaku (bit 12)
    csrrs x5, dcsr, x5      # x5 = original dcsr; set ebreaku
    csrrci x0, dcsr, 3      # dcsr.prv = U
    csrw  dcsr, x5          # restore dcsr before dret
    cspecialr c5, 25
    dret
