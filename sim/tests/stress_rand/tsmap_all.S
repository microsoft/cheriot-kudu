# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Directed test for the revocation-map read path: reload a capability whose
# base maps to tsmap word 0x8300_0040 (bit 0) while that word holds a few,
# many and all 32 bits set.  Ends with a UART write of 0x80 (pass) or 0xf4.

.option norvc
.section .text.init,"ax"
.globl _start
_start:
    cspecialr c6, mtdc            # memory root
    lui   x11, 0x80010
    csetaddr c8, c6, x11          # scratch storage at 0x8001_0000
    lui   x11, 0x80001
    csetaddr c11, c6, x11
    csetboundsimm c11, c11, 0x800 # base 0x8000_1000 -> tsmap word 0x10, bit 0
    csc   c11, 32(c8)
    lui   x12, 0x83000
    csetaddr c13, c6, x12         # revocation map base

    li    x12, 0x00000006         # few bits, bit 0 clear: tag kept
    csw   x12, 64(c13)
    clc   c9, 32(c8)
    cgettag x14, c9
    beqz  x14, fail
    li    x12, 0x00fffff0         # many bits, bit 0 clear: tag kept
    csw   x12, 64(c13)
    clc   c9, 32(c8)
    cgettag x14, c9
    beqz  x14, fail
    li    x12, -1                 # all bits: revoked
    csw   x12, 64(c13)
    clc   c9, 32(c8)
    cgettag x14, c9
    bnez  x14, fail
    clc   c9, 32(c8)              # back-to-back revoked reloads
    clc   c10, 32(c8)
    cgettag x14, c10
    bnez  x14, fail
    csw   x0, 64(c13)             # unrevoke
    clc   c9, 32(c8)
    cgettag x14, c9
    beqz  x14, fail
    li    x15, 0x80
    j     done
fail:
    li    x15, 0xf4
done:
    li    x12, 0x83800200
    csetaddr c13, c6, x12
    csw   x15, 0(c13)
1:  j     1b
