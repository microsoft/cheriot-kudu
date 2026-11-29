# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Debug ROM for umode32.S (legacy RV32, +PMODE=0); see umode_dbgrom.S.  When
# halted from U-mode it runs ebreak, ecall, wfi and mret inside debug mode,
# sequenced by a flag word in the zero padding of the test image.
# Entry 0x8400_0000 = halt, 0x8400_0008 = exception in debug mode.

.equ FLAG, 0x80000040

.option norvc
.section .text
.globl _start
_start:
    csrw  dscratch0, x5
    j     1f
    j     _start                # debug-mode exception entry
1:  csrw  dscratch1, x6
    li    x5, 0x83800140
    sw    x0, 0(x5)             # acknowledge
    li    x5, FLAG
    lw    x6, 0(x5)
    bnez  x6, 2f
    csrr  x6, dcsr
    andi  x6, x6, 3
    bnez  x6, done              # not halted from U-mode
    li    x6, 1
    sw    x6, 0(x5)
    csrr  x5, dscratch0
    csrr  x6, dscratch1
    ebreak                      # -> halt entry, state 1
2:  addi  x6, x6, -1
    bnez  x6, 3f
    li    x6, 2
    sw    x6, 0(x5)
    csrr  x5, dscratch0
    csrr  x6, dscratch1
    ecall                       # -> exception entry, state 2
3:  sw    x0, 0(x5)
    wfi
    csrr  x6, mstatus
    sw    x6, 4(x5)
    li    x6, 0x1800
    csrs  mstatus, x6           # MPP = M
    auipc x6, 0
    addi  x6, x6, 16
    csrw  mepc, x6
    mret                        # -> next instruction, still in debug mode
    lw    x6, 4(x5)
    csrw  mstatus, x6
done:
    csrr  x5, dscratch0
    csrr  x6, dscratch1
    dret
