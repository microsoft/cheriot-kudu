# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Debug ROM for umode.S (CHERIoT).  Acknowledges the debug request.  When the
# core was halted from U-mode it also runs ebreak, ecall, wfi and mret inside
# debug mode, driven by a flag word at FLAG: ebreak re-enters at the halt
# address, ecall at the exception address, wfi is a nop in debug mode and mret
# jumps to mepcc with MPP = M.  None of them update dpc/dcsr; mstatus is
# saved and restored around mret (mepcc is dead while in U-mode).  c5/c6 are
# restored before each re-entry so the entry saves stay valid.
# Entry 0x8400_0000 = halt, 0x8400_0008 = exception in debug mode.

.equ FLAG, 0x80000040          # zero padding of the umode image, so it is never X

.option norvc
.section .text
.globl _start
_start:
    cspecialw 25, c5            # dscratchc0
    j     1f
    j     _start                # debug-mode exception entry
1:  cspecialw 26, c6            # dscratchc1
    li    x5, 0x83800140
    csw   x0, 0(c5)             # acknowledge
    li    x5, FLAG
    clw   x6, 0(c5)
    bnez  x6, 2f
    csrr  x6, dcsr
    andi  x6, x6, 3
    bnez  x6, done              # not halted from U-mode
    li    x6, 1
    csw   x6, 0(c5)
    cspecialr c5, 25
    cspecialr c6, 26
    ebreak                      # -> halt entry, state 1
2:  addi  x6, x6, -1
    bnez  x6, 3f
    li    x6, 2
    csw   x6, 0(c5)
    cspecialr c5, 25
    cspecialr c6, 26
    ecall                       # -> exception entry, state 2
3:  csw   x0, 0(c5)
    wfi
    csrr  x6, mstatus
    csw   x6, 4(c5)
    li    x6, 0x1800
    csrs  mstatus, x6           # MPP = M
    auipcc c6, 0
    cincoffset c6, c6, 16
    cspecialw mepcc, c6
    mret                        # -> next instruction, still in debug mode
    clw   x6, 4(c5)
    csrw  mstatus, x6
done:
    cspecialr c5, 25
    cspecialr c6, 26
    dret
