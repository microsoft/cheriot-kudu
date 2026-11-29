# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Directed U-mode test (CHERIoT, +PMODE=1).  Runs a loop of trapping events in
# U-mode, first with mstatus.MIE=0 and then with MIE=1: wfi (TW=0), ecall,
# ebreak, two illegal instructions, mret and dret (mode errors), cjalr through
# an untagged capability, a load through an untagged capability, a load bus
# error and a fetch bus error.  Then dret in M-mode with MIE off and on.
# Run with +DATA_ERR_ADDR=80004000 +INSTR_ERR_ADDR=<ferr> +INTR_RATE=<n>
# (+DBG_REQ_RATE=<n> +DBGROM=umode_dbgrom).  wfi needs an interrupt to wake.
# Prints the trap histogram (mcause 1 2 3 5 8 1c, irq) and ends.

.equ SAVE,   0x80003000         # 256 bytes: 0/8 handler saves, 16 MMIO cap, 32 irq count, 64+4*cause histogram
.equ DERR,   0x80004000         # +DATA_ERR_ADDR
.equ MMIO,   0x83800000
.equ MAGIC,  0x600dc0de
.equ ROUNDS, 100
.equ SPIN,   60

.option norvc
.section .text.init,"ax"
.globl _start
_start:
    cspecialr c5, mtdc
    li    x7, SAVE
    csetaddr c7, c5, x7
    li    x9, 256
    csetbounds c7, c7, x9
    li    x10, 0
1:  cincoffset c6, c7, x10
    csw   x0, 0(c6)
    addi  x10, x10, 4
    li    x6, 256
    bne   x10, x6, 1b
    li    x9, MMIO
    csetaddr c9, c5, x9
    csc   c9, 16(c7)
    cspecialw mscratchc, c7
.Ltv:
    auipcc c6, %cheri_compartment_pccrel_hi(handler)
    cincoffset c6, c6, %cheri_compartment_pccrel_lo(.Ltv)
    cspecialw mtcc, c6
    csw   x0, 0x108(c9)         # unmask all interrupt lines
    li    x7, -1
    csrw  mie, x7
    li    x7, DERR
    csetaddr c12, c5, x7
    li    x7, 64
    csetbounds c12, c12, x7
    ccleartag c13, c12
    li    x8, 0                 # phase: 0 = U with MIE off, 1 = U with MIE on

phase_start:
    li    x7, 0x1880            # MPP = U, MPIE = 0
    csrc  mstatus, x7
    beqz  x8, 1f
    li    x7, 0x80
    csrs  mstatus, x7
1:
.Lue:
    auipcc c7, %cheri_compartment_pccrel_hi(uloop)
    cincoffset c7, c7, %cheri_compartment_pccrel_lo(.Lue)
    cspecialw mepcc, c7
    li    x9, ROUNDS
    li    x15, 0                # not MAGIC
    mret

phase_done:                     # from the handler, M-mode, MIE = 0
    addi  x8, x8, 1
    li    x7, 2
    blt   x8, x7, phase_start
    dret                        # mode error in M-mode, MIE off
    csrsi mstatus, 8
    dret                        # mode error in M-mode, MIE on
    li    x14, 200
1:  addi  x14, x14, -1
    bnez  x14, 1b
    csrci mstatus, 8

    cspecialr c7, mscratchc
    clc   c9, 16(c7)
    cincoffset c9, c9, 0x200    # UART
    li    x13, 'H'
    csb   x13, 0(c9)
    li    x13, ':'
    csb   x13, 0(c9)
    li    x10, 1
    cjal  c1, phex
    li    x10, 2
    cjal  c1, phex
    li    x10, 3
    cjal  c1, phex
    li    x10, 5
    cjal  c1, phex
    li    x10, 8
    cjal  c1, phex
    li    x10, 28
    cjal  c1, phex
    clw   x12, 32(c7)
    cjal  c1, puthex
    li    x13, 10
    csb   x13, 0(c9)
    li    x13, 0xff
    csb   x13, 0(c9)
.Lhang: j .Lhang

phex:                           # print histogram[x10]
    slli  x10, x10, 2
    cincoffset c10, c7, x10
    clw   x12, 64(c10)
puthex:                         # print ' ' + x12 in hex; clobbers x10, x11, x13
    li    x13, ' '
    csb   x13, 0(c9)
    li    x11, 8
1:  srli  x13, x12, 28
    slli  x12, x12, 4
    li    x10, 10
    blt   x13, x10, 2f
    addi  x13, x13, 'a' - '0' - 10
2:  addi  x13, x13, '0'
    csb   x13, 0(c9)
    addi  x11, x11, -1
    bnez  x11, 1b
    cret

    .balign 4
handler:
    cspecialrw c2, mscratchc, c2
    csc   c5, 0(c2)
    csc   c6, 8(c2)
    csrr  x5, mcause
    bltz  x5, .Lirq
    andi  x6, x5, 31
    slli  x6, x6, 2
    cincoffset c6, c2, x6
    clw   x5, 64(c6)
    addi  x5, x5, 1
    csw   x5, 64(c6)
    csrr  x5, mcause
    li    x6, 8
    bne   x5, x6, 1f
    li    x6, MAGIC
    beq   x15, x6, .Lphase
1:  li    x6, 1
    bne   x5, x6, .Lskip
    cspecialw mepcc, c11        # fetch error: resume where U-mode said
    j     .Lret
.Lskip:
    cspecialr c6, mepcc
    cincoffset c6, c6, 4
    cspecialw mepcc, c6
    j     .Lret
.Lirq:
    clw   x5, 32(c2)
    addi  x5, x5, 1
    csw   x5, 32(c2)
    clc   c6, 16(c2)
    li    x5, 0x3ffff
    csw   x5, 0x104(c6)
.Lret:
    clc   c5, 0(c2)
    clc   c6, 8(c2)
    cspecialrw c2, mscratchc, c2
    mret
.Lphase:
    clc   c5, 0(c2)
    clc   c6, 8(c2)
    cspecialrw c2, mscratchc, c2
    j     phase_done

# U-mode code.  Keeps x8, c12, c13.
    .balign 64
uloop:
    wfi                         # TW = 0: legal, waits for an interrupt
    ecall
    ebreak
    .4byte 0                    # illegal
    csrr  x15, mstatus          # illegal in U-mode
    mret                        # mode error
    dret                        # mode error
    cjalr c0, c13               # untagged target: CHERI exception
    clw   x15, 0(c13)           # untagged authority
    clw   x15, 0(c12)           # bus error
.Luf:
    auipcc c11, %cheri_compartment_pccrel_hi(uresume)
    cincoffset c11, c11, %cheri_compartment_pccrel_lo(.Luf)
    j     ferr
uresume:
    li    x14, SPIN
1:  addi  x14, x14, -1
    bnez  x14, 1b
    addi  x9, x9, -1
    bnez  x9, uloop
    li    x15, MAGIC
    ecall
2:  j     2b

    .balign 64
    .skip 64
ferr:                           # +INSTR_ERR_ADDR: every fetch of this word errors
    nop
    nop
    j     uresume
