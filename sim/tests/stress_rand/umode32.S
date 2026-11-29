# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Directed U-mode test, legacy RV32 (+PMODE=0) version of umode.S: wfi (TW=0),
# ecall, ebreak, two illegal instructions, mret and dret (mode errors), a load
# bus error and a fetch bus error in U-mode with mstatus.MIE off and then on,
# then dret in M-mode with MIE off and on.
# Run with +DATA_ERR_ADDR=80004000 +INSTR_ERR_ADDR=<ferr> +INTR_RATE=<n>
# (+DBG_REQ_RATE=<n> +DBGROM=umode32_dbgrom).  wfi needs an interrupt to wake.
# Prints the trap histogram (mcause 1 2 3 5 8, irq) and ends.

.equ SAVE,   0x80003000         # 0/4 handler saves, 32 irq count, 64+4*cause histogram
.equ DERR,   0x80004000         # +DATA_ERR_ADDR
.equ MMIO,   0x83800000
.equ MAGIC,  0x600dc0de
.equ ROUNDS, 100
.equ SPIN,   60

.option norvc
.section .text.init,"ax"
.globl _start
_start:
    li    x7, SAVE
    addi  x6, x7, 256
1:  sw    x0, 0(x7)
    addi  x7, x7, 4
    bne   x7, x6, 1b
    li    x7, SAVE
    csrw  mscratch, x7
    la    x6, handler
    csrw  mtvec, x6
    li    x9, MMIO
    sw    x0, 0x108(x9)         # unmask all interrupt lines
    li    x7, -1
    csrw  mie, x7
    li    x12, DERR
    li    x8, 0                 # phase: 0 = U with MIE off, 1 = U with MIE on

phase_start:
    li    x7, 0x1880            # MPP = U, MPIE = 0
    csrc  mstatus, x7
    beqz  x8, 1f
    li    x7, 0x80
    csrs  mstatus, x7
1:  la    x7, uloop
    csrw  mepc, x7
    li    x9, ROUNDS
    li    x15, 0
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

    li    x7, SAVE
    li    x9, MMIO + 0x200      # UART
    li    x13, 'H'
    sb    x13, 0(x9)
    li    x13, ':'
    sb    x13, 0(x9)
    li    x10, 1
    jal   x1, phex
    li    x10, 2
    jal   x1, phex
    li    x10, 3
    jal   x1, phex
    li    x10, 5
    jal   x1, phex
    li    x10, 8
    jal   x1, phex
    lw    x12, 32(x7)
    jal   x1, puthex
    li    x13, 10
    sb    x13, 0(x9)
    li    x13, 0xff
    sb    x13, 0(x9)
.Lhang: j .Lhang

phex:                           # print histogram[x10]
    slli  x10, x10, 2
    add   x10, x7, x10
    lw    x12, 64(x10)
puthex:                         # print ' ' + x12 in hex; clobbers x10, x11, x13
    li    x13, ' '
    sb    x13, 0(x9)
    li    x11, 8
1:  srli  x13, x12, 28
    slli  x12, x12, 4
    li    x10, 10
    blt   x13, x10, 2f
    addi  x13, x13, 'a' - '0' - 10
2:  addi  x13, x13, '0'
    sb    x13, 0(x9)
    addi  x11, x11, -1
    bnez  x11, 1b
    ret

    .balign 4
handler:
    csrrw x2, mscratch, x2
    sw    x5, 0(x2)
    sw    x6, 4(x2)
    csrr  x5, mcause
    bltz  x5, .Lirq
    andi  x6, x5, 31
    slli  x6, x6, 2
    add   x6, x2, x6
    lw    x5, 64(x6)
    addi  x5, x5, 1
    sw    x5, 64(x6)
    csrr  x5, mcause
    li    x6, 8
    bne   x5, x6, 1f
    li    x6, MAGIC
    beq   x15, x6, .Lphase
1:  li    x6, 1
    bne   x5, x6, .Lskip
    csrw  mepc, x11             # fetch error: resume where U-mode said
    j     .Lret
.Lskip:
    csrr  x6, mepc
    addi  x6, x6, 4
    csrw  mepc, x6
    j     .Lret
.Lirq:
    lw    x5, 32(x2)
    addi  x5, x5, 1
    sw    x5, 32(x2)
    li    x6, MMIO
    li    x5, 0x3ffff
    sw    x5, 0x104(x6)
.Lret:
    lw    x5, 0(x2)
    lw    x6, 4(x2)
    csrrw x2, mscratch, x2
    mret
.Lphase:
    lw    x5, 0(x2)
    lw    x6, 4(x2)
    csrrw x2, mscratch, x2
    j     phase_done

# U-mode code.  Keeps x8, x12.
    .balign 64
uloop:
    wfi                         # TW = 0: legal, waits for an interrupt
    ecall
    ebreak
    .4byte 0                    # illegal
    csrr  x15, mstatus          # illegal in U-mode
    mret                        # mode error
    dret                        # mode error
    lw    x15, 0(x12)           # bus error
    la    x11, uresume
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
