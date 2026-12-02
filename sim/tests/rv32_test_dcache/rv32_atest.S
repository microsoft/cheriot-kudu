// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Misaligned accesses that straddle two dcache-resident words.
//
// The dcache holds four one-word lines, filled by aligned full-word loads and
// stores in the 0x80xx_xxxx region, and is enabled out of reset. Each case
// rewrites words addr and addr+4, loads both a few times so that both are
// resident despite random replacement, and then issues one misaligned access
// that straddles them. Loads check the returned value; stores read both words
// back and check every byte, so a stale line would be caught.
// Returns the number of mismatches in a0.

.option norvc
.option norelax
.section .text
.globl rv32_atest

.macro PRIME w0, w1
    li   t0, \w0
    sw   t0, 0(s0)
    li   t0, \w1
    sw   t0, 4(s0)
    lw   t1, 0(s0)
    lw   t2, 4(s0)
    lw   t1, 0(s0)
    lw   t2, 4(s0)
    lw   t1, 0(s0)
    lw   t2, 4(s0)
.endm

.macro CHECK reg, val
    li   t3, \val
    beq  \reg, t3, 1f
    addi a0, a0, 1
1:
.endm

.macro LD_CASE insn, off, val, w0=0x03020100, w1=0x07060504
    PRIME \w0, \w1
    \insn t4, \off(s0)
    CHECK t4, \val
.endm

.macro ST_CASE insn, off, val, w0, w1
    PRIME 0x03020100, 0x07060504
    li   t4, \val
    \insn t4, \off(s0)
    lw   t5, 0(s0)
    lw   t6, 4(s0)
    CHECK t5, \w0
    CHECK t6, \w1
.endm

rv32_atest:
    addi sp, sp, -4
    sw   s0, 0(sp)
    la   s0, straddle_buf
    li   a0, 0
    li   a1, 3                  // repeat the set a few times

case_loop:
    LD_CASE lw,  1, 0x04030201
    LD_CASE lw,  2, 0x05040302
    LD_CASE lw,  3, 0x06050403
    LD_CASE lh,  3, 0x00000403
    LD_CASE lh,  3, 0xfffff403, 0x03020100, 0x070605f4
    LD_CASE lhu, 3, 0x0000f403, 0x03020100, 0x070605f4

    ST_CASE sw, 1, 0xa3a2a1a0, 0xa2a1a000, 0x070605a3
    ST_CASE sw, 2, 0xa3a2a1a0, 0xa1a00100, 0x0706a3a2
    ST_CASE sw, 3, 0xa3a2a1a0, 0xa0020100, 0x07a3a2a1
    ST_CASE sh, 3, 0x0000a1a0, 0xa0020100, 0x070605a1

    addi a1, a1, -1
    bnez a1, case_loop

    lw   s0, 0(sp)
    addi sp, sp, 4
    ret

.section .data
.balign 16
straddle_buf:
    .word 0, 0, 0, 0
