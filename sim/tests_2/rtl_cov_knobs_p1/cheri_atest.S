// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// PMODE=1 coverage of the cpuctrl knobs, the forwarding dcache corners and
// mstatus.TW. knobs_main(buf, res, tb):
//   buf: 64 words, byte k = k; res: 32 result words (layout in test_main.c);
//   tb:  TB register block (0x83800000).
// Sections:
//   K  clear/set every cpuctrl bit (tsafe 6, dcache 3, pdt 2, alt 1, ra_pdt 0)
//      with traffic each bit gates while it is clear; the dcache is disabled
//      with valid lines (drop) and accessed while off.
//   S  misaligned lw off1/2/3, lh off3, sw off1/2/3, sh off3 while both
//      straddled words are cached (cp_unaligned_two_matches).
//   F  a load accepted directly behind an sc.w (same and next word) and behind
//      a misaligned lw (x_inflight_fwd sc/unal x miss).
//   W  WFI with mstatus.TW = 1: in M-mode with MEIP pending (no sleep, no
//      trap; needs +INTR_RATE), and in U-mode (illegal instruction).

.option norelax
.option norvc

#define LR_T0_C14     .word ((2 << 27) | (0 << 20) | (14 << 15) | (2 << 12) | (5 << 7) | 0x2f)  // lr.w t0, (c14)
#define SC_T1_T2_C14  .word ((3 << 27) | (7 << 20) | (14 << 15) | (2 << 12) | (6 << 7) | 0x2f)  // sc.w t1, t2, (c14)

.equ MSTATUS_TW, 0x200000

.section .text
.globl knobs_main
.type knobs_main, @function

// Load words \off and \off+4 and wait for both (load-use), so both lines are
// filled before the next access.
.macro FILL off
    clw t0, \off(cs0)
    clw t1, \off+4(cs0)
    add t0, t0, t1
.endm

knobs_main:
    cincoffset csp, csp, -48
    csc cra, 0(csp)
    csc cs0, 8(csp)
    csc cs1, 16(csp)
    cmove cs0, ca0           // buf
    cmove cs1, ca1           // res
    csrr t0, mstatus
    csw t0, 32(csp)
    csrci mstatus, 8         // MIE = 0 for the whole test

    // ---------------- K: cpuctrl knobs ----------------
    csrr t0, 0x7c0
    csw t0, 0(cs1)           // res[0] = cpuctrl at entry

    li t1, 0x40              // tsafe_en off: capability store/load
    csrc 0x7c0, t1
    csc cs0, 128(cs0)
    clc ca3, 128(cs0)
    cgettag t2, ca3
    csw t2, 8(cs1)           // res[2] = 1
    csrs 0x7c0, t1

    csrci 0x7c0, 4           // pdt_en off: JALs and a backward branch
    li t2, 0
    li t0, 8
1:  j 2f
    nop
2:  addi t2, t2, 1
    addi t0, t0, -1
    bnez t0, 1b
    csrsi 0x7c0, 4
    csw t2, 12(cs1)          // res[3] = 8

    csrci 0x7c0, 2           // alt_en off: predicted-taken branches
    li t2, 0
    li t0, 32
1:  addi t2, t2, 1
    addi t0, t0, -1
    bnez t0, 1b
    csrsi 0x7c0, 2
    csw t2, 16(cs1)          // res[4] = 32

    csrci 0x7c0, 1           // ra_pdt_en off: calls and returns
    li t2, 0
    li t0, 8
1:  cjal leaf_inc
    addi t0, t0, -1
    bnez t0, 1b
    csrsi 0x7c0, 1
    csw t2, 20(cs1)          // res[5] = 8

    clw t0, 0(cs0)           // dcache_en off with 4 valid lines
    clw t0, 4(cs0)
    clw t0, 8(cs0)
    clw t1, 12(cs0)
    add t0, t0, t1
    csrci 0x7c0, 8
    clw t0, 8(cs0)
    csw t0, 24(cs1)          // res[6] = buf[2], stored with the cache off
    csrsi 0x7c0, 8

    csrr t0, 0x7c0
    csw t0, 4(cs1)           // res[1] = cpuctrl after (== res[0])

    // ---------------- S: straddles over two cached words ----------------
    FILL 16
    clw t2, 17(cs0)
    csw t2, 28(cs1)          // res[7]
    FILL 16
    clw t2, 18(cs0)
    csw t2, 32(cs1)          // res[8]
    FILL 16
    clw t2, 19(cs0)
    csw t2, 36(cs1)          // res[9]
    FILL 16
    clh t2, 19(cs0)
    csw t2, 40(cs1)          // res[10]
    li t2, 0xa1b2c3d4
    FILL 32
    csw t2, 33(cs0)
    FILL 40
    csw t2, 42(cs0)
    FILL 48
    csw t2, 51(cs0)
    FILL 56
    csh t2, 59(cs0)

    // ---------------- F: loads behind sc.w / misaligned ----------------
    cincoffset ca4, cs0, 96  // word 24
    li t2, 0x5a5a1234
    LR_T0_C14
    SC_T1_T2_C14
    clw a3, 0(ca4)
    csw t1, 44(cs1)          // res[11] = 0
    csw a3, 48(cs1)          // res[12] = 0x5a5a1234
    li t2, 0x6b6b5678
    LR_T0_C14
    SC_T1_T2_C14
    clw a3, 4(ca4)
    csw t1, 52(cs1)          // res[13] = 0
    csw a3, 56(cs1)          // res[14] = buf[25]

    cincoffset ca4, cs0, 160 // word 40
    clw a3, 1(ca4)
    clw a5, 0(ca4)
    csw a3, 60(cs1)          // res[15]
    csw a5, 64(cs1)          // res[16]
    clw a3, 9(ca4)
    clw a5, 12(ca4)
    csw a3, 68(cs1)          // res[17]
    csw a5, 72(cs1)          // res[18]

    // ---------------- W: WFI with mstatus.TW = 1 ----------------
    li a3, 0
    li t0, 0x3fffe
    csw t0, 0x108(ca2)       // unmask the TB external interrupt
    li t0, 0x800
    csrs mie, t0
    li t2, 20000
1:  csrr t0, mip
    srli t0, t0, 11
    andi t0, t0, 1
    bnez t0, 2f
    addi t2, t2, -1
    bnez t2, 1b
    j 3f                     // no interrupt source: WFI would hang
2:  li t0, MSTATUS_TW
    csrs mstatus, t0
    wfi                      // MEIP pending, MIE = 0: no sleep, no trap
    li a3, 1
    csrc mstatus, t0
3:  csw a3, 76(cs1)          // res[19] = 1
    li t0, 0x3ffff
    csw t0, 0x108(ca2)       // mask all TB interrupts
    li t0, 7
    csw t0, 0x104(ca2)       // acknowledge
    li t0, 0x800
    csrc mie, t0
    li t2, 1000
1:  csrr t0, mip
    srli t0, t0, 11
    andi t0, t0, 1
    beqz t0, 2f
    addi t2, t2, -1
    bnez t2, 1b
2:  cspecialr ca5, mtcc
    csc ca5, 24(csp)
1:  auipcc ct0, %cheri_compartment_pccrel_hi(u_trap_handler)
    cincoffset ct0, ct0, %cheri_compartment_pccrel_lo(1b)
    cspecialw mtcc, ct0
    li t0, MSTATUS_TW
    csrs mstatus, t0
1:  auipcc ct0, %cheri_compartment_pccrel_hi(u_wfi)
    cincoffset ct0, ct0, %cheri_compartment_pccrel_lo(1b)
    cspecialw mepcc, ct0
    li t0, 0x1880            // MPP = U, MPIE = 0
    csrc mstatus, t0
    mret
u_wfi:
    wfi                      // TW = 1 in U-mode: illegal instruction
    ecall                    // not trapped: back to M-mode anyway
u_resume:
    li t0, MSTATUS_TW
    csrc mstatus, t0
    clc ca5, 24(csp)
    cspecialw mtcc, ca5

    clw t0, 32(csp)
    csrw mstatus, t0
    clc cra, 0(csp)
    clc cs0, 8(csp)
    clc cs1, 16(csp)
    cincoffset csp, csp, 48
    cret

leaf_inc:
    addi t2, t2, 1
    cret

// U-phase handler: res[20] = first mcause, res[21] = trap count; resumes at
// u_resume in M-mode.
.p2align 2
u_trap_handler:
    clw t1, 84(cs1)
    bnez t1, 1f
    csrr t0, mcause
    csw t0, 80(cs1)
1:  addi t1, t1, 1
    csw t1, 84(cs1)
    li t0, 0x1800            // MPP = M
    csrs mstatus, t0
1:  auipcc ct0, %cheri_compartment_pccrel_hi(u_resume)
    cincoffset ct0, ct0, %cheri_compartment_pccrel_lo(1b)
    cspecialw mepcc, ct0
    mret
