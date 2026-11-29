// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// Directed cases for small coverage holes (both ISAs). See run.py.

// rd = a op b, checked against exp
.macro DIVCHK id, op, a, b, exp
    li x5, \a
    li x6, \b
    \op x7, x5, x6
    mv x10, x7
    li x11, \exp
    CHK \id
.endm

// every op x divisor class {0, 1, -1, other}, plus signed overflow
.macro DIVSET idb
    DIVCHK \idb+0,  div,  100, 0, -1
    DIVCHK \idb+1,  div,  100, 1, 100
    DIVCHK \idb+2,  div,  100, -1, -100
    DIVCHK \idb+3,  div,  100, 7, 14
    DIVCHK \idb+4,  divu, 100, 0, -1
    DIVCHK \idb+5,  divu, 100, 1, 100
    DIVCHK \idb+6,  divu, 100, -1, 0
    DIVCHK \idb+7,  divu, 100, 7, 14
    DIVCHK \idb+8,  rem,  100, 0, 100
    DIVCHK \idb+9,  rem,  100, 1, 0
    DIVCHK \idb+10, rem,  100, -1, 0
    DIVCHK \idb+11, rem,  -100, 7, -2
    DIVCHK \idb+12, remu, 100, 0, 100
    DIVCHK \idb+13, remu, 100, 1, 0
    DIVCHK \idb+14, remu, 100, -1, 100
    DIVCHK \idb+15, remu, 100, 7, 2
    DIVCHK \idb+16, div,  0x80000000, -1, 0x80000000
    DIVCHK \idb+17, rem,  0x80000000, -1, 0
.endm

// Divider with cpuctrl.data_ind_timing (bit 5) off, then on. Off is needed
// for the early (divide by zero) path; reset value is on.
case_60:
    csrr x15, 0x7c0
    li x5, 0x20
    csrc 0x7c0, x5
    csrr x10, 0x7c0
    andi x10, x10, 0x20
    li x11, 0
    CHK 6000
    DIVSET 6010
    li x5, 0x20
    csrs 0x7c0, x5
    DIVSET 6040
    csrw 0x7c0, x15
    j case_end

// Triggers on both instructions of an aligned pair: both IR slots match in
// the same cycle. Trigger halt at A (T0 disabled), then at A+4.
case_61:
    SET_TRIG c61_a, c61_b
    CALL(dbg_halt)
    STW(0, MB_CNT, 9)
    j c61_a
.balign 8
c61_a: addi x15, x0, 1
c61_b: addi x14, x0, 2
    WAIT_CNT 6100, 2
    CHKCAUSE 6101, 0, 2
    CHKDPC 6102, 0, c61_a
    CHKCAUSE 6103, 1, 2
    CHKDPC 6104, 1, c61_b
    CHKM 6105, MB_CNT, 2
    j case_end

// Execute trigger on an ebreak with dcsr.ebreakm: trigger (priority 4) is
// reported first, then the ebreak itself (priority 3).
case_62:
    SET_TRIG c62_e, none
    DBG_SETUP (DCSR_EBREAKM | 3)
c62_e: ebreak
    WAIT_CNT 6200, 2
    CHKCAUSE 6201, 0, 2
    CHKDPC 6202, 0, c62_e
    CHKCAUSE 6203, 1, 1
    CHKDPC 6204, 1, c62_e
    CHKM 6205, MB_CNT, 2
    j case_end

// MMIO halt request raised k instructions before a target (an ebreak with
// ebreakm and/or an armed execute trigger), so that for some k the request
// and the target reach issue together. Only termination is checked.
.macro REQ_ONE id, k, trig, ebrk
.if \trig
    SET_TRIG .Lt\@, none
    CALL(dbg_halt)
.endif
    STW(0, MB_CNT, 9)
    li x5, 1
    STW(5, 0x140, 8)
.rept \k
    nop
.endr
.Lt\@:
.if \ebrk
    ebreak
.else
    addi x15, x15, 1
.endif
    WAIT_CNT \id, 1
    li x7, 100
.Ls\@:
    addi x7, x7, -1
    bnez x7, .Ls\@
.endm

#define SWEEP_K 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15

// halt request + ebreak
case_63:
    DBG_SETUP (DCSR_EBREAKM | 3)
.irp k, SWEEP_K
    REQ_ONE 6300+\k, \k, 0, 1
.endr
    j case_end

// halt request + trigger
case_64:
.irp k, SWEEP_K
    REQ_ONE 6400+\k, \k, 1, 0
.endr
    j case_end

// halt request + trigger + ebreak
case_65:
    DBG_SETUP (DCSR_EBREAKM | 3)
.irp k, SWEEP_K
    REQ_ONE 6500+\k, \k, 1, 1
.endr
    j case_end

// instruction access fault inside debug mode: one entry, one debug-mode
// exception (DmExcAddr), then normal exit
case_66:
    SETMB MB_DEXC_OP, 7
    CALL(dbg_halt)
    CHKM 6601, MB_DEXC_CNT, 1
    CHKM 6602, MB_CNT, 1
    CHKM 6603, MB_DEXC_OP, 0
    j case_end
