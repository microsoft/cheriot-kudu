// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// Single-step onto a trapping instruction (Debug Spec 0.13.2 4.5.1: the trap
// is taken and the hart re-enters debug mode before executing the handler).
// Every case starts stepping with STEP_BEGIN trap_handler, so the ROM stops
// stepping at the handler entry. The last log entry must then show
// cause = STEP, dpc = trap_handler, and mcause/mepc of the trap; the handler
// itself must run exactly once afterwards (MB_TCNT = 1).
// x15 holds the case operand (survives STEP_BEGIN, the ROM and the handler).

#define BADADDR 0x90000000

// last log entry: step halt at the trap handler, mcause == cause
.macro STEPTRAP id, cause
    LDW(13, MB_CNT, 9)
    addi x13, x13, -1
    andi x13, x13, 31
    slli x13, x13, 4
    PTRADDR(14, 9, 13)
    LDW(10, MB_LOG, 14)
    srli x10, x10, 6
    andi x10, x10, 7
    li x11, 4
    CHK \id
    LDW(10, MB_LOG + 4, 14)
    LAI(11, trap_handler)
    CHK \id+1
    LDW(10, MB_LOG + 8, 14)
    li x11, \cause
    CHK \id+2
    CHKM \id+3, MB_TCNT, 1
    CHKM \id+4, MB_TCAUSE, \cause
.endm

// mepc of the stepped trap (debug-entry log and handler) == label
.macro STEPTRAP_EPC id, lbl
    LDW(10, MB_LOG + 12, 14)
    LAI(11, \lbl)
    CHK \id
    CHKML \id+1, MB_TEPC, \lbl
.endm

// the same, mepc == immediate
.macro STEPTRAP_EPCI id, imm
    LDW(10, MB_LOG + 12, 14)
    li x11, \imm
    CHK \id
    CHKM \id+1, MB_TEPC, \imm
.endm

// M-mode load access fault (mcause 5)
case_40:
    li x15, BADADDR
    MKPTR(15, 15)
    STEP_BEGIN trap_handler
c40_f: LDW(14, 0, 15)
    STEPTRAP 4001, 5
    STEPTRAP_EPC 4006, c40_f
    j case_end

// M-mode store access fault (mcause 7)
case_41:
    li x15, BADADDR
    MKPTR(15, 15)
    STEP_BEGIN trap_handler
c41_f: STW(0, 0, 15)
    STEPTRAP 4101, 7
    STEPTRAP_EPC 4106, c41_f
    j case_end

// M-mode AMO access fault (mcause 7)
case_42:
    li x15, BADADDR
    MKPTR(15, 15)
    STEP_BEGIN trap_handler
c42_f: AMO(1, 14, 0, 15)
    STEPTRAP 4201, 7
    STEPTRAP_EPC 4206, c42_f
    j case_end

// M-mode misaligned AMO (mcause 6)
case_43:
    PTRADD(15, 9, MB_W0 + 1)
    STEP_BEGIN trap_handler
c43_f: AMO(1, 14, 0, 15)
    STEPTRAP 4301, 6
    STEPTRAP_EPC 4306, c43_f
    j case_end

// instruction access fault: step a jump to an unmapped address, then step
// the faulting fetch (mcause 1, mepc = BADADDR); the handler resumes at c44_n
case_44:
    li x14, BADADDR
    MKCPTR(15, 14)
    SETMBL MB_RESUME, c44_n
    STEP_BEGIN trap_handler
c44_f: JR(15)
c44_n:
    STEPTRAP 4401, 1
    STEPTRAP_EPCI 4406, BADADDR
    LDW(10, LOGOFF(1, 1), 9)
    li x11, BADADDR
    CHK 4408
    j case_end

// ebreak with dcsr.ebreakm = 0 traps to M (mcause 3)
case_45:
    STEP_BEGIN trap_handler, DCSR_EBREAKM
c45_f: ebreak
    STEPTRAP 4501, 3
    STEPTRAP_EPC 4506, c45_f
    j case_end

// dret outside debug mode is illegal (mode error, mcause 2)
case_46:
    STEP_BEGIN trap_handler
c46_f: DRET
    STEPTRAP 4601, 2
    STEPTRAP_EPC 4606, c46_f
    j case_end

// U-mode mret is illegal (mode error, mcause 2); step the switch to U too
case_47:
    SETMBL MB_RESUME, c47_n
    STEP_BEGIN trap_handler
    TO_U c47_f
c47_f: mret
c47_n:
    STEPTRAP 4701, 2
    STEPTRAP_EPC 4706, c47_f
    j case_end

// U-mode ecall (mcause 8)
case_48:
    SETMBL MB_RESUME, c48_n
    STEP_BEGIN trap_handler
    TO_U c48_f
c48_f: ecall
c48_n:
    STEPTRAP 4801, 8
    STEPTRAP_EPC 4806, c48_f
    j case_end

// U-mode load access fault (mcause 5)
case_49:
    li x15, BADADDR
    MKPTR(15, 15)
    SETMBL MB_RESUME, c49_n
    STEP_BEGIN trap_handler
    TO_U c49_f
c49_f: LDW(14, 0, 15)
c49_n:
    STEPTRAP 4901, 5
    STEPTRAP_EPC 4906, c49_f
    j case_end
