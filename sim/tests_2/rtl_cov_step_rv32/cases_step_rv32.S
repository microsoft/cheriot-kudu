// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// RV32 debug coverage cases (PMODE=0 and simv32). Cases 80-82 single-step
// onto a trapping instruction as in rtl_cov_step_trap (the trap is taken and
// the hart re-enters debug mode at the handler entry, cause STEP); 83-84 take
// an exception inside the debug ROM; 85 steps the store that raises a halt
// request, so the step and the halt request are pending together.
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

// M-mode ecall (mcause 11); the handler resumes at c80_n
case_80:
    SETMBL MB_RESUME, c80_n
    STEP_BEGIN trap_handler
c80_f: ecall
c80_n:
    STEPTRAP 8001, 11
    STEPTRAP_EPC 8006, c80_f
    j case_end

// misaligned LR.W: load address misaligned (mcause 4, mtval = address)
case_81:
    PTRADD(15, 9, MB_W0 + 1)
    STEP_BEGIN trap_handler
c81_f: AMO(2, 14, 0, 15)
    STEPTRAP 8101, 4
    STEPTRAP_EPC 8106, c81_f
    LDW(10, MB_TVAL, 9)
    PTRADD(11, 9, MB_W0 + 1)
    CHK 8108
    j case_end

// illegal instruction (c.unimp, mcause 2); the handler skips 4 bytes
case_82:
    STEP_BEGIN trap_handler
c82_f: .word 0
    STEPTRAP 8201, 2
    STEPTRAP_EPC 8206, c82_f
    j case_end

// illegal instruction inside debug mode: one entry, one debug-mode
// exception (DmExcAddr), no M-mode trap, then normal exit
case_83:
    SETMB MB_DEXC_OP, 1
    CALL(dbg_halt)
    CHKM 8301, MB_DEXC_CNT, 1
    CHKM 8302, MB_CNT, 1
    CHKM 8303, MB_DEXC_OP, 0
    CHKM 8304, MB_TCNT, 0
    j case_end

// load access fault inside debug mode (commit error)
case_84:
    SETMB MB_DEXC_OP, 3
    CALL(dbg_halt)
    CHKM 8401, MB_DEXC_CNT, 1
    CHKM 8402, MB_CNT, 1
    CHKM 8403, MB_DEXC_OP, 0
    CHKM 8404, MB_TCNT, 0
    j case_end

// step the MMIO store that raises debug_req (KUDU-040 on RV32): log 0 is
// the ebreak, log 1 the step of the li, log 2 the step of the store, which
// must report HALTREQ (3, priority over STEP) at dpc = c85_n
case_85:
    STEP_BEGIN c85_n
    li x5, 1
c85_f: STW(5, 0x140, 8)
c85_n:
    CHKM 8501, MB_CNT, 3
    STEPCHK 8502, 1, c85_f
    CHKCAUSE 8504, 2, 3
    CHKDPC 8505, 2, c85_n
    CHKM 8506, MB_TCNT, 0
    j case_end
