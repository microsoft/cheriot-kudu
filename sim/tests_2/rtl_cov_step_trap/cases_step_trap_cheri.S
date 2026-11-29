// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// CHERIoT-only cases of rtl_cov_step_trap: stepped CHERI faults (mcause 0x1c)
// from the LSU, from cjr and from a PCC-bounds fetch, and stepped misaligned
// capability accesses. Uses the macros of cases_step_trap.S.

#define CHERI_FAULT 0x1c

// load outside the bounds of a 4-byte capability
case_50:
    PTRADD(15, 9, MB_W0)
    li x14, 4
    csetbounds c15, c15, x14
    STEP_BEGIN trap_handler
c50_f: clw x14, 4(c15)
    STEPTRAP 5001, CHERI_FAULT
    STEPTRAP_EPC 5006, c50_f
    j case_end

// store through a capability without store permission
case_51:
    PTRADD(15, 9, MB_W0)
    candperm c15, c15, x0
    STEP_BEGIN trap_handler
c51_f: csw x0, 0(c15)
    STEPTRAP 5101, CHERI_FAULT
    STEPTRAP_EPC 5106, c51_f
    j case_end

// load through an untagged capability
case_52:
    PTRADD(15, 9, MB_W0)
    ccleartag c15, c15
    STEP_BEGIN trap_handler
c52_f: clw x14, 0(c15)
    STEPTRAP 5201, CHERI_FAULT
    STEPTRAP_EPC 5206, c52_f
    j case_end

// cjr to an untagged code capability (faults on the jump)
case_53:
    LAI(14, c53_t)
    MKCPTR(15, 14)
    ccleartag c15, c15
    STEP_BEGIN trap_handler
c53_f: cjr c15
c53_t:
    STEPTRAP 5301, CHERI_FAULT
    STEPTRAP_EPC 5306, c53_f
    j case_end

// fetch past the end of PCC: cjr to a 4-byte code capability, step its only
// in-bounds instruction, then step the out-of-bounds fetch
case_54:
    LAI(14, c54_t)
    MKCPTR(15, 14)
    li x14, 4
    csetbounds c15, c15, x14
    SETMBL MB_RESUME, c54_n
    STEP_BEGIN trap_handler
c54_f: cjr c15
c54_t: nop
c54_x: nop
c54_n:
    STEPTRAP 5401, CHERI_FAULT
    STEPTRAP_EPC 5406, c54_x
    j case_end

// misaligned clc (load address misaligned, mcause 4)
case_55:
    PTRADD(15, 9, MB_W0)
    STEP_BEGIN trap_handler
c55_f: clc c14, 4(c15)
    STEPTRAP 5501, 4
    STEPTRAP_EPC 5506, c55_f
    j case_end

// misaligned csc (store/AMO address misaligned, mcause 6)
case_56:
    PTRADD(15, 9, MB_W0)
    STEP_BEGIN trap_handler
c56_f: csc cnull, 4(c15)
    STEPTRAP 5601, 6
    STEPTRAP_EPC 5606, c56_f
    j case_end
