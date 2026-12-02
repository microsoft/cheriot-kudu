// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// High-risk coverage holes (both ISAs). See run.py; the sequences are in
// cases_hr_gen.S (gen_cases_hr.py).

// LS-pipeline forwarding into an atomic or illegal consumer.
case_80:
    CALL(fwd_seq)
    CHKREG 8000, 10, 0x5a5a
    j case_end

// LR/SC in flight with every IR0/IR1 category pair and each special event.
// Lines 0-2 unmasked with MIE/MSIE/MTIE and mstatus.MIE set, so random
// interrupts (+INTR_RATE) are taken; MB_W3 makes the handler ack only.
case_81:
    SETMB MB_W3, 1
    li x5, 0x888
    csrw mie, x5
    li x5, 0x3fff8
    STW(5, 0x108, 8)
    csrsi mstatus, 8
    SETMB MB_W0, 4
c81_loop:
    CALL(lrsc_ctx)
    CHKREG 8100, 10, 0x5a5a
    LDW(5, MB_W0, 9)
    addi x5, x5, -1
    STW(5, MB_W0, 9)
    bnez x5, c81_loop
    IRQ_OFF
    STW(0, MB_W3, 9)
    j case_end
