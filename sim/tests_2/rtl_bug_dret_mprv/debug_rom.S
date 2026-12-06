// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Debug ROM for rtl_bug_dret_mprv (Debug spec 1.0, DS10-1 and DS10-2). Build
// with -DCHERIOT for PMODE=1 (DSCRATCHC0/1 = SCR 25/26), without for PMODE=0
// / RV32 (dscratch0/1). Register-transparent: x14/x15 are saved in the debug
// scratch registers, x13 in the mailbox.
//
// Mailbox (32-bit words, 16-byte aligned), address in TB scratch_reg1:
// 0 entries, 1 mstatus before the first dret, 2/3 mstatus/dcsr at entry 2,
// 4/5 mstatus/dcsr at entry 3, 6 dcsr read back after setting ebreaks,
// 8-9 saved x13.
//   entry 1: set MPRV, dcsr.prv = U, dret      -> MPRV must clear, run in U
//   entry 2: record, set MPRV, dcsr.prv = M, dret -> MPRV must stay set
//   entry 3: record, clear MPRV, write dcsr.ebreaks = 1 and read it back
//            (no S-mode: must read 0), restore dcsr
// Later entries are only acked.

.option norvc
.option norelax
.section .text
.globl _start

#define MPRV 0x20000
#define DCSR 0x7b0
#define EBREAKS 0x2000

#ifdef CHERIOT
#define STW(rs, off, rb)  csw x##rs, off(c##rb)
#define LDW(rd, off, rb)  clw x##rd, off(c##rb)
#define SAVE13            csc c13, 32(c14)
#define REST13            clc c13, 32(c14)
#define SAVE              cspecialw 25, c14; cspecialw 26, c15
#define RESTORE           cspecialr c14, 25; cspecialr c15, 26
#else
#define STW(rs, off, rb)  sw x##rs, off(x##rb)
#define LDW(rd, off, rb)  lw x##rd, off(x##rb)
#define SAVE13            sw x13, 32(x14)
#define REST13            lw x13, 32(x14)
#define SAVE              csrw 0x7b2, x14; csrw 0x7b3, x15
#define RESTORE           csrr x14, 0x7b2; csrr x15, 0x7b3
#endif

_start:
    j entry
    nop
dexc:
    j dexc                   // exception inside the ROM: hang (test times out)

entry:
    SAVE
#ifdef CHERIOT
    cspecialr c14, 29        // MTDC (root) for the MMIO and mailbox accesses
    li x15, 0x83800000
    csetaddr c14, c14, x15
    csw x0, 0x140(c14)       // debug_ack, deassert debug_req
    clw x15, 4(c14)          // mailbox
    beqz x15, done
    csetaddr c14, c14, x15
#else
    li x14, 0x83800000
    STW(0, 0x140, 14)        // debug_ack, deassert debug_req
    LDW(14, 4, 14)           // mailbox
    beqz x14, done
#endif
    LDW(15, 0, 14)
    addi x15, x15, 1
    STW(15, 0, 14)           // entries++
    SAVE13
    li x13, 1
    beq x15, x13, e1
    li x13, 2
    beq x15, x13, e2
    li x13, 3
    beq x15, x13, e3
    j rest

e1: li x13, MPRV
    csrs mstatus, x13
    csrr x13, mstatus
    STW(13, 4, 14)
    csrr x13, DCSR
    andi x13, x13, -4        // prv = U
    csrw DCSR, x13
    j rest

e2: csrr x13, mstatus
    STW(13, 8, 14)
    csrr x13, DCSR
    STW(13, 12, 14)
    li x13, MPRV
    csrs mstatus, x13
    csrr x13, DCSR
    ori x13, x13, 3          // prv = M
    csrw DCSR, x13
    j rest

e3: csrr x13, mstatus
    STW(13, 16, 14)
    csrr x13, DCSR
    STW(13, 20, 14)
    li x13, MPRV
    csrc mstatus, x13
    csrr x13, DCSR
    li x15, EBREAKS
    or x15, x13, x15
    csrw DCSR, x15
    csrr x15, DCSR
    STW(15, 24, 14)          // dcsr read back after the ebreaks write
    csrw DCSR, x13

rest:
    REST13
done:
    RESTORE
    dret
