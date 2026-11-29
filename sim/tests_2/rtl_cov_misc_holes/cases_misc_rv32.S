// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// RV32-only case: dcache-hit loads to x16..x31, each followed by another
// LS-pipeline op. The dcache forward slot stays valid after the load commits
// (dcache.sv fwd_info_o.valid[1]) while the next LS op is queued, so the
// result is forwarded with the write reservation already cleared
// (cp_fwd_wrsv_r* pair_2).

// every lw x\n reads x5 (stored at 64(sp)), so each pass adds 6*x5 per register
.macro LDF n
    sw x5, 64(sp)
    lw x\n, 64(sp)
    lw x6, 68(sp)
    add x15, x15, x\n
    lw x\n, 64(sp)
    sw x\n, 68(sp)
    add x15, x15, x\n
    lw x\n, 64(sp)
    csrr x6, mscratch
    add x15, x15, x\n
    lw x\n, 64(sp)
    lw x6, 64(sp)
    lw x6, 68(sp)
    add x15, x15, x\n
    lw x\n, 64(sp)
    nop
    nop
    lw x6, 68(sp)
    add x15, x15, x\n
    lw x\n, 64(sp)
    mul x6, x\n, x\n
    sw x6, 72(sp)
    add x15, x15, x\n
.endm

#define WRB_REGS 16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31

case_67:
    addi sp, sp, -80
.irp n, WRB_REGS
    sw x\n, (4 * (\n - 16))(sp)
.endr
    li x5, 0x11
    li x7, 3
c67_loop:
    li x15, 0
.irp n, WRB_REGS
    LDF \n
.endr
    mv x10, x15
    li x11, 0x11 * 6 * 16
    CHK 6700
    addi x7, x7, -1
    bnez x7, c67_loop
.irp n, WRB_REGS
    lw x\n, (4 * (\n - 16))(sp)
.endr
    addi sp, sp, 80
    j case_end
