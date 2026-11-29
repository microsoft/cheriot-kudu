// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// CHERIoT-only case: AUIPCC under PCCs with exponents 22..24 (base
// 0x8000_0000), reached with cjalr and left with cret.

// cjalr into a PCC with base 0x8000_0000 and the given length, auipcc there
.macro AUP id, len
    clc c5, MB_SAVE_RA(c9)
    li x6, 0x80000000
    csetaddr c5, c5, x6
    li x6, \len
    csetbounds c5, c5, x6
    cgettag x10, c5
    li x11, 1
    CHK \id
    LAI(6, c70_fn)
    csetaddr c5, c5, x6
    li x7, 0
    cjalr cra, c5
    // auipcc saw the bounded PCC
    mv x10, x7
    cgetlen x11, c5
    CHK \id+1
    cgettag x10, c6
    li x11, 1
    CHK \id+2
.endm

// lengths around 2^30 and 2^31 (exponents 22..24)
case_70:
    AUP 7000, 0x20000000
    AUP 7010, 0x30000000
    AUP 7020, 0x40000000
    AUP 7030, 0x60000000
    AUP 7040, 0x7f800000
    AUP 7050, 0x80000000
    j case_end

// the nops let the PCC update of the cjalr reach the ALU first
c70_fn:
    nop
    nop
    nop
    nop
    nop
    nop
    // back-to-back so both ALU pipelines see the bounded PCC
    auipcc c6, 0
    auipcc c7, 0
    auipcc c6, 0
    cgetlen x7, c6
    cret
