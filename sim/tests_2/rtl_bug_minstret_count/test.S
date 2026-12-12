# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# KUDU-019: minstret counts retired instructions.
# Each case reads minstret before and after a fixed instruction sequence and
# checks the difference. The first read retires after it samples minstret, so
# it is part of the difference; the second read is not.
#   1. csrw minstret: the write replaces the count (0, 5, 7 as in
#      rtl_bug_minstret_write_order).
#   2. mixed sequence: branches (taken and not taken, in a loop), mul/div,
#      loads/stores, jal, fence, fence.i and an AMO.
#   3. a load that faults (bus error at ERR_WORD) followed by branches that
#      issue before the fault is seen: neither the load nor the younger
#      branches retire.
#   4. ecall: traps, does not retire.
#   5. 20 branches issued behind a divide: more than the pending local count
#      holds, so issue stalls until the divide commits.
#   6. an AMO whose read faults: does not retire.
#   7. mcountinhibit.IR set: nothing counts.
#   8. compressed instructions, including a compressed branch loop.
# Prints "MINSTRET COUNT PASS" or "MINSTRET COUNT FAIL case=<n> diff=<d>".
.option norelax
.option norvc
.equ UART,     0x83800200
.equ ERR_WORD, 0x8003d000         # +DATA_ERR_ADDR=8003d000

.section .text.low, "ax"
.globl _start
.org 0x80
_start:
    j main
.org 0x100
trap:                             # cases 3 and 4: read minstret first
    csrr s2, minstret
    la t0, trap_ret
    csrw mepc, t0
    mret

.section .text
main:
    li s0, UART
    la t0, trap
    csrw mtvec, t0
    la s3, buf

    # case 1
    li s4, 1
    li t0, 0
    csrw minstret, t0
    csrr t1, minstret
    bnez t1, fail_t1
    li t0, 5
    csrw minstret, t0
    csrr t1, minstret
    sw t1, 0(s3)
    csrr t2, minstret
    li t0, 5
    bne t1, t0, fail_t1
    mv t1, t2
    li t0, 7
    bne t1, t0, fail_t1

    # case 2: 1 + 1 + 30 + 1 + 2 + 2 + 1 + 1 + 1 + 1 + 1 + 1 = 43
    li s4, 2
    csrr s1, minstret            # 1
    li t0, 10                    # 1
1:  addi t0, t0, -1              # 10 x 3 = 30
    mul t1, t0, t0
    bnez t0, 1b
    div t2, t1, t0               # 1
    la t3, buf                   # 2
    sw t1, 4(t3)                 # 2
    lw t4, 4(t3)
    beq x0, x0, 2f               # 1 (taken)
    addi t5, t5, 1               #   skipped
2:  bne x0, x0, 3f               # 1 (not taken)
3:  fence                        # 1
    .word 0x0000100f             # 1 (fence.i; gcc -march here has no zifencei)
    jal x0, 4f                   # 1
4:  amoadd.w t5, t1, (t3)        # 1
    csrr s2, minstret
    sub t1, s2, s1
    li t0, 43
    bne t1, t0, fail_t1

    # case 3: only the first csrr retires before the trap
    li s4, 3
    li t3, ERR_WORD
    csrr s1, minstret            # 1
    lw t4, 0(t3)                 # faults
    .rept 6
    bne x0, x0, 5f               # younger, must not count
    .endr
5:  j fail_t1                    # not reached
trap_ret3:
    sub t1, s2, s1
    li t0, 1
    bne t1, t0, fail_t1

    # case 4
    li s4, 4
    csrr s1, minstret            # 1
    ecall                        # traps
    j fail_t1
trap_ret4:
    sub t1, s2, s1
    li t0, 1
    bne t1, t0, fail_t1

    # case 5: 1 + 1 + 1 + 20 = 23
    li s4, 5
    li t0, 7
    csrr s1, minstret            # 1
    li t1, 1000                  # 1
    div t2, t1, t0               # 1
    .rept 20
    bne x0, x0, 7f               # 20
    .endr
7:  csrr s2, minstret
    sub t1, s2, s1
    li t0, 23
    bne t1, t0, fail_t1

    # case 6
    li s4, 6
    li t3, ERR_WORD
    csrr s1, minstret            # 1
    amoadd.w t5, t1, (t3)        # read faults
    j fail_t1
trap_ret6:
    sub t1, s2, s1
    li t0, 1
    bne t1, t0, fail_t1

    # case 7
    li s4, 7
    csrwi mcountinhibit, 4
    csrr s1, minstret
    .rept 5
    addi t0, t0, 1
    .endr
    csrr s2, minstret
    csrwi mcountinhibit, 0
    sub t1, s2, s1
    bnez t1, fail_t1

    # case 8: 1 + 1 + 3 x 2 + 1 = 9
    li s4, 8
    csrr s1, minstret            # 1
.option rvc
    c.li a5, 3                   # 1
8:  c.addi a5, -1                # 3 x 2
    c.bnez a5, 8b
    c.nop                        # 1
.option norvc
    csrr s2, minstret
    sub t1, s2, s1
    li t0, 9
    bne t1, t0, fail_t1

    la a0, msg_pass
    jal puts
    j done

fail_t1:
    mv s5, t1
    la a0, msg_fail
    jal puts
    mv a0, s4
    jal puthex
    la a0, msg_diff
    jal puts
    mv a0, s5
    jal puthex
done:
    li t0, 10
    sw t0, 0(s0)
    li t0, 0x80
    sw t0, 0(s0)
6:  j 6b

# the trap handler returns here and dispatches on the case number
trap_ret:
    li t0, 3
    beq s4, t0, trap_ret3
    li t0, 4
    beq s4, t0, trap_ret4
    li t0, 6
    beq s4, t0, trap_ret6
    j fail_t1

puts:                             # a0: NUL-terminated string -> UART
    lbu t0, 0(a0)
    beqz t0, 1f
    sw t0, 0(s0)
    addi a0, a0, 1
    j puts
1:  ret

puthex:                           # a0: value -> 8 hex digits
    li t1, 28
1:  srl t0, a0, t1
    andi t0, t0, 15
    addi t0, t0, '0'
    li t2, '9'
    ble t0, t2, 2f
    addi t0, t0, 'a' - '0' - 10
2:  sw t0, 0(s0)
    addi t1, t1, -4
    bgez t1, 1b
    ret

msg_pass: .asciz "MINSTRET COUNT PASS"
msg_fail: .asciz "MINSTRET COUNT FAIL case=0x"
msg_diff: .asciz " diff=0x"

.section .data
.align 4
buf: .space 16
