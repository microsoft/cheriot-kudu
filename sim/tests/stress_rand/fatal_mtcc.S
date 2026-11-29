# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Directed test for cheri_fatal_err_o: trap with an untagged MTCC.  The trap
# latches the sticky fatal error, and every later fetch from the untagged PCC
# traps again, so the test never ends by itself; run with a short +TIMEOUT.

.option norvc
.section .text.init,"ax"
.globl _start
_start:
    li    x5, 100
1:  addi  x5, x5, -1            # let a few quiet cycles pass first
    bnez  x5, 1b
    auipcc c7, 0
    ccleartag c7, c7
    cspecialw mtcc, c7
    ecall
2:  j     2b
