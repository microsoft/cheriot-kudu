# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Directed run-time pmode switch test.  Run with +PMODE=2: cheri_pmode then
# follows bit 0 of the testbench register at 0x8380_0180 (reset 0, so the
# test boots in pmode0).  Self-checking: prints PASS or FAIL <code> <mcause>
# <mtval> <mepc> on the UART and ends.
#
#   P0  (pmode0) check misa and the pmode register, init memory, switch 0->1.
#   P1  (pmode1) fill x1..x15 with tagged bounded caps, set and save the
#       SCRs (mtcc, mtdc, mscratchc, mepcc), switch 1->0.
#   P2  (pmode0) overwrite half of x1..x15 with different writer types
#       (c.mv/addi/c.add from a tagged source, lw/lr/amo/sc through a cap
#       base out of its bounds, auipc, jal link, csrr, mul/remu, lui, c.li),
#       leave the rest untouched; x16..x31 (integer only); pmode0 trap.
#   P3  (pmode1) overwritten regs: tag 0, high 0, expected integer value;
#       untouched regs and the SCRs: exactly equal to the saved caps.
#   Rounds A (odd regs + x10, x16..x31 written) and B (even regs + x11,
#   x16..x31 checked, ecall in pmode0) run P1..P3 once each.
#   P5  toggle loop: auipc (pmode0, imm<<12, untagged) vs auipcc (pmode1,
#       imm<<11, tagged) on the same encoding; c.mv is an integer mv in both.
#
# The switch sequences use one temp register (x10 or x11), since x16..x31
# are illegal in pmode1 and any instruction may decode in either mode
# around the flip.

.equ K,         0x5a5a5a5a      # memory pattern: word(addr) = addr ^ K
.equ MMIO,      0x83800000
.equ DUMP,      0x80003000      # 8*i: x_i dumped in P3
.equ REF,       0x80003080      # 8*i: cap loaded into x_i in P1
.equ SCRREF,    0x80003100      # mtcc, mtdc, mscratchc, mepcc saved in P1
.equ MSLOT,     0x80003140      # MMIO capability (symbol mslot in the .ld)
.equ EXPTAB,    0x80003180      # handler0, mepc_tgt<r>, .Lecall_ret (P1)
.equ PATLO,     0x80005000
.equ PATHI,     0x80005a00
.equ MEMTAG,    0x80005800      # two cap slots: [0] sw'd in pmode0, [1] control
.equ SCRV,      0x13572468      # mscratch value written in pmode0
.equ CAPA,      0x80005000      # round A: x_i = [CAPA+0x40*i, +0x40)
.equ CAPB,      0x80005400      # round B

.macro RTYPE op, f3, f7, rd, rs1, rs2
  .4byte ((\f7)<<25)|((\rs2)<<20)|((\rs1)<<15)|((\f3)<<12)|((\rd)<<7)|(\op)
.endm
.macro ITYPE op, f3, rd, rs1, imm
  .4byte (((\imm)&0xfff)<<20)|((\rs1)<<15)|((\f3)<<12)|((\rd)<<7)|(\op)
.endm
.macro LUIX rd, imm20
  .4byte (((\imm20)&0xfffff)<<12)|((\rd)<<7)|0x37
.endm
.macro CGETHIGH rd, rs1
  RTYPE 0x5b, 0, 0x7f, \rd, \rs1, 0x17
.endm

.macro FAIL code
  li    x12, \code
  j     fail
.endm
.macro BNEZF r, code
  beqz  x\r, .Lok\@
  FAIL  \code
.Lok\@:
.endm
.macro BEQZF r, code
  bnez  x\r, .Lok\@
  FAIL  \code
.Lok\@:
.endm
.macro BNEF a, b, code
  beq   x\a, x\b, .Lok\@
  FAIL  \code
.Lok\@:
.endm

# PCC-derived capability / address of a label
.macro LACAP r, sym
.Lla\@: auipcc c\r, %cheri_compartment_pccrel_hi(\sym)
  cincoffset c\r, c\r, %cheri_compartment_pccrel_lo(.Lla\@)
.endm
.macro LA1 r, sym                       # pmode1
  LACAP \r, \sym
  cgetaddr x\r, c\r
.endm
# pmode0: x\r = EXPTAB[idx], the label addresses stored by P1 (auipc shifts
# its immediate by 12 in pmode0 but auipcc by 11 in pmode1, so pccrel
# relocations only work in pmode1)
.macro LA0 r, idx
  li    x\r, EXPTAB
  clw   x\r, \idx*4(c\r)
.endm
.macro LDMMIO r                         # pmode1: c\r = MMIO cap from mslot
.Lla\@: auipcc c\r, %cheri_compartment_pccrel_hi(mslot)
  cincoffset c\r, c\r, %cheri_compartment_pccrel_lo(.Lla\@)
  clc   c\r, 0(c\r)
.endm

# pmode0 -> pmode1.  Only x\T is written; it ends as integer 0.
.macro SW_TO1 T, rb
  li    x\T, MMIO+1
  csw   x\T, 0x17f(c\T)                 # sw x\T -> 0x8380_0180 (bit 0 = 1)
.Lp\@: csrr x\T, misa
  srli  x\T, x\T, 23
  andi  x\T, x\T, 1
  beqz  x\T, .Lp\@
  fence.i
  csrr  x\T, misa                       # E=1, I=0
  andi  x\T, x\T, 0x110
  addi  x\T, x\T, -0x10
  BNEZF \T, 0xf1
  .if \rb
  LDMMIO \T
  clw   x\T, 0x180(c\T)
  addi  x\T, x\T, -1
  BNEZF \T, 0xf2
  .endif
.endm

# pmode1 -> pmode0.  Only x\T is written; it ends as integer 0.
.macro SW_TO0 T
  LDMMIO \T
  csw   x0, 0x180(c\T)
.Lp\@: csrr x\T, misa
  srli  x\T, x\T, 23
  andi  x\T, x\T, 1
  bnez  x\T, .Lp\@
  fence.i
  csrr  x\T, misa                       # E=0, I=1
  andi  x\T, x\T, 0x110
  addi  x\T, x\T, -0x100
  BNEZF \T, 0xf3
  lui   x\T, 0x83800
  clw   x\T, 0x180(c\T)                 # lw: reads back 0
  BNEZF \T, 0xf4
.endm

# pmode1: store x1..x15 to DUMP via mscratchc, leaving mscratchc as read in
# c15.  Then c12 = mtdc, c13 = SCRREF cap, c14 = REF cap.
.macro DUMPREGS
  cspecialrw c15, mscratchc, c15
  csc   c1, 8(c15)
  csc   c2, 16(c15)
  csc   c3, 24(c15)
  csc   c4, 32(c15)
  csc   c5, 40(c15)
  csc   c6, 48(c15)
  csc   c7, 56(c15)
  csc   c8, 64(c15)
  csc   c9, 72(c15)
  csc   c10, 80(c15)
  csc   c11, 88(c15)
  csc   c12, 96(c15)
  csc   c13, 104(c15)
  csc   c14, 112(c15)
  cspecialr c14, mscratchc
  csc   c14, 120(c15)
  cspecialw mscratchc, c15
  cspecialr c12, mtdc
  li    x13, REF
  csetaddr c14, c12, x13
  li    x13, SCRREF
  csetaddr c13, c12, x13
.endm

# x\i was written in pmode0: tag 0, high 0, address = val, == null with addr
.macro CHKV i, code
  clc   c5, \i*8(c15)
  cgettag x6, c5
  BNEZF 6, \code
  CGETHIGH 6, 5
  BNEZF 6, \code+1
  cgetaddr x6, c5
  BNEF  6, 7, \code+2
  csetaddr c7, c0, x6
  csetequalexact x7, c5, c7
  BEQZF 7, \code+3
.endm
.macro CHKINT i, val, code
  li    x7, \val
  CHKV  \i, \code
.endm
.macro CHKINTL i, sym, code
  LA1   7, \sym
  CHKV  \i, \code
.endm
# x\i untouched in pmode0: identical to the cap loaded in P1
.macro CHKCAP i, code
  clc   c5, \i*8(c15)
  clc   c6, \i*8(c14)
  cgettag x7, c5
  BEQZF 7, \code
  csetequalexact x7, c5, c6
  BEQZF 7, \code+1
.endm
# mtcc, mtdc and mscratchc identical to the copies saved in P1
.macro CHKSCR code
  cspecialr c5, mtcc
  clc   c6, 0(c13)
  csetequalexact x7, c5, c6
  BEQZF 7, \code
  cspecialr c5, mtdc
  clc   c6, 8(c13)
  csetequalexact x7, c5, c6
  BEQZF 7, \code+1
  clc   c6, 16(c13)
  csetequalexact x7, c15, c6
  BEQZF 7, \code+2
.endm

# P1: pmode1, round r (0 = A, 1 = B), switch temp T
.macro P1 r, T, code
  cspecialr c1, mtdc
  li    x2, MMIO
  csetaddr c2, c1, x2
  li    x3, MSLOT
  csetaddr c3, c1, x3
  csc   c2, 0(c3)
  clw   x4, 0x180(c2)                   # pmode register reads back 1
  li    x5, 1
  BNEF  4, 5, \code
  csrr  x4, misa                        # X=1, I=0, E=1
  li    x5, 0x800110
  and   x4, x4, x5
  li    x5, 0x800010
  BNEF  4, 5, \code+1
  li    x3, REF
  csetaddr c3, c1, x3
  li    x4, CAPA+0x400*\r
  li    x5, 1
.Lf\@: slli x6, x5, 6
  add   x6, x6, x4
  csetaddr c7, c1, x6
  li    x8, 0x40
  csetbounds c7, c7, x8
  slli  x6, x5, 3
  cincoffset c9, c3, x6
  csc   c7, 0(c9)
  addi  x5, x5, 1
  li    x8, 16
  bne   x5, x8, .Lf\@
  LACAP 4, handler0
  cspecialw mtcc, c4
  li    x4, DUMP
  csetaddr c4, c1, x4
  li    x5, 128
  csetbounds c4, c4, x5
  cspecialw mscratchc, c4
  LACAP 4, mepc_tgt\r
  cspecialw mepcc, c4
  li    x4, SCRREF
  csetaddr c4, c1, x4
  cspecialr c5, mtcc
  csc   c5, 0(c4)
  cspecialr c5, mtdc
  csc   c5, 8(c4)
  cspecialr c5, mscratchc
  csc   c5, 16(c4)
  cspecialr c5, mepcc
  csc   c5, 24(c4)
  li    x4, EXPTAB
  csetaddr c4, c1, x4
  LA1   5, handler0
  csw   x5, 0(c4)
  LA1   5, mepc_tgt\r
  csw   x5, 4(c4)
  LA1   5, .Lecall_ret
  csw   x5, 8(c4)
  .if \r == 0
  li    x4, MEMTAG
  csetaddr c4, c1, x4
  clc   c5, 32(c3)
  csc   c5, 0(c4)
  csc   c5, 8(c4)
  .endif
  clc   c1, 8(c3)
  clc   c2, 16(c3)
  clc   c4, 32(c3)
  clc   c5, 40(c3)
  clc   c6, 48(c3)
  clc   c7, 56(c3)
  clc   c8, 64(c3)
  clc   c9, 72(c3)
  clc   c10, 80(c3)
  clc   c11, 88(c3)
  clc   c12, 96(c3)
  clc   c13, 104(c3)
  clc   c14, 112(c3)
  clc   c15, 120(c3)
  clc   c3, 24(c3)
  SW_TO0 \T
.endm

.option norvc
# mtvec resets to 0x80000000: any trap before P1 sets mtcc lands here
.section .text.vec,"ax"
  li    x12, 0xee
  j     fail
.section .text.init,"ax"
.globl _start
_start:
#---------------------------------------------------------------- P0 (pmode0)
  csrr  x5, misa                        # X=0, I=1, E=0
  li    x6, 0x800110
  and   x5, x5, x6
  li    x6, 0x100
  BNEF  5, 6, 0x01
  lui   x5, 0x83800
  clw   x6, 0x180(c5)                   # lw: pmode register resets to 0
  BNEZF 6, 0x02
  li    x5, DUMP
  li    x6, DUMP+0x400
1:  csw   x0, 0(c5)
  addi  x5, x5, 4
  bne   x5, x6, 1b
  li    x5, PATLO
  li    x6, PATHI
  li    x7, K
1:  xor   x8, x5, x7
  csw   x8, 0(c5)
  addi  x5, x5, 4
  bne   x5, x6, 1b
  SW_TO1 10, 0

#---------------------------------------------------------------- round A
  P1    0, 10, 0x1100
  # P2A (pmode0): scratch = odd regs and x10
  csrr  x5, mtvec
  LA0   7, 0
  BNEF  5, 7, 0x1300
  csrr  x5, mepc
  LA0   7, 1
  BNEF  5, 7, 0x1301
  li    x15, SCRV                       # mscratch is not mscratchc
  csrw  mscratch, x15
  li    x15, 0
  csrr  x15, mscratch
.option rvc
  c.mv  x3, x4                          # mv from a tagged cap
.option norvc
  clw   x5, 0x100(c6)                   # lw through a cap, out of its bounds
.La7_0:
  .4byte (1<<12)|(7<<7)|0x17            # auipc x7, 1: +0x1000 in pmode0 (+0x800 in pmode1)
  addi  x9, x8, 16                      # addi from a tagged cap
  mul   x11, x8, x12
  camoadd.w x13, x12, (c14)             # amoadd.w through a cap
  csw   x0, MEMTAG-(CAPA+0x80)(c2)      # sw over a tagged cap in memory
  ITYPE 0x03, 2, 16, 2, 0x40            # lw   x16, 0x40(x2)
  .2byte 0x8000|(17<<7)|(4<<2)|2        # c.mv x17, x4
  RTYPE 0x33, 0, 1, 18, 8, 12           # mul  x18, x8, x12
  ITYPE 0x13, 0, 19, 8, 16              # addi x19, x8, 16
  .irp k, 20,21,22,23,24,25,26,27,28,29,30,31
  LUIX  \k, 0xa5a50+\k
  ITYPE 0x13, 0, \k, \k, 3*\k
  .endr
  cjal  c1, sub_ret                     # predicted return right before the switch
.La1_0:
  SW_TO1 10, 1
  # P3A (pmode1)
  DUMPREGS
  CHKSCR 0x1180
  cspecialr c5, mepcc
  clc   c6, 24(c13)
  csetequalexact x7, c5, c6
  BEQZF 7, 0x1183
  CHKINTL 1, .La1_0, 0x1010
  CHKCAP 2, 0x1020
  CHKINT 3, CAPA+0x100, 0x1030
  CHKCAP 4, 0x1040
  CHKINT 5, (CAPA+0x180+0x100)^K, 0x1050
  CHKCAP 6, 0x1060
  LA1   7, .La7_0
  li    x6, 0x1000
  add   x7, x7, x6
  CHKV  7, 0x1070
  CHKCAP 8, 0x1080
  CHKINT 9, CAPA+0x200+16, 0x1090
  CHKINT 10, 0, 0x10a0
  CHKINT 11, ((CAPA+0x200)*(CAPA+0x300))&0xffffffff, 0x10b0
  CHKCAP 12, 0x10c0
  CHKINT 13, (CAPA+0x380)^K, 0x10d0
  CHKCAP 14, 0x10e0
  CHKINT 15, SCRV, 0x10f0
  li    x5, MEMTAG
  csetaddr c5, c12, x5
  clc   c6, 0(c5)
  cgettag x7, c6
  BNEZF 7, 0x1200                       # pmode0 sw cleared the memory tag
  clc   c6, 8(c5)
  clc   c7, 32(c14)
  csetequalexact x8, c6, c7
  BEQZF 8, 0x1201                       # neighbour slot intact
  li    x5, CAPA+0x380
  csetaddr c5, c12, x5
  clw   x6, 0(c5)
  li    x7, (((CAPA+0x380)^K)+CAPA+0x300)&0xffffffff
  BNEF  6, 7, 0x1202

#---------------------------------------------------------------- round B
  P1    1, 11, 0x2100
  # P2B (pmode0): scratch = even regs and x11
  .irp k, 20,21,22,23,24,25,26,27,28,29,30,31
  li    x2, ((0xa5a50+\k)<<12)+3*\k
  RTYPE 0x33, 4, 0, 2, 2, \k            # xor x2, x2, x\k
  BNEZF 2, 0x2300+\k
  .endr
  li    x2, (CAPA+0x80+0x40)^K
  RTYPE 0x33, 4, 0, 2, 2, 16
  BNEZF 2, 0x2310
  li    x2, CAPA+0x100
  RTYPE 0x33, 4, 0, 2, 2, 17
  BNEZF 2, 0x2311
  li    x2, ((CAPA+0x200)*(CAPA+0x300))&0xffffffff
  RTYPE 0x33, 4, 0, 2, 2, 18
  BNEZF 2, 0x2312
  li    x2, CAPA+0x200+16
  RTYPE 0x33, 4, 0, 2, 2, 19
  BNEZF 2, 0x2313
  csrr  x2, mscratch
  li    x4, SCRV
  BNEF  2, 4, 0x2320
  csrr  x2, mtvec
  LA0   4, 0
  BNEF  2, 4, 0x2321
  csrr  x2, mepc
  LA0   4, 1
  BNEF  2, 4, 0x2322
  ecall                                 # trap and mret in pmode0
.Lecall_ret:
  csrr  x2, mepc
  LA0   4, 2
  BNEF  2, 4, 0x2323
  lui   x2, 0x12345
.option rvc
  c.li  x4, -7
  c.add x6, x5                          # add of two tagged caps
.option norvc
  remu  x8, x7, x3
  clr.w x12, (c13)
  csc.w x14, x15, (c13)
  csrr  x10, mtvec
  SW_TO1 11, 1
  # P3B (pmode1)
  DUMPREGS
  CHKSCR 0x2180
  cspecialr c5, mepcc                   # set by the pmode0 trap + csrw mepc
  LACAP 6, .Lecall_ret
  csetequalexact x7, c5, c6
  BEQZF 7, 0x2183
  CHKCAP 1, 0x2010
  CHKINT 2, 0x12345000, 0x2020
  CHKCAP 3, 0x2030
  CHKINT 4, 0xfffffff9, 0x2040
  CHKCAP 5, 0x2050
  CHKINT 6, ((CAPB+0x140)+(CAPB+0x180))&0xffffffff, 0x2060
  CHKCAP 7, 0x2070
  CHKINT 8, (CAPB+0x1c0)%(CAPB+0xc0), 0x2080
  CHKCAP 9, 0x2090
  CHKINTL 10, handler0, 0x20a0
  CHKINT 11, 0, 0x20b0
  CHKINT 12, (CAPB+0x340)^K, 0x20c0
  CHKCAP 13, 0x20d0
  CHKINT 14, 0, 0x20e0
  CHKCAP 15, 0x20f0
  li    x5, CAPB+0x340
  csetaddr c5, c12, x5
  clw   x6, 0(c5)
  li    x7, CAPB+0x3c0
  BNEF  6, 7, 0x2200

#---------------------------------------------------------------- P5 toggles
  li    x9, 16
.Ltog:
  clc   c8, 64(c14)
  SW_TO0 10
.option rvc
  c.mv  x7, x8                          # integer mv in both modes
.option norvc
  .4byte (6<<7)|0x17                    # auipc x6, 0
  .4byte (1<<12)|(5<<7)|0x17            # pmode0 auipc x5, 1: pc + 0x1000
  sub   x5, x5, x6
  li    x6, 0x1004
  BNEF  5, 6, 0x5006
  SW_TO1 10, 1
  cgettag x6, c7
  BNEZF 6, 0x5001
  CGETHIGH 6, 7
  BNEZF 6, 0x5002
  cgetaddr x6, c7
  cgetaddr x5, c8
  BNEF  5, 6, 0x5003
.option rvc
  c.mv  x7, x8                          # pmode1: still an integer mv (Sail C_MV = ADD)
.option norvc
  cgettag x6, c7
  BNEZF 6, 0x5004
  .4byte (6<<7)|0x17                    # auipcc c6, 0
  .4byte (1<<12)|(5<<7)|0x17            # pmode1 auipcc c5, 1: pcc + 0x800, tagged
  cgettag x7, c5
  BEQZF 7, 0x5007
  sub   x5, x5, x6
  li    x6, 0x804
  BNEF  5, 6, 0x5008
  cgettag x6, c14
  BEQZF 6, 0x5005
  addi  x9, x9, -1
  bnez  x9, .Ltog

#---------------------------------------------------------------- pass
  LDMMIO 9
  .irp ch, 'P','A','S','S',10
  li    x13, \ch
  csb   x13, 0x200(c9)
  .endr
  li    x13, 0xff
  csb   x13, 0x200(c9)
1:  j     1b

#---------------------------------------------------------------- helpers
sub_ret:
  cret

  .balign 4
mepc_tgt0:
  nop
mepc_tgt1:
  nop

# pmode0 trap handler: only the round B ecall is expected
  .balign 4
handler0:
  csrr  x11, misa
  srli  x11, x11, 23
  andi  x11, x11, 1
  BNEZF 11, 0xe0
  csrr  x11, mcause
  addi  x11, x11, -11
  BNEZF 11, 0xe1
  csrr  x11, mepc
  addi  x11, x11, 4
  csrw  mepc, x11
  li    x11, 0
  mret

.macro PUTC ch
  li    x13, \ch
  csb   x13, 0x200(c9)
.endm
.macro PUTHEX r
  PUTC  ' '
  li    x5, 8
.Lh\@: srli x13, x\r, 28
  slli  x\r, x\r, 4
  li    x6, 10
  blt   x13, x6, .Ld\@
  addi  x13, x13, 39
.Ld\@: addi x13, x13, 48
  csb   x13, 0x200(c9)
  addi  x5, x5, -1
  bnez  x5, .Lh\@
.endm

# x12 = code; works in either pmode
fail:
  csrr  x8, misa
  srli  x8, x8, 23
  andi  x8, x8, 1
  beqz  x8, 1f
  LDMMIO 9
  j     2f
1:  lui   x9, 0x83800
2:  PUTC  'F'
  PUTC  'A'
  PUTC  'I'
  PUTC  'L'
  PUTHEX 12
  csrr  x12, mcause
  PUTHEX 12
  csrr  x12, mtval
  PUTHEX 12
  beqz  x8, 3f
  cspecialr c12, mepcc                  # mepc is an illegal CSR in pmode1
  cgetaddr x12, c12
  j     4f
3:  csrr  x12, mepc
4:  PUTHEX 12
  PUTC  10
  PUTC  0xff
1:  j     1b
