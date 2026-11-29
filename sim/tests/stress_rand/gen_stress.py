#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Generate a self-checking random CHERIoT stress program for kudu.

The program mixes every instruction category the context coverage model
classifies, and is meant to run with random interrupts, debug requests and
instruction/data bus errors.  The trap handler and the debug ROM
(debug_rom.S) are transparent, so the checksum printed on the UART must be
identical for every stimulus configuration of the same program.

  * The trap handler lives in the error-exempt page (0x8000_0000-0x8000_0FFF).
    Bus errors (mcause 1/5/7) are retried, interrupts are acknowledged, and
    every other exception skips the faulting instruction, which is therefore
    always emitted as a 4-byte instruction.
  * c8 holds the bounded data capability.  It is the base of every memory
    access and is never written by the body.  x15 is the sink for results
    that legitimately differ between runs (mcycle, mepcc, ...) and is never
    used as a source.  The loop counter lives in the save area.
"""
import argparse
import random

SAVE = 0x80000F00
BODY = 0x80001000
DATA = 0x80018000
DATA_LEN = 2048
SCRATCH_LEN = 256        # after the data region; SC/LR target, not checksummed
MMIO = 0x83800000

GPR = [r for r in range(1, 15) if r != 8]   # RV32E; x15 is the sink
SPECIAL_VALS = [0, 1, 2, 0xffffffff, 0x80000000, 0x7fffffff, 0xfffffffe, 0x80000001,
                0x0000ffff, 0xffff0000, 0x55555555, 0xaaaaaaaa, 31, 32, 0xffffff80]


class Gen:
    def __init__(self, seed, items, wfi, weights=None):
        self.r = random.Random(seed)
        self.seed = seed
        self.items = items
        self.wfi = wfi
        self.weights = weights or {}
        self.out = []
        self.lab = 0
        self.pending = []   # [countdown, label] of forward branch targets
        self.avoid = ()     # registers rd() must not return (ctxwin set-up)

    # ---------------------------------------------------------------- helpers
    def label(self):
        self.lab += 1
        return ".L%d" % self.lab

    def emit(self, s):
        self.out.append("    " + s)

    def rd(self):
        pool = [r for r in GPR if r not in self.avoid] if self.avoid else GPR
        return self.r.choice(pool + [0] if self.r.random() < 0.03 else pool)

    def rs(self):
        return self.r.choice(GPR + [0, 8])

    def val(self):
        r = self.r.random()
        if r < 0.3:
            return self.r.choice(SPECIAL_VALS)
        if r < 0.5:
            return self.r.randint(0, 64)
        return self.r.getrandbits(32)

    def norvc(self, s):
        self.emit(".option push")
        self.emit(".option norvc")
        self.emit(s)
        self.emit(".option pop")

    # -------------------------------------------------------------- categories
    def alu_ri(self):
        op = self.r.choice(["addi", "slti", "sltiu", "xori", "ori", "andi", "lui", "auipcc",
                            "addi", "addi"])
        d = self.rd()
        if op == "lui":
            self.emit("lui x%d, %d" % (d, self.r.getrandbits(20)))
        elif op == "auipcc":
            self.emit("auipcc c%d, %d" % (d, self.r.choice([0, 0, 1, 0xfffff])))
        else:
            imm = self.r.choice([0, 1, -1, 2047, -2048, self.r.randint(-2048, 2047)])
            self.emit("%s x%d, x%d, %d" % (op, d, self.rs(), imm))

    def alu_rr(self):
        op = self.r.choice(["add", "sub", "slt", "sltu", "xor", "or", "and"])
        self.emit("%s x%d, x%d, x%d" % (op, self.rd(), self.rs(), self.rs()))

    def shift(self):
        op = self.r.choice(["sll", "srl", "sra", "slli", "srli", "srai"])
        if op.endswith("i"):
            self.emit("%s x%d, x%d, %d" % (op, self.rd(), self.rs(), self.r.randint(0, 31)))
        else:
            self.emit("%s x%d, x%d, x%d" % (op, self.rd(), self.rs(), self.rs()))

    def bitmanip(self):
        rr = ["sh1add", "sh2add", "sh3add", "andn", "orn", "xnor", "max", "maxu", "min",
              "minu", "rol", "ror", "clmul", "clmulh", "clmulr", "bclr", "bext", "binv",
              "bset"]
        un = ["clz", "ctz", "cpop", "sext.b", "sext.h", "zext.h", "orc.b", "rev8"]
        ri = ["rori", "bclri", "bexti", "binvi", "bseti"]
        k = self.r.random()
        if k < 0.55:
            self.emit("%s x%d, x%d, x%d" % (self.r.choice(rr), self.rd(), self.rs(), self.rs()))
        elif k < 0.8:
            self.emit("%s x%d, x%d" % (self.r.choice(un), self.rd(), self.rs()))
        else:
            self.emit("%s x%d, x%d, %d" % (self.r.choice(ri), self.rd(), self.rs(),
                                           self.r.randint(0, 31)))

    def mul(self):
        op = self.r.choice(["mul", "mulh", "mulhsu", "mulhu"])
        self.emit("%s x%d, x%d, x%d" % (op, self.rd(), self.rs(), self.rs()))

    def div(self):
        op = self.r.choice(["div", "divu", "rem", "remu"])
        self.emit("%s x%d, x%d, x%d" % (op, self.rd(), self.rs(), self.rs()))

    def branch(self):
        op = self.r.choice(["beq", "bne", "blt", "bge", "bltu", "bgeu"])
        l = self.label()
        self.emit("%s x%d, x%d, %s" % (op, self.rs(), self.rs(), l))
        self.pending.append([self.r.randint(0, 4), l])

    def jal(self):
        l = self.label()
        d = self.r.choice([0, 1, 1] + GPR)
        self.emit("cjal c%d, %s" % (d, l))
        self.pending.append([self.r.randint(0, 3), l])

    def jalr(self):
        # The jump lands on label l; with odd targets bit 0 is set in base+imm.
        l = self.label()
        t = self.r.choice(GPR)
        imm = self.r.choice([0, 0, -1, 2, 6, 1, 3, -2, -6, 2047, -2048,
                             self.r.randint(-2048, 2047)])
        odd = self.r.random() < 0.25
        off = (1 if odd else 0) - imm
        a = self.label()
        self.out.append("%s:" % a)
        self.emit("auipcc c%d, %%cheri_compartment_pccrel_hi(%s%+d)" % (t, l, off))
        self.emit("cincoffset c%d, c%d, %%cheri_compartment_pccrel_lo(%s)" % (t, t, a))
        if self.r.random() < 0.5:    # vary which issue slot the cjalr lands in
            self.norvc("addi x15, x15, 1")
        d = self.r.choice([0, 1, 1, t] + GPR)
        self.norvc("cjalr c%d, %d(c%d)" % (d, imm, t))
        self.pending.append([self.r.randint(0, 3), l])

    def pccb(self):
        # Jump into a stub through a PCC-derived cap with random bounds, so the
        # stub's auipcc sees PCC exponents 0..22, then return through the link.
        t, k, d = self.r.sample(GPR, 3)
        e = self.r.randint(0, 22)
        lo, hi = (9, 511) if e == 0 else ((1 << (e + 8)) + 1, min(1 << (e + 9), 0x7f000000))
        a, b, c = self.label(), self.label(), self.label()
        self.out.append("%s:" % a)
        self.emit("auipcc c%d, %%cheri_compartment_pccrel_hi(%s)" % (t, b))
        self.emit("cincoffset c%d, c%d, %%cheri_compartment_pccrel_lo(%s)" % (t, t, a))
        self.emit("li x%d, %d" % (k, self.r.randint(lo, hi)))
        self.norvc("csetbounds c%d, c%d, x%d" % (t, t, k))
        self.norvc("cjalr c%d, c%d" % (k, t))
        self.norvc("cjal c0, %s" % c)
        self.out.append("%s:" % b)
        self.norvc("auipcc c%d, %d" % (d, self.r.choice([0, 0, 1, 0xfffff])))
        self.norvc("cjalr c0, c%d" % k)
        self.out.append("%s:" % c)

    def retp(self):
        # An ra-predicted return (no redirect flush), so the cjalr is still in
        # the mult pipeline while the target's instructions, stalled on a
        # load/mul/div result, sit in IR.  cret (rd=c0) needs a return sentry
        # in cra, so it returns from a cjal-called stub; cjalr cra, cra
        # accepts the unsealed auipcc-built cra and stays inline.
        l1, l2, sub, a, b = (self.label() for _ in range(5))
        dep = self.r.choice([5, 6, 7])
        t = self.r.choice([x for x in GPR if x not in (1, 5, 6, 7)])
        rf = self.r.randrange(4)
        self.out.append("%s:" % b)
        self.emit("auipcc c%d, %%cheri_compartment_pccrel_hi(%s)" % (t, l2))
        self.emit("cincoffset c%d, c%d, %%cheri_compartment_pccrel_lo(%s)" % (t, t, b))
        if rf < 2:
            self.norvc("cjal c1, %s" % sub)
        else:
            self.out.append("%s:" % a)
            self.emit("auipcc c1, %%cheri_compartment_pccrel_hi(%s)" % l1)
            self.emit("cincoffset c1, c1, %%cheri_compartment_pccrel_lo(%s)" % a)
            self.out.append("%s:" % sub)
        body = []
        self.out, saved = body, self.out
        self.out.append("%s:" % sub) if rf < 2 else None
        for _ in range(self.r.randint(3, 8)):
            self.norvc("addi x15, x15, %d" % self.r.randint(-32, 31))
        k = self.r.randrange(4)
        if k == 0:
            self.emit("clw x%d, %d(c8)" % (dep, self.mem_off(4, False)))
        elif k == 1:
            self.emit("%s x%d, x%d, x%d" % (self.r.choice(["mul", "mulh", "mulhsu", "mulhu"]),
                                           dep, self.rs(), self.rs()))
        elif k == 2:
            self.emit("%s x%d, x%d, x%d" % (self.r.choice(["div", "divu", "rem", "remu"]),
                                           dep, self.rs(), self.rs()))
        if self.r.random() < 0.5:
            self.norvc("addi x15, x15, 1")      # vary the issue slot of the return
        if rf == 0:
            self.emit("cret")                   # c.jr cra
        elif rf == 1:
            self.norvc("cjalr c0, 0(c1)")
        elif rf == 2:
            self.emit("cjalr c1, c1")           # c.jalr cra
            self.norvc("cjal c0, %s" % l2)
        else:
            self.norvc("cjalr c1, 0(c1)")
            self.norvc("cjal c0, %s" % l2)
        self.out = saved
        tgt = []
        self.out, saved = tgt, self.out
        self.out.append("%s:" % l1) if rf >= 2 else None
        for slot in range(2):
            k = self.r.randrange(10) if slot else self.r.choice([0, 0, 0, 1, 2, 3, 4, 5, 6, 7])
            if k == 0:
                self.emit("%s x%d, x%d, %s" % (self.r.choice(["beq", "bne", "blt", "bge",
                                                              "bltu", "bgeu"]),
                                               dep, self.rs(), l2))
            elif k == 1:
                self.emit("fence")
            elif k == 2:
                self.emit("%s x15, x%d, x%d" % (self.r.choice(["add", "sub", "xor", "or"]),
                                                dep, self.rs()))
            elif k == 3:
                self.emit("clw x15, %d(c8)" % self.mem_off(4, False))
            elif k == 4:
                self.emit("mul x15, x%d, x%d" % (dep, self.rs()))
            elif k == 5:
                self.emit("divu x15, x%d, x%d" % (dep, self.rs()))
            elif k == 6:
                self.norvc("cjalr c0, c%d" % t)
                break
            elif k == 7:
                self.norvc("cjal c0, %s" % l2)
                break
            elif k == 8:
                self.emit("add x%d, x%d, x%d" % (dep, dep, self.rs()))
            else:
                self.emit("addi x15, x%d, 1" % dep)
        self.norvc("cjal c0, %s" % l2)
        self.out = saved
        # cjal form: call, return target code, then the stub.
        # inline form: stub (ending in the return), then the target code.
        self.out += (tgt + body) if rf < 2 else (body + tgt)
        self.out.append("%s:" % l2)

    def mem_off(self, align, misalign_ok=True):
        o = self.r.randrange(0, DATA_LEN - 8, align)
        if misalign_ok and self.r.random() < 0.08:
            o += self.r.randint(1, 3)
        return o

    def ls_int(self):
        ld = [("clb", 1), ("clh", 2), ("clw", 4), ("clbu", 1), ("clhu", 2)]
        st = [("csb", 1), ("csh", 2), ("csw", 4)]
        oob = self.r.random() < 0.04
        if self.r.random() < 0.5:
            op, sz = self.r.choice(ld)
            s = "%s x%d, %%d(c8)" % (op, self.rd())
        else:
            op, sz = self.r.choice(st)
            s = "%s x%d, %%d(c8)" % (op, self.rs())
        if oob:
            self.norvc(s % self.r.choice([-4, -8, -1, -2048]))
        else:
            o = self.mem_off(sz, misalign_ok=sz > 1)
            if o % sz:
                self.norvc(s % o)    # misaligned accesses may trap
            else:
                self.emit(s % o)

    def ls_cap(self):
        oob = self.r.random() < 0.04
        if self.r.random() < 0.5:
            s = "clc c%d, %%d(c8)" % self.rd()
        else:
            s = "csc c%d, %%d(c8)" % self.rs()
        if oob:
            self.norvc(s % self.r.choice([-8, -16, -2048, 4]))   # 4: misaligned
        else:
            self.emit(s % self.mem_off(8, misalign_ok=False))

    def amo(self):
        t = self.r.choice(GPR)
        self.emit("cincoffset c%d, c8, %d" % (t, self.mem_off(4, misalign_ok=False)))
        if self.r.random() < 0.3:
            # LR/SC retry loop: an interrupt or trap may break the reservation.
            a, b, d = self.r.sample([r for r in GPR if r != t], 3)
            l = self.label()
            self.out.append("%s:" % l)
            self.emit("clr.w x%d, (c%d)" % (a, t))
            self.emit("addi x%d, x%d, %d" % (b, a, self.r.randint(-100, 100)))
            self.emit("csc.w x%d, x%d, (c%d)" % (d, b, t))
            self.emit("bnez x%d, %s" % (d, l))
        else:
            op = self.r.choice(["camoswap.w", "camoadd.w", "camoxor.w", "camoand.w",
                                "camoor.w", "camomin.w", "camomax.w", "camominu.w",
                                "camomaxu.w"])
            self.emit("%s x%d, x%d, (c%d)" % (op, self.rd(), self.rs(), t))

    def sized_val(self):
        # Uniform over operand bit-lengths 0..32 (the rs2_size coverage bins).
        n = self.r.randint(0, 32)
        return 0 if n == 0 else (1 << (n - 1)) | self.r.getrandbits(n - 1)

    def derived_cap(self, t, x, y, scratch):
        """Leave a capability with varied tag/bounds/perms/otype in c<t>.

        Every tagged result points into the data (or scratch) region, so an
        access through it is deterministic; x<x> and c<y> are clobbered.
        The roots come from mtdc and the save area (c5/c6 are random by now).
        """
        k = self.r.random()
        if k < 0.4:
            # Random bits from the data region, tag forced clear.
            self.emit("clc c%d, %d(c8)" % (t, self.mem_off(8, misalign_ok=False)))
            self.emit("ccleartag c%d, c%d" % (t, t))
            return
        if k < 0.47:
            self.emit("auipcc c%d, 0" % t)       # execute capability, no store permission
            return
        base = (DATA + DATA_LEN + self.r.randrange(0, SCRATCH_LEN, 4) if scratch
                else DATA + self.mem_off(4, misalign_ok=False))
        self.emit("cspecialr c%d, mtdc" % t)
        self.emit("li x%d, 0x%08x" % (x, base))
        self.emit("csetaddr c%d, c%d, x%d" % (t, t, x))
        if self.r.random() < 0.85:
            ln = self.r.choice([4, 8, (1 << self.r.randint(2, 31)) + self.r.randint(-3, 3),
                                self.r.getrandbits(self.r.randint(3, 32))])
            self.emit("li x%d, 0x%08x" % (x, ln & 0xffffffff))
            self.emit("csetbounds c%d, c%d, x%d" % (t, t, x))
        if self.r.random() < 0.35:
            self.emit("li x%d, 0x%08x" % (x, self.r.getrandbits(12)))
            self.emit("candperm c%d, c%d, x%d" % (t, t, x))
        if self.r.random() < 0.2:
            self.emit("cspecialr c%d, mscratchc" % y)
            self.emit("clc c%d, 24(c%d)" % (y, y))
            self.emit("li x%d, %d" % (x, self.r.randint(0, 15)))
            self.emit("csetaddr c%d, c%d, x%d" % (y, y, x))
            self.emit("cseal c%d, c%d, c%d" % (t, t, y))
        if self.r.random() < 0.1:
            self.emit("ccleartag c%d, c%d" % (t, t))

    def capamo(self):
        t, x, y = self.r.sample(GPR, 3)
        k = self.r.random()
        scratch = k < 0.25
        self.derived_cap(t, x, y, scratch)
        self.emit("li x%d, 0x%08x" % (x, self.sized_val()))
        if scratch:
            # The reservation (and so the SC result) depends on the stimulus:
            # results go to the sink and the memory is outside the checksum.
            if k < 0.12:
                self.norvc("clr.w x15, (c%d)" % t)
            else:
                self.norvc("csc.w x15, x%d, (c%d)" % (x, t))
        else:
            op = self.r.choice(["camoswap.w", "camoadd.w", "camoxor.w", "camoand.w",
                                "camoor.w", "camomin.w", "camomax.w", "camominu.w",
                                "camomaxu.w"])
            self.norvc("%s x%d, x%d, (c%d)" % (op, self.r.choice(GPR + [0]), x, t))

    def capmem(self):
        t, x, y = self.r.sample(GPR, 3)
        self.derived_cap(t, x, y, False)
        k = self.r.random()
        if k < 0.5:
            op = self.r.choice(["csb", "csh", "csw"])
            self.emit("li x%d, 0x%08x" % (x, self.sized_val()))
            self.norvc("%s x%d, 0(c%d)" % (op, x, t))
        elif k < 0.6:
            self.norvc("csc c%d, 0(c%d)" % (self.rs(), t))
        elif k < 0.9:
            op = self.r.choice(["clb", "clh", "clw", "clbu", "clhu"])
            self.norvc("%s x%d, 0(c%d)" % (op, self.rd(), t))
        else:
            self.norvc("clc c%d, 0(c%d)" % (self.rd(), t))

    def csr(self):
        k = self.r.random()
        if k < 0.35:
            c = self.r.choice(["misa", "mhartid", "mvendorid", "marchid", "mimpid"])
            self.emit("csrr x%d, %s" % (self.rd(), c))
        elif k < 0.7:
            c = self.r.choice(["mcycle", "minstret", "mcycleh", "minstreth", "mstatus",
                               "mcause", "mtval", "mip", "mie"])
            self.emit("csrr x15, %s" % c)
        elif k < 0.95:
            c = self.r.choice(["mcycle", "minstret", "mtval"])
            op = self.r.choice(["csrrw", "csrrs", "csrrc"])
            self.emit("%s x15, %s, x%d" % (op, c, self.rs()))
        else:
            self.norvc("csrrw x0, cycle, x%d" % self.rs())   # read-only CSR: illegal

    def scr(self):
        if self.r.random() < 0.7:
            s = self.r.choice(["mtcc", "mtdc", "mscratchc"])
            self.emit("cspecialr c%d, %s" % (self.rd(), s))
        else:
            self.emit("cspecialr c15, mepcc")

    def inspect(self):
        un = ["cgetperm", "cgettype", "cgetbase", "cgetlen", "cgettag"]
        k = self.r.random()
        if k < 0.6:
            self.emit("%s x%d, c%d" % (self.r.choice(un), self.rd(), self.rs()))
        elif k < 0.85:
            op = self.r.choice(["ctestsubset", "csetequalexact"])
            self.emit("%s x%d, c%d, c%d" % (op, self.rd(), self.r.choice(GPR + [8]),
                                             self.rs()))
        else:
            self.emit("%s x%d, x%d" % (self.r.choice(["crrl", "cram"]), self.rd(), self.rs()))

    def modify(self):
        rr = ["csetaddr", "cincoffset", "candperm", "csetbounds", "csetboundsexact"]
        k = self.r.random()
        d = self.rd()
        if k < 0.5:
            self.emit("%s c%d, c%d, x%d" % (self.r.choice(rr), d, self.rs(), self.rs()))
        elif k < 0.7:
            self.emit("cincoffset c%d, c%d, %d" % (d, self.rs(), self.r.randint(-2048, 2047)))
        elif k < 0.8:
            self.emit("csetbounds c%d, c%d, %d" % (d, self.rs(), self.r.randint(0, 4095)))
        elif k < 0.9:
            self.emit("ccleartag c%d, c%d" % (d, self.rs()))
        elif k < 0.95:
            self.emit("csub x%d, c%d, c%d" % (d, self.rs(), self.rs()))
        else:
            self.emit("cmove c%d, c%d" % (d, self.rs()))

    def seal(self):
        op = self.r.choice(["cseal", "cunseal"])
        self.emit("%s c%d, c%d, c%d" % (op, self.rd(), self.rs(), self.rs()))

    def sys(self):
        ch = ["ecall", "ebreak", "fence", "fence.i", "fence", "fence.i"]
        if self.wfi:
            ch.append("wfi")
        self.norvc(self.r.choice(ch))

    def illegal(self):
        w = self.r.choice([0x0000000b, 0xfe000033, 0x0000707f, 0xfe00705b])
        self.emit(".4byte 0x%08x" % w)

    def compressed(self):
        # Forms the assembler compresses; random operands rarely qualify.
        cr = self.r.choice([9, 10, 11, 12, 13, 14])
        d = self.rd() or 1
        k = self.r.randrange(14)
        if k == 0:
            self.emit("addi x%d, x%d, %d" % (d, d, self.r.choice([-32, -1, 1, 31, 7])))
        elif k == 1:
            self.emit("li x%d, %d" % (d, self.r.randint(-32, 31)))
        elif k == 2:
            self.emit("lui x%d, %d" % (self.r.choice([r for r in GPR if r != 2]),
                                       self.r.choice([1, 31, 0xfffe0, 0xfffff])))
        elif k == 3:
            self.emit("%s x%d, x%d, %d" % (self.r.choice(["srli", "srai", "slli"]), cr, cr,
                                           self.r.randint(1, 31)))
        elif k == 4:
            self.emit("andi x%d, x%d, %d" % (cr, cr, self.r.randint(-32, 31)))
        elif k == 5:
            self.emit("add x%d, x%d, x%d" % (d, d, self.r.choice(GPR)))
        elif k == 6:
            self.emit("mv x%d, x%d" % (d, self.r.choice(GPR)))
        elif k == 7:
            self.emit("%s x%d, x%d, x%d" % (self.r.choice(["sub", "xor", "or", "and"]), cr, cr,
                                            self.r.choice([8, 9, 10, 11, 12, 13, 14])))
        elif k in (8, 9):
            op = self.r.choice(["clw", "csw"])
            self.emit("%s x%d, %d(c8)" % (op, self.r.choice([8, 9, 10, 11, 12, 13, 14])
                                          if op == "csw" else cr, 4 * self.r.randint(0, 31)))
        elif k == 10:
            op = self.r.choice(["clc", "csc"])
            self.emit("%s c%d, %d(c8)" % (op, self.r.choice([8, 9, 10, 11, 12, 13, 14])
                                          if op == "csc" else cr, 8 * self.r.randint(0, 31)))
        elif k == 11:
            l = self.label()
            self.emit("%s x%d, %s" % (self.r.choice(["beqz", "bnez"]), cr, l))
            self.pending.append([self.r.randint(0, 4), l])
        elif k == 12:
            l = self.label()
            self.emit("cjal c%d, %s" % (self.r.choice([0, 1]), l))
            self.pending.append([self.r.randint(0, 3), l])
        else:
            self.emit("nop")

    # -------------------------------------------------------------- ctxwin
    def ctxwin(self):
        # A dense window for the pipeline-context crosses: AMOs, loads/stores,
        # mul/div, CSR/SCR, SYS, illegal, branches and jumps back to back.
        # The AMO capability and up to two jump targets are set up at the
        # window start, so no address or target set-up sits between them and
        # every class can precede an AMO or a jump.  Jumps and branches land
        # 0-2 operations ahead; every label is placed by the window end.
        tg = self.r.sample(GPR, 3)
        a, targets = tg[0], tg[1:]
        labels = [self.label() for _ in targets]
        self.emit("cincoffset c%d, c8, %d" % (a, self.mem_off(4, misalign_ok=False)))
        for t, l in zip(targets, labels):
            b = self.label()
            self.out.append("%s:" % b)
            self.emit("auipcc c%d, %%cheri_compartment_pccrel_hi(%s)" % (t, l))
            self.emit("cincoffset c%d, c%d, %%cheri_compartment_pccrel_lo(%s)" % (t, t, b))
        free = list(zip(targets, labels))
        local = []
        amos = ["camoswap.w", "camoadd.w", "camoxor.w", "camoand.w", "camoor.w",
                "camomin.w", "camomax.w", "camominu.w", "camomaxu.w"]
        ops = [("amo", 6), ("ls_int", 3), ("ls_cap", 2), ("mul", 2), ("div", 2),
               ("csr", 2), ("scr", 1), ("sys", 2), ("illegal", 1), ("alu_rr", 1),
               ("br", 2), ("j", 3), ("jr", 5)]
        for _ in range(self.r.randint(3, 8)):
            self.avoid = [a] + [t for t, _ in free]
            op = self.r.choices([o for o, _ in ops], [w for _, w in ops])[0]
            if op == "jr" and not free:
                op = "j"
            if op == "amo":
                self.norvc("%s x%d, x%d, (c%d)" % (self.r.choice(amos), self.rd(), self.rs(),
                                                   self.r.choice([a, a, a, 8])))
            elif op == "br":
                l = self.label()
                self.norvc("%s x%d, x%d, %s" % (self.r.choice(["beq", "bne", "blt", "bge",
                                                               "bltu", "bgeu"]),
                                                self.rs(), self.rs(), l))
                local.append([self.r.choice([0, 0, 1, 2]), l])
            elif op == "j":
                l = self.label()
                link = self.r.choice([0, 1, self.rd()])
                s = "cjal c%d, %s" % (0 if link in self.avoid else link, l)
                self.norvc(s) if self.r.random() < 0.5 else self.emit(s)
                local.append([self.r.choice([0, 0, 1, 2]), l])
            elif op == "jr":
                t, l = free.pop(0)
                d = self.r.choice([0, 1, t, self.rd()])
                d = 0 if d in self.avoid and d != t else d
                # cjalr c0, cra is cret and needs a return sentry; link instead.
                d = 1 if t == 1 and d == 0 else d
                if self.r.random() < 0.5:
                    self.norvc("cjalr c%d, 0(c%d)" % (d, t))
                else:
                    self.emit("cjalr c%d, c%d" % (d, t))
                local.append([self.r.choice([0, 0, 1, 2]), l])
            else:
                getattr(self, op)()
            for p in local:
                p[0] -= 1
            for p in [p for p in local if p[0] < 0]:
                self.out.append("%s:" % p[1])
                local.remove(p)
        self.avoid = ()
        for p in local:
            self.out.append("%s:" % p[1])
        for _, l in free:
            self.out.append("%s:" % l)

    # -------------------------------------------------------------- caploop
    # A run-time loop that rebuilds random capability and integer operands
    # from an xorshift32 state each iteration, then applies every capability
    # AMO/store/manipulation instruction to them.  The state lives at save+32
    # so each visit continues the sequence.  Every instruction that can fault
    # is 4 bytes, and tagged operands only ever address the data region.
    def _step(self, s, t):
        for op, sh in (("slli", 13), ("srli", 17), ("slli", 5)):
            self.emit("%s x%d, x%d, %d" % (op, t, s, sh))
            self.emit("xor x%d, x%d, x%d" % (s, s, t))

    def _loop_cap(self, c, s, t, u):
        """Random capability in c<c>: raw bits (tag clear) or derived from the root."""
        raw, done, big, perm = self.label(), self.label(), self.label(), self.label()
        self._step(s, t)
        self.emit("andi x%d, x%d, 3" % (t, s))
        self.emit("beqz x%d, %s" % (t, raw))
        self.emit("andi x%d, x%d, 0x1c" % (t, s))
        self.emit("beqz x%d, %s" % (t, big))
        self.emit("cspecialr c%d, mtdc" % c)
        self.emit("andi x%d, x%d, %d" % (t, s, (DATA_LEN - 1) & ~3))
        self.emit("li x%d, 0x%08x" % (u, DATA))
        self.emit("add x%d, x%d, x%d" % (u, u, t))
        self.emit("csetaddr c%d, c%d, x%d" % (c, c, u))
        self._step(s, t)
        self.emit("srli x%d, x%d, 27" % (t, s))
        self.emit("srl x%d, x%d, x%d" % (u, s, t))
        self.emit("csetbounds c%d, c%d, x%d" % (c, c, u))
        self.emit("j %s" % perm)
        # Base 0, length in [2^31, 2^32): the only way to reach exponent 23
        # (cexp 8) with a tag, since bounds based in DATA cannot exceed 2^31.
        self.out.append("%s:" % big)
        self.emit("cspecialr c%d, mtdc" % c)
        self.emit("csetaddr c%d, c%d, x0" % (c, c))
        self.emit("li x%d, 0x7ffe0000" % t)
        self.emit("and x%d, x%d, x%d" % (u, s, t))
        self.emit("li x%d, 0x80000000" % t)
        self.emit("or x%d, x%d, x%d" % (u, u, t))
        self.emit("csetbounds c%d, c%d, x%d" % (c, c, u))
        self.emit("andi x%d, x%d, %d" % (t, s, (DATA_LEN - 1) & ~3))
        self.emit("li x%d, 0x%08x" % (u, DATA))
        self.emit("add x%d, x%d, x%d" % (u, u, t))
        self.emit("csetaddr c%d, c%d, x%d" % (c, c, u))
        self.out.append("%s:" % perm)
        self._step(s, t)
        skp = self.label()
        self.emit("andi x%d, x%d, 3" % (t, s))
        self.emit("bnez x%d, %s" % (t, skp))
        self.emit("srli x%d, x%d, 8" % (u, s))
        self.emit("candperm c%d, c%d, x%d" % (c, c, u))
        self.out.append("%s:" % skp)
        self.emit("andi x%d, x%d, 0x70" % (t, s))
        self.emit("bnez x%d, %s" % (t, done))
        self.emit("cspecialr c%d, mscratchc" % u)
        self.emit("clc c%d, 24(c%d)" % (u, u))
        self.emit("srli x%d, x%d, 12" % (t, s))
        self.emit("andi x%d, x%d, 15" % (t, t))
        self.emit("csetaddr c%d, c%d, x%d" % (u, u, t))
        self.emit("cseal c%d, c%d, c%d" % (c, c, u))
        self.emit("j %s" % done)
        self.out.append("%s:" % raw)
        self.emit("cspecialr c%d, mtdc" % c)
        self.emit("li x%d, 0x%08x" % (u, DATA + DATA_LEN))
        self.emit("csetaddr c%d, c%d, x%d" % (c, c, u))
        self.emit("csw x%d, 0(c%d)" % (s, c))
        self._step(s, t)
        self.emit("csw x%d, 4(c%d)" % (s, c))
        self.emit("clc c%d, 0(c%d)" % (c, c))
        self.out.append("%s:" % done)

    def _loop_int(self, d, s, t):
        """x<d> = -1 / MIN_INT / MAX_INT / 0 / 1 (1/16 each) or a random-length value."""
        done = self.label()
        self._step(s, t)
        self.emit("andi x%d, x%d, 15" % (t, s))
        for v in (0xffffffff, 0x80000000, 0x7fffffff, 0, 1):
            self.emit("li x%d, 0x%08x" % (d, v))
            self.emit("beqz x%d, %s" % (t, done))
            self.emit("addi x%d, x%d, -1" % (t, t))
        self._step(s, t)
        self.emit("srli x%d, x%d, 27" % (t, s))
        self.emit("srl x%d, x%d, x%d" % (d, s, t))
        self.out.append("%s:" % done)

    @staticmethod
    def _rtype5b(f7, rd, rs1, rs2):
        return ".4byte 0x%08x" % ((f7 << 25) | (rs2 << 20) | (rs1 << 15) | (rd << 7) | 0x5b)

    def caploop(self):
        # x9 count, x10 state, x11/x4 temps, c13 cs1, c14 cs2, x12 rs2, c3 cd, x15 sink
        n, s, t, u, a, b, v = 9, 10, 11, 4, 13, 14, 12
        top = self.label()
        self.emit("cspecialr c%d, mscratchc" % u)
        self.emit("clw x%d, 32(c%d)" % (s, u))
        self.emit("li x%d, %d" % (n, self.r.choice([8, 16, 24])))
        self.out.append("%s:" % top)
        self._loop_cap(a, s, t, u)
        self._loop_cap(b, s, t, u)
        self._loop_int(v, s, t)
        self.emit(".option push")
        self.emit(".option norvc")
        ops = ["camoswap.w", "camoadd.w", "camoxor.w", "camoand.w", "camoor.w",
               "camomin.w", "camomax.w", "camominu.w", "camomaxu.w"]
        for op in self.r.sample(ops, len(ops)):
            self.emit("%s x15, x%d, (c%d)" % (op, v, a))
        self.emit("clr.w x15, (c%d)" % a)
        self.emit("csc.w x15, x%d, (c%d)" % (v, a))
        for op in ("csb", "csh", "csw"):
            self.emit("%s x%d, 0(c%d)" % (op, v, a))
        for op in ("csetaddr", "cincoffset", "csetbounds", "csetboundsexact", "candperm"):
            self.emit("%s c3, c%d, x%d" % (op, a, v))
        self.emit(self._rtype5b(0x16, 3, a, v))   # csethigh
        self.emit(self._rtype5b(0x0a, 3, a, v))   # csetboundsrndn
        for op in ("cseal", "cunseal"):
            self.emit("%s c3, c%d, c%d" % (op, a, b))
        for op in ("csub", "ctestsubset", "csetequalexact"):
            self.emit("%s x15, c%d, c%d" % (op, a, b))
        self.emit("csc c%d, 0(c%d)" % (b, a))
        self.emit(".option pop")
        self.emit("addi x%d, x%d, -1" % (n, n))
        self.emit("bnez x%d, %s" % (n, top))
        self.emit("cspecialr c%d, mscratchc" % u)
        self.emit("csw x%d, 32(c%d)" % (s, u))

    # ------------------------------------------------------------------ body
    CATS = [("alu_ri", 8), ("alu_rr", 8), ("shift", 5), ("bitmanip", 7), ("mul", 5),
            ("div", 4), ("branch", 6), ("jal", 3), ("jalr", 3), ("ls_int", 10),
            ("ls_cap", 6), ("amo", 4), ("csr", 3), ("scr", 2), ("inspect", 6),
            ("modify", 6), ("seal", 3), ("sys", 2), ("illegal", 1), ("compressed", 30),
            ("capamo", 3), ("capmem", 3), ("pccb", 2), ("retp", 0), ("caploop", 0),
            ("ctxwin", 0)]

    def body(self):
        names = [c for c, _ in self.CATS]
        weights = [self.weights.get(c, w) for c, w in self.CATS]
        n = 0
        while n < self.items:
            # Bursts of one category stress back-to-back structural hazards.
            cat = self.r.choices(names, weights)[0]
            for _ in range(self.r.choice([1, 1, 1, 2, 3])):
                getattr(self, cat)()
                n += 1
                for p in self.pending:
                    p[0] -= 1
                for p in [p for p in self.pending if p[0] < 0]:
                    self.out.append("%s:" % p[1])
                    self.pending.remove(p)
        for p in self.pending:
            self.out.append("%s:" % p[1])
        self.pending = []

    # --------------------------------------------------------------- program
    def init_regs(self):
        # c5 = memory root and c6 = sealing root until the very end; x7 = temp.
        for r in [r for r in GPR if r not in (5, 6, 7)] + [7, 6, 5]:
            k = self.r.random()
            if r in (5, 6, 7):
                if k < 0.8:
                    self.emit("li x%d, 0x%08x" % (r, self.val()))
                else:
                    self.emit("auipcc c%d, 0" % r)
            elif k < 0.7:
                self.emit("li x%d, 0x%08x" % (r, self.val()))
            elif k < 0.8:
                self.emit("li x%d, 0x%08x" % (r, DATA + self.r.randrange(0, DATA_LEN, 8)))
                self.emit("csetaddr c%d, c5, x%d" % (r, r))
                self.emit("li x7, %d" % self.r.choice([8, 16, 64, 256, 1000]))
                self.emit("csetbounds c%d, c%d, x7" % (r, r))
            elif k < 0.9:
                self.emit("auipcc c%d, 0" % r)
            else:
                self.emit("li x%d, %d" % (r, self.r.randint(0, 15)))
                self.emit("csetaddr c%d, c6, x%d" % (r, r))

    def program(self, iters):
        o = self.out
        e = self.emit
        o.append('.section .text.init,"ax"')
        o.append(".globl _start")
        o.append("_start:")
        e("cspecialr c6, mscratchc")       # sealing root
        e("cspecialr c5, mtdc")            # memory root
        e("li x7, 0x%08x" % SAVE)
        e("csetaddr c7, c5, x7")
        e("li x9, 64")
        e("csetbounds c7, c7, x9")
        e("li x9, 0x%08x" % MMIO)
        e("csetaddr c9, c5, x9")
        e("csc c9, 16(c7)")
        e("csc c6, 24(c7)")               # sealing root, for derived capabilities
        e("csw x0, 40(c7)")
        e("csw x0, 44(c7)")
        e("csw x0, 48(c7)")
        e("li x10, 0x%08x" % (((self.seed * 2654435761) & 0x7fffffff) | 1))
        e("csw x10, 32(c7)")              # caploop xorshift state (c9 must survive)
        e("cspecialw mscratchc, c7")
        o.append(".Ltv:")
        e("auipcc c7, %cheri_compartment_pccrel_hi(trap_handler)")
        e("cincoffset c7, c7, %cheri_compartment_pccrel_lo(.Ltv)")
        e("cspecialw mtcc, c7")
        e("li x7, 3")
        e("csw x7, 0x100(c9)")            # enable random instr/data errors
        e("csw x0, 0x108(c9)")            # unmask all interrupt lines
        e("li x7, -1")
        e("csrw mie, x7")
        e("csrsi mstatus, 8")
        e("li x7, 0x%08x" % DATA)
        e("csetaddr c8, c5, x7")
        e("li x7, %d" % DATA_LEN)
        e("csetboundsexact c8, c8, x7")
        e("li x9, %d" % iters)
        e("cspecialr c7, mscratchc")
        e("csw x9, 56(c7)")
        self.init_regs()
        e("j body_loop")

        # Trap handler (error-exempt page).  Counters: save+40 irq, +44 retry, +48 skip.
        o.append(".balign 4")
        o.append("trap_handler:")
        e("cspecialrw c2, mscratchc, c2")
        e("csc c5, 0(c2)")
        e("csc c6, 8(c2)")
        e("csrr x5, mcause")
        e("bltz x5, .Lirq")
        e("addi x6, x5, -1")
        e("beqz x6, .Lretry")
        e("addi x6, x5, -5")
        e("beqz x6, .Lretry")
        e("addi x6, x5, -7")
        e("beqz x6, .Lretry")
        e("cspecialr c6, mepcc")
        e("cincoffset c6, c6, 4")
        e("cspecialw mepcc, c6")
        e("clw x6, 48(c2)")
        e("addi x6, x6, 1")
        e("csw x6, 48(c2)")
        e("j .Lret")
        o.append(".Lretry:")
        e("clw x6, 44(c2)")
        e("addi x6, x6, 1")
        e("csw x6, 44(c2)")
        e("j .Lret")
        o.append(".Lirq:")
        e("clw x6, 40(c2)")
        e("addi x6, x6, 1")
        e("csw x6, 40(c2)")
        e("clc c6, 16(c2)")
        e("li x5, 0x3ffff")
        e("csw x5, 0x104(c6)")
        o.append(".Lret:")
        e("clc c5, 0(c2)")
        e("clc c6, 8(c2)")
        e("cspecialrw c2, mscratchc, c2")
        e("mret")

        # Checksum and report.  Data-region loads may still be retried by the handler.
        o.append("finish:")
        # No interrupts from here on: the register fold borrows mscratchc and
        # contains no trapping instruction, the data fold may still retry.
        e("csrci mstatus, 8")
        e("cspecialrw c14, mscratchc, c14")
        e("li x15, 0x12345678")
        for r in [r for r in GPR if r != 14] + [8, 14]:
            if r == 14:
                e("cspecialr c13, mscratchc")
                r = 13
            e("rori x15, x15, 27")
            e("add x15, x15, x%d" % r)
            for g in ["cgettag", "cgetperm", "cgetbase", "cgetlen", "cgettype"]:
                e("%s x14, c%d" % (g, r))
                e("sh1add x15, x15, x14")
        e("cspecialr c7, mtdc")
        e("li x9, 0x%08x" % SAVE)
        e("csetaddr c7, c7, x9")
        e("li x9, 64")
        e("csetbounds c7, c7, x9")
        e("cspecialw mscratchc, c7")
        e("cmove c10, c8")
        e("li x11, %d" % (DATA_LEN // 8))
        o.append(".Lsum:")
        e("clw x12, 0(c10)")
        e("clw x13, 4(c10)")
        e("clc c14, 0(c10)")
        e("cgettag x14, c14")
        e("rori x15, x15, 27")
        e("add x15, x15, x12")
        e("xor x15, x15, x13")
        e("sh1add x15, x15, x14")
        e("cincoffset c10, c10, 8")
        e("addi x11, x11, -1")
        e("bnez x11, .Lsum")
        e("clc c9, 16(c7)")
        e("cincoffset c9, c9, 0x200")      # UART
        o.append(".Lmsg:")
        e("auipcc c10, %cheri_compartment_pccrel_hi(msg)")
        e("cincoffset c10, c10, %cheri_compartment_pccrel_lo(.Lmsg)")
        e("cjal c1, puts")
        e("mv x12, x15")
        e("cjal c1, puthex")
        o.append(".Lmsg2:")
        e("auipcc c10, %cheri_compartment_pccrel_hi(msg2)")
        e("cincoffset c10, c10, %cheri_compartment_pccrel_lo(.Lmsg2)")
        e("cjal c1, puts")
        for off in (40, 44, 48):
            e("clw x12, %d(c7)" % off)
            e("cjal c1, puthex")
            e("li x13, 32")
            e("csb x13, 0(c9)")
        e("li x13, 10")
        e("csb x13, 0(c9)")
        e("li x13, 0xff")
        e("csb x13, 0(c9)")
        o.append(".Lhang: j .Lhang")
        # puts(c10), puthex(x12); both clobber x13-x15
        o.append("puts:")
        e("clbu x13, 0(c10)")
        e("beqz x13, 1f")
        e("csb x13, 0(c9)")
        e("cincoffset c10, c10, 1")
        e("j puts")
        o.append("1:  cret")
        o.append("puthex:")
        e("li x14, 8")
        o.append("2:")
        e("srli x13, x12, 28")
        e("slli x12, x12, 4")
        e("addi x13, x13, 48")
        e("li x15, 58")
        e("blt x13, x15, 3f")
        e("addi x13, x13, 39")
        o.append("3:")
        e("csb x13, 0(c9)")
        e("addi x14, x14, -1")
        e("bnez x14, 2b")
        e("cret")
        o.append('msg: .asciz "STRESS_CHK="')
        o.append('msg2: .asciz " irq/retry/skip="')

        o.append('.section .text.body,"ax"')
        o.append("body_loop:")
        self.body()
        e("cspecialr c15, mscratchc")
        e("clw x14, 56(c15)")
        e("addi x14, x14, -1")
        e("csw x14, 56(c15)")
        e("beqz x14, 1f")
        e("j body_loop")
        o.append("1:  j finish")

        o.append('.section .data.stress,"aw"')
        for _ in range(DATA_LEN // 4):
            o.append("    .4byte 0x%08x" % self.val())
        o.append("    .space %d" % SCRATCH_LEN)
        return "\n".join(o) + "\n"


LDS = """SECTIONS
{
  . = 0x80000000;
  .text :
  {
    . = 0x80000080;
    *(.text.init)
    ASSERT(ABSOLUTE(.) <= 0x%x, "init/handler overflows into the save area");
    . = 0x%x;
    *(.text.body)
    ASSERT(ABSOLUTE(.) <= 0x%x, "body overflows into the data region");
  }
  . = 0x%x;
  .data : { *(.data.stress) }
}
""" % (SAVE, BODY, DATA, DATA)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--items", type=int, default=3000)
    ap.add_argument("--iters", type=int, default=4)
    ap.add_argument("--wfi", action="store_true", help="include WFI (needs INTR_RATE)")
    ap.add_argument("--weight", action="append", default=[], metavar="CAT=W",
                    help="override a category weight, e.g. capamo=40")
    ap.add_argument("--out", required=True, help="output .S path")
    ap.add_argument("--ld", required=True, help="output linker script path")
    a = ap.parse_args()
    w = {k: int(v) for k, v in (x.split("=") for x in a.weight)}
    g = Gen(a.seed, a.items, a.wfi, w)
    with open(a.out, "w") as f:
        f.write(g.program(a.iters))
    with open(a.ld, "w") as f:
        f.write(LDS)


if __name__ == "__main__":
    main()
