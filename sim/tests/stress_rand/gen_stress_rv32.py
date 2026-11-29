#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Generate a self-checking random RV32IMACB stress program for kudu (+PMODE=0).

The legacy-mode counterpart of gen_stress.py: all 32 integer registers, plain
loads/stores/AMOs with integer base registers, and "sweep" blocks that run one
instruction with every (rs1, rs2) register pair.  The trap handler
(mtvec/mepc/mscratch) and debug_rom_rv32.S are transparent, so the checksum on
the UART must be identical for every stimulus configuration of one program.

  * Bus errors (mcause 1/5/7) are retried, interrupts are acknowledged, every
    other exception skips the faulting instruction (always 4 bytes long).
  * Every memory access goes to the data region with a freshly loaded base,
    except LR/SC, which may also target the scratch region outside the
    checksum, and the optional "wild" category (--wild weight), whose
    accesses use arbitrary base values: those go to unmapped space (the access
    fault is skipped; only faults with mtval in DRAM are retried) or to the
    unused, error-free pad at 0x8000_0000..0x8000_007f.  x31 receives values that differ between runs (mcycle, SC
    results, ...) and is immediately overwritten with a constant.
"""
import argparse
import random

SAVE = 0x80000F00
BODY = 0x80001000
DATA = 0x80030000
DATA_LEN = 2048
SCRATCH = DATA + DATA_LEN
SCRATCH_LEN = 256
MMIO = 0x83800000
DRAM = 0x80000000
# Address ranges the testbench decodes (DRAM, TSRAM/MMIO/UART, debug ROM, UART
# alias); a wild access must lie entirely outside them, or inside PAD.
MAPPED = [(DRAM, 0x80080000), (0x83000000, 0x84000000), (0x84000000, 0x88000000),
          (0x10000000, 0x10010000)]
PAD = (DRAM, 0x80000080)       # unused, never gets random errors

REGS = list(range(1, 32))
SPECIAL_VALS = [0, 1, 0xffffffff, 0x80000000, 0x7fffffff, 2, 0xfffffffe, 0x80000001,
                0x0000ffff, 0xffff0000, 0x55555555, 0xaaaaaaaa, 31, 32]

BM_RR = ["sh1add", "sh2add", "sh3add", "andn", "orn", "xnor", "max", "maxu", "min", "minu",
         "rol", "ror", "clmul", "clmulh", "clmulr", "bclr", "bext", "binv", "bset"]
BM_UN = ["clz", "ctz", "cpop", "sext.b", "sext.h", "zext.h", "orc.b", "rev8"]
BM_RI = ["rori", "bclri", "bexti", "binvi", "bseti"]
ALU_RR = ["add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and"]
MULDIV = ["mul", "mulh", "mulhsu", "mulhu", "div", "divu", "rem", "remu"]
BRANCH = ["beq", "bne", "blt", "bge", "bltu", "bgeu"]
AMO = ["amoswap.w", "amoadd.w", "amoxor.w", "amoand.w", "amoor.w", "amomin.w", "amomax.w",
       "amominu.w", "amomaxu.w"]
SWEEP_OPS = BM_RR + ALU_RR + MULDIV + BRANCH + AMO + ["sc.w", "sw", "sh", "sb"]


class Gen:
    def __init__(self, seed, items, sweeps, wfi, wild=0, waw=0, retp=0, weights=None):
        self.r = random.Random(seed)
        self.weights = weights or {}
        self.wild_w = wild
        self.waw_w = waw
        self.retp_w = retp
        self.items = items
        self.sweeps = sweeps
        self.wfi = wfi
        self.out = []
        self.lab = 0
        self.pending = []
        self.avoid = ()     # registers rd() must not return (ctxwin set-up)

    def label(self):
        self.lab += 1
        return ".L%d" % self.lab

    def emit(self, s):
        self.out.append("    " + s)

    def norvc(self, s):
        self.emit(".option push")
        self.emit(".option norvc")
        self.emit(s)
        self.emit(".option pop")

    def rd(self):
        pool = [r for r in REGS if r not in self.avoid] if self.avoid else REGS
        return 0 if self.r.random() < 0.03 else self.r.choice(pool)

    def rs(self):
        return self.r.choice(REGS + [0])

    def val(self):
        k = self.r.random()
        if k < 0.35:
            return self.r.choice(SPECIAL_VALS)
        if k < 0.5:
            return self.r.randint(0, 64)
        if k < 0.75:
            n = self.r.randint(1, 32)
            return (1 << (n - 1)) | self.r.getrandbits(n - 1)
        return self.r.getrandbits(32)

    def sink(self, s):
        """Run s (whose x31 result is nondeterministic) and discard the result."""
        self.emit(s)
        self.emit("li x31, 0x%08x" % self.r.getrandbits(32))

    def daddr(self, align):
        return DATA + self.r.randrange(0, DATA_LEN - 8, align)

    # ------------------------------------------------------------ categories
    def li(self):
        self.emit("li x%d, 0x%08x" % (self.r.choice(REGS), self.val()))

    def alu_ri(self):
        op = self.r.choice(["addi", "slti", "sltiu", "xori", "ori", "andi", "lui", "auipc",
                            "slli", "srli", "srai"])
        d = self.rd()
        if op in ("lui", "auipc"):
            self.emit("%s x%d, %d" % (op, d, self.r.getrandbits(20)))
        elif op in ("slli", "srli", "srai"):
            self.emit("%s x%d, x%d, %d" % (op, d, self.rs(), self.r.randint(0, 31)))
        else:
            imm = self.r.choice([0, 1, -1, 2047, -2048, self.r.randint(-2048, 2047)])
            self.emit("%s x%d, x%d, %d" % (op, d, self.rs(), imm))

    def alu_rr(self):
        self.emit("%s x%d, x%d, x%d" % (self.r.choice(ALU_RR), self.rd(), self.rs(), self.rs()))

    def bitmanip(self):
        k = self.r.random()
        if k < 0.55:
            self.emit("%s x%d, x%d, x%d" % (self.r.choice(BM_RR), self.rd(), self.rs(), self.rs()))
        elif k < 0.8:
            self.emit("%s x%d, x%d" % (self.r.choice(BM_UN), self.rd(), self.rs()))
        else:
            self.emit("%s x%d, x%d, %d" % (self.r.choice(BM_RI), self.rd(), self.rs(),
                                           self.r.choice([0, 1, 31, self.r.randint(0, 31)])))

    def muldiv(self):
        self.emit("%s x%d, x%d, x%d" % (self.r.choice(MULDIV), self.rd(), self.rs(), self.rs()))

    def branch(self):
        l = self.label()
        self.emit("%s x%d, x%d, %s" % (self.r.choice(BRANCH), self.rs(), self.rs(), l))
        self.pending.append([self.r.randint(0, 4), l])

    def jal(self):
        l = self.label()
        self.emit("jal x%d, %s" % (self.r.choice([0, 1, 1, 5] + REGS), l))
        self.pending.append([self.r.randint(0, 3), l])

    def jalr(self):
        l = self.label()
        t = self.r.choice(REGS[:-1])         # not x31: the issue-slot filler writes it
        imm = self.r.choice([0, 0, -1, 1, 2, 3, -2, 6, 2047, -2048, self.r.randint(-2048, 2047)])
        off = self.r.choice([0, 0, 1]) - imm
        a = self.label()
        self.out.append("%s:" % a)
        self.emit("auipc x%d, %%pcrel_hi(%s%+d)" % (t, l, off))
        self.emit("addi x%d, x%d, %%pcrel_lo(%s)" % (t, t, a))
        if self.r.random() < 0.5:
            self.norvc("addi x31, x31, 1")      # vary the issue slot of the jump
        d = self.r.choice([0, 1, 1, 5, t] + REGS)
        if imm == 0 and self.r.random() < 0.5:
            self.emit("jalr x%d, x%d" % (d, t) if d else "jr x%d" % t)   # c.jr/c.jalr
        else:
            self.norvc("jalr x%d, %d(x%d)" % (d, imm, t))
        self.pending.append([self.r.randint(0, 3), l])

    def mem(self):
        b = self.r.choice(REGS)
        imm = self.r.choice([0, 0, 4, -4, 2047, -2048, self.r.randint(-2048, 2047)])
        ld = self.r.random() < 0.5
        op, sz = self.r.choice([("lb", 1), ("lh", 2), ("lw", 4), ("lbu", 1), ("lhu", 2)] if ld
                               else [("sb", 1), ("sh", 2), ("sw", 4)])
        a = self.daddr(sz)
        mis = sz > 1 and self.r.random() < 0.06
        if mis:
            a += self.r.randint(1, sz - 1)
        self.emit("li x%d, 0x%08x" % (b, (a - imm) & 0xffffffff))
        s = "%s x%d, %d(x%d)" % (op, self.rd() if ld else self.rs(), imm, b)
        self.norvc(s) if mis else self.emit(s)

    def amo(self):
        t = self.r.choice(REGS[:-1])
        if self.r.random() < 0.3:
            a, b, d = self.r.sample([r for r in REGS[:-1] if r != t], 3)
            self.emit("li x%d, 0x%08x" % (t, self.daddr(4)))
            l = self.label()
            self.out.append("%s:" % l)
            self.emit("lr.w x%d, (x%d)" % (a, t))
            self.emit("addi x%d, x%d, %d" % (b, a, self.r.randint(-100, 100)))
            self.emit("sc.w x%d, x%d, (x%d)" % (d, b, t))
            self.emit("bnez x%d, %s" % (d, l))
        elif self.r.random() < 0.2:
            self.emit("li x%d, 0x%08x" % (t, SCRATCH + self.r.randrange(0, SCRATCH_LEN, 4)))
            if self.r.random() < 0.5:
                self.sink("lr.w x31, (x%d)" % t)
            else:
                self.sink("sc.w x31, x%d, (x%d)" % (self.rs(), t))
        else:
            self.emit("li x%d, 0x%08x" % (t, self.daddr(4)))
            self.emit("%s x%d, x%d, (x%d)" % (self.r.choice(AMO), self.rd(), self.rs(), t))

    def csr(self):
        k = self.r.random()
        if k < 0.35:
            c = self.r.choice(["misa", "mhartid", "mvendorid", "marchid", "mimpid"])
            self.emit("csrr x%d, %s" % (self.rd(), c))
        elif k < 0.7:
            self.sink("csrr x31, %s" % self.r.choice(["mcycle", "minstret", "mcycleh",
                                                      "minstreth", "mstatus", "mcause",
                                                      "mtval", "mip", "mie", "mepc"]))
        elif k < 0.95:
            self.sink("%s x31, %s, x%d" % (self.r.choice(["csrrw", "csrrs", "csrrc"]),
                                           self.r.choice(["mcycle", "minstret", "mtval"]),
                                           self.rs()))
        else:
            self.norvc("csrrw x0, cycle, x%d" % self.rs())

    def sys(self):
        ch = ["ecall", "ebreak", "fence", "fence.i"]
        if self.wfi:
            ch.append("wfi")
        self.norvc(self.r.choice(ch))

    def illegal(self):
        self.emit(".4byte 0x%08x" % self.r.choice([0x0000000b, 0xfe000033, 0x0000707f,
                                                   0x0000005b]))

    def compressed(self):
        cr = self.r.choice(range(8, 16))
        d = self.r.choice(REGS)
        k = self.r.randrange(12)
        if k == 0:
            self.emit("addi x%d, x%d, %d" % (d, d, self.r.choice([-32, -1, 1, 31, 7])))
        elif k == 1:
            self.emit("li x%d, %d" % (d, self.r.randint(-32, 31)))
        elif k == 2:
            self.emit("lui x%d, %d" % (self.r.choice([r for r in REGS if r != 2]),
                                       self.r.choice([1, 31, 0xfffe0, 0xfffff])))
        elif k == 3:
            self.emit("%s x%d, x%d, %d" % (self.r.choice(["srli", "srai", "slli"]), cr, cr,
                                           self.r.randint(1, 31)))
        elif k == 4:
            self.emit("andi x%d, x%d, %d" % (cr, cr, self.r.randint(-32, 31)))
        elif k == 5:
            self.emit("add x%d, x%d, x%d" % (d, d, self.r.choice(REGS)))
        elif k == 6:
            self.emit("mv x%d, x%d" % (d, self.r.choice(REGS)))
        elif k == 7:
            self.emit("%s x%d, x%d, x%d" % (self.r.choice(["sub", "xor", "or", "and"]), cr, cr,
                                            self.r.choice(range(8, 16))))
        elif k in (8, 9):
            b = self.r.choice([r for r in range(8, 16) if r != cr])
            o = 4 * self.r.randint(0, 31)
            self.emit("li x%d, 0x%08x" % (b, self.daddr(4) & ~0x7f))
            self.emit("%s x%d, %d(x%d)" % (self.r.choice(["lw", "sw"]), cr, o, b))
        elif k == 10:
            l = self.label()
            self.emit("%s x%d, %s" % (self.r.choice(["beqz", "bnez"]), cr, l))
            self.pending.append([self.r.randint(0, 4), l])
        else:
            l = self.label()
            self.emit("%s %s" % (self.r.choice(["j", "jal"]), l))
            self.pending.append([self.r.randint(0, 3), l])

    def wval(self):
        """A base/data value: half by operand size (0..32 bits), half by operand class."""
        if self.r.random() < 0.5:
            n = self.r.randint(0, 32)
            return 0 if n == 0 else (1 << (n - 1)) | self.r.getrandbits(n - 1)
        k = self.r.randrange(7)
        if k == 5:
            return self.r.randint(2, 0x7ffffffe)
        if k == 6:
            return self.r.randint(0x80000001, 0xfffffffe)
        return [0, 1, 0xffffffff, 0x80000000, 0x7fffffff][k]

    @staticmethod
    def wild_ok(ea, n):
        lo, hi = ea, ea + n
        if PAD[0] <= lo and hi <= PAD[1]:
            return True
        return hi <= 0x100000000 and all(hi <= a or lo >= b for a, b in MAPPED)

    def wild(self):
        """Load/store/AMO with an arbitrary base value; the access faults or hits PAD."""
        k = self.r.random()
        if k < 0.45:
            ld = self.r.random() < 0.5
            op, sz = self.r.choice([("lb", 1), ("lh", 2), ("lw", 4), ("lbu", 1), ("lhu", 2)]
                                   if ld else [("sb", 1), ("sh", 2), ("sw", 4)])
            b = self.r.choice(REGS + [0])
            imms = [0, 1, -1, -2048, 2047, self.r.randint(-2047, -2), self.r.randint(2, 2046)]
            cop = None
        elif k < 0.6:
            op, sz = self.r.choice([("lw", 4), ("sw", 4)])
            ld = op == "lw"
            if self.r.random() < 0.5:
                b, top, cop = self.r.randrange(8, 16), 124, "c." + op
            else:
                b, top, cop = 2, 252, "c.%ssp" % op
            imms = [0, top, 4 * self.r.randint(1, top // 4 - 1)]
        else:
            op = self.r.choice(AMO + ["lr.w", "sc.w"])
            ld, sz, cop = False, 4, None
            b = self.r.choice(REGS + [0])
            imms = [0]
        for _ in range(40):
            v = 0 if b == 0 else self.wval()
            imm = self.r.choice(imms)
            ea = (v + imm) & 0xffffffff
            if self.wild_ok(ea, sz) and not (op == "sc.w" and ea < PAD[1] and ea >= PAD[0]):
                break
        else:
            return
        if b:
            self.emit("li x%d, 0x%08x" % (b, v))
        s = self.r.choice(REGS + [0])
        if not ld and s not in (0, b):
            self.emit("li x%d, 0x%08x" % (s, self.wval()))
        if cop:
            d = self.r.randrange(8, 16) if cop in ("c.lw", "c.sw") else self.r.choice(REGS)
            if cop in ("c.lw", "c.sw") or cop == "c.swsp":
                if not ld and d != b:
                    self.emit("li x%d, 0x%08x" % (d, self.wval()))
            if cop == "c.lwsp" and d == 0:
                d = 1
            if cop in ("c.lw", "c.sw"):
                self.emit("%s x%d, %d(x%d)" % (cop, d, imm, b))
            else:
                self.emit("%s x%d, %d(x2)" % (cop, d, imm))
            self.emit(".2byte 0x0001")           # c.nop: the trap handler skips 4 bytes
        elif op in ("lr.w", "sc.w"):
            self.sink("lr.w x31, (x%d)" % b if op == "lr.w" else
                      "sc.w x31, x%d, (x%d)" % (s, b))
        elif op in AMO:
            self.emit("%s x%d, x%d, (x%d)" % (op, self.rd(), s, b))
        else:
            self.norvc("%s x%d, %d(x%d)" % (op, self.rd() if ld else s, imm, b))

    def waw(self):
        """Back-to-back writes to one register (mixed latency), then maybe a reader."""
        r = self.r.choice(REGS[15:-1] if self.r.random() < 0.7 else REGS[:-1])
        for _ in range(self.r.randint(2, 4)):
            k = self.r.randrange(5)
            if k == 0:
                self.emit("addi x%d, x%d, %d" % (r, self.rs(), self.r.randint(-2048, 2047)))
            elif k == 1:
                self.emit("%s x%d, x%d, x%d" % (self.r.choice(MULDIV[:4]), r, self.rs(), self.rs()))
            elif k == 2:
                b = self.r.choice([x for x in REGS[:-1] if x != r])
                self.emit("li x%d, 0x%08x" % (b, self.daddr(4)))
                self.emit("lw x%d, 0(x%d)" % (r, b))
            elif k == 3:
                self.emit("lui x%d, %d" % (r, self.r.getrandbits(20)))
            else:
                self.emit("%s x%d, x%d, x%d" % (self.r.choice(ALU_RR), r, r, self.rs()))
        if self.r.random() < 0.6:
            self.emit("%s x%d, x%d, x%d" % (self.r.choice(ALU_RR), self.rd(), r, self.rs()))

    def retp(self):
        """An ra-predicted return (no redirect flush), so the jump is still in
        EX/WB while the target's instructions, stalled on a load/mul/div, sit in IR."""
        l1, l2, a = self.label(), self.label(), self.label()
        t = self.r.choice([x for x in REGS[:-1] if x not in (1, 5, 6, 7)])
        dep = self.r.choice([5, 6, 7])
        self.out.append("%s:" % a)
        self.emit("auipc x1, %%pcrel_hi(%s)" % l1)
        self.emit("addi x1, x1, %%pcrel_lo(%s)" % a)
        b = self.label()
        self.out.append("%s:" % b)
        self.emit("auipc x%d, %%pcrel_hi(%s)" % (t, l2))
        self.emit("addi x%d, x%d, %%pcrel_lo(%s)" % (t, t, b))
        for _ in range(self.r.randint(3, 8)):
            self.emit("addi x31, x31, %d" % self.r.randint(-32, 31))
        k = self.r.randrange(4)
        if k == 0:
            self.emit("li x%d, 0x%08x" % (dep, self.daddr(4)))
            self.emit("lw x%d, 0(x%d)" % (dep, dep))
        elif k == 1:
            self.emit("%s x%d, x%d, x%d" % (self.r.choice(MULDIV[:4]), dep, self.rs(), self.rs()))
        elif k == 2:
            self.emit("%s x%d, x%d, x%d" % (self.r.choice(MULDIV[4:]), dep, self.rs(), self.rs()))
        if self.r.random() < 0.5:
            self.norvc("addi x31, x31, 1")      # vary the issue slot of the return
        rf = self.r.randrange(4)
        if rf == 0:
            self.emit("ret")
        elif rf == 1:
            self.norvc("jalr x0, 0(x1)")
        elif rf == 2:
            self.emit("jalr x1")                # c.jalr ra
        else:
            self.norvc("jalr x1, 0(x1)")
        self.emit("j %s" % l2)                  # reached only after c.jalr/jalr x1 returns
        self.out.append("%s:" % l1)
        for slot in range(2):
            k = self.r.randrange(10) if slot else self.r.choice([0, 0, 0, 1, 2, 3, 4, 5, 6, 7])
            if k == 0:
                self.emit("%s x%d, x%d, %s" % (self.r.choice(BRANCH), dep, self.rs(), l2))
            elif k == 1:
                self.emit("fence")
            elif k == 2:
                self.emit("%s x%d, x%d, x%d" % (self.r.choice(ALU_RR), 31, dep, self.rs()))
            elif k == 3:
                self.emit("li x%d, 0x%08x" % (6 if dep != 6 else 7, self.daddr(4)))
                self.emit("lw x31, 0(x%d)" % (6 if dep != 6 else 7))
            elif k == 4:
                self.emit("%s x31, x%d, x%d" % (self.r.choice(MULDIV[:4]), dep, self.rs()))
            elif k == 5:
                self.emit("%s x31, x%d, x%d" % (self.r.choice(MULDIV[4:]), dep, self.rs()))
            elif k == 6:
                self.emit("jalr x0, 0(x%d)" % t if self.r.random() < 0.5 else "jr x%d" % t)
                break
            elif k == 7:
                self.emit("j %s" % l2)
                break
            elif k == 8:
                self.emit("%s x%d, x%d, x%d" % (self.r.choice(ALU_RR), dep, dep, self.rs()))
            else:
                self.emit("addi x31, x%d, 1" % dep)
        self.out.append("%s:" % l2)

    # ---------------------------------------------------------------- sweeps
    def ctxwin(self):
        """A dense window for the pipeline-context crosses.

        AMOs, loads/stores, mul/div, CSR, SYS, illegal, branches and jumps
        run back to back.  The data base register and up to two jump targets
        are set up at the window start, so no address or target set-up sits
        between them and every class can precede an AMO or a jump.  Jumps and
        branches land 0-2 operations ahead; every label is placed by the
        window end.  Only --weight ctxwin=N enables it.
        """
        b, t1, t2 = self.r.sample(REGS[:-1], 3)     # not x31: sink() writes it
        targets = [t1, t2]
        labels = [self.label() for _ in targets]
        self.emit("li x%d, 0x%08x" % (b, DATA + self.r.randrange(256, DATA_LEN - 256, 8)))
        for t, l in zip(targets, labels):
            a = self.label()
            self.out.append("%s:" % a)
            self.emit("auipc x%d, %%pcrel_hi(%s)" % (t, l))
            self.emit("addi x%d, x%d, %%pcrel_lo(%s)" % (t, t, a))
        free = list(zip(targets, labels))
        local = []
        ops = [("amo", 6), ("mem", 4), ("muldiv", 4), ("csr", 2), ("sys", 2),
               ("illegal", 1), ("alu_rr", 1), ("br", 2), ("j", 3), ("jr", 5)]
        for _ in range(self.r.randint(3, 8)):
            self.avoid = [b] + [t for t, _ in free]
            op = self.r.choices([o for o, _ in ops], [w for _, w in ops])[0]
            if op == "jr" and not free:
                op = "j"
            if op == "amo":
                self.norvc("%s x%d, x%d, (x%d)" % (self.r.choice(AMO), self.rd(), self.rs(), b))
            elif op == "mem":
                ld = self.r.random() < 0.5
                o, sz = self.r.choice([("lb", 1), ("lh", 2), ("lw", 4), ("lbu", 1), ("lhu", 2)]
                                      if ld else [("sb", 1), ("sh", 2), ("sw", 4)])
                imm = self.r.randrange(-256, 248, sz)
                mis = sz > 1 and self.r.random() < 0.06
                imm += self.r.randint(1, sz - 1) if mis else 0
                s = "%s x%d, %d(x%d)" % (o, self.rd() if ld else self.rs(), imm, b)
                self.norvc(s) if mis else self.emit(s)
            elif op == "br":
                l = self.label()
                self.norvc("%s x%d, x%d, %s" % (self.r.choice(BRANCH), self.rs(), self.rs(), l))
                local.append([self.r.choice([0, 0, 1, 2]), l])
            elif op == "j":
                l = self.label()
                d = self.r.choice([0, 1, self.rd()])
                s = "jal x%d, %s" % (0 if d in self.avoid else d, l)
                self.norvc(s) if self.r.random() < 0.5 else self.emit(s)
                local.append([self.r.choice([0, 0, 1, 2]), l])
            elif op == "jr":
                t, l = free.pop(0)
                d = self.r.choice([0, 1, t, self.rd()])
                d = 0 if d in self.avoid and d != t else d
                if self.r.random() < 0.5:
                    self.norvc("jalr x%d, 0(x%d)" % (d, t))
                else:
                    self.emit("jalr x%d, x%d" % (d, t) if d else "jr x%d" % t)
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

    def sweep(self, op):
        pairs = [(a, b) for a in range(32) for b in range(32)]
        self.r.shuffle(pairs)
        for a, b in pairs:
            if op in BRANCH:
                l = self.label()
                self.emit("%s x%d, x%d, %s" % (op, a, b, l))
                self.out.append("%s:" % l)
            elif op in AMO or op in ("sw", "sh", "sb", "sc.w"):
                if a == 0:
                    continue
                if op == "sc.w":
                    self.emit("li x%d, 0x%08x" % (a, SCRATCH + self.r.randrange(0, SCRATCH_LEN, 4)))
                    self.sink("sc.w x31, x%d, (x%d)" % (b, a))
                elif op in AMO:
                    self.emit("li x%d, 0x%08x" % (a, self.daddr(4)))
                    self.emit("%s x%d, x%d, (x%d)" % (op, self.rd(), b, a))
                else:
                    self.emit("li x%d, 0x%08x" % (a, self.daddr(4)))
                    self.emit("%s x%d, 0(x%d)" % (op, b, a))
            else:
                self.emit("%s x%d, x%d, x%d" % (op, self.rd(), a, b))
            if self.r.random() < 0.15:
                self.li()

    CATS = [("li", 6), ("alu_ri", 8), ("alu_rr", 8), ("bitmanip", 10), ("muldiv", 6),
            ("branch", 6), ("jal", 2), ("jalr", 4), ("mem", 12), ("amo", 5), ("csr", 3),
            ("sys", 2), ("illegal", 1), ("compressed", 25)]

    def body(self):
        cats = (self.CATS + ([("wild", self.wild_w)] if self.wild_w else [])
                + ([("waw", self.waw_w)] if self.waw_w else [])
                + ([("retp", self.retp_w)] if self.retp_w else [])
                + ([("ctxwin", 0)] if self.weights.get("ctxwin") else []))
        names = [c for c, _ in cats]
        weights = [self.weights.get(c, w) for c, w in cats]
        sweep_at = sorted(self.r.sample(range(self.items), self.sweeps))
        n = 0
        while n < self.items:
            while sweep_at and sweep_at[0] <= n:
                sweep_at.pop(0)
                for p in self.pending:
                    self.out.append("%s:" % p[1])
                self.pending = []
                self.sweep(self.r.choice(SWEEP_OPS))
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
    def program(self, iters):
        o, e = self.out, self.emit
        o.append('.section .text.init,"ax"')
        o.append(".globl _start")
        o.append("_start:")
        e("li x7, 0x%08x" % SAVE)
        e("sw x0, 40(x7)")
        e("sw x0, 44(x7)")
        e("sw x0, 48(x7)")
        e("li x9, %d" % iters)
        e("sw x9, 56(x7)")
        e("csrw mscratch, x7")
        e("la x7, trap_handler")
        e("csrw mtvec, x7")
        e("li x9, 0x%08x" % MMIO)
        e("li x7, 3")
        e("sw x7, 0x100(x9)")            # enable random instr/data errors
        e("sw x0, 0x108(x9)")            # unmask all interrupt lines
        e("li x7, -1")
        e("csrw mie, x7")
        e("csrsi mstatus, 8")
        for r in REGS:
            e("li x%d, 0x%08x" % (r, self.val()))
        e("j body_loop")

        o.append(".balign 4")
        o.append("trap_handler:")
        e("csrrw x2, mscratch, x2")
        e("sw x5, 0(x2)")
        e("sw x6, 4(x2)")
        e("csrr x5, mcause")
        e("bltz x5, .Lirq")
        e("addi x6, x5, -1")
        e("beqz x6, .Lretry")
        for c in (5, 7):
            e("addi x6, x5, -%d" % c)
            e("beqz x6, .Lacc")
        o.append(".Lskip:")
        e("csrr x6, mepc")
        e("addi x6, x6, 4")
        e("csrw mepc, x6")
        e("lw x6, 48(x2)")
        e("addi x6, x6, 1")
        e("sw x6, 48(x2)")
        e("j .Lret")
        # Random bus errors only hit DRAM; a fault anywhere else is a wild access.
        o.append(".Lacc:")
        e("csrr x6, mtval")
        e("srli x6, x6, 19")
        e("li x5, 0x%x" % (DRAM >> 19))
        e("bne x6, x5, .Lskip")
        o.append(".Lretry:")
        e("lw x6, 44(x2)")
        e("addi x6, x6, 1")
        e("sw x6, 44(x2)")
        e("j .Lret")
        o.append(".Lirq:")
        e("lw x6, 40(x2)")
        e("addi x6, x6, 1")
        e("sw x6, 40(x2)")
        e("li x5, 0x%08x" % MMIO)
        e("li x6, 0x3ffff")
        e("sw x6, 0x104(x5)")
        o.append(".Lret:")
        e("lw x5, 0(x2)")
        e("lw x6, 4(x2)")
        e("csrrw x2, mscratch, x2")
        e("mret")

        o.append("finish:")
        e("csrci mstatus, 8")
        e("li x31, 0x12345678")
        for r in range(1, 31):
            e("rori x31, x31, 27")
            e("add x31, x31, x%d" % r)
        e("li x10, 0x%08x" % DATA)
        e("li x11, %d" % (DATA_LEN // 4))
        o.append(".Lsum:")
        e("lw x12, 0(x10)")
        e("rori x31, x31, 27")
        e("add x31, x31, x12")
        e("addi x10, x10, 4")
        e("addi x11, x11, -1")
        e("bnez x11, .Lsum")
        e("li x9, 0x%08x" % (MMIO + 0x200))
        e("la x10, msg")
        e("jal x1, puts")
        e("mv x12, x31")
        e("jal x1, puthex")
        e("la x10, msg2")
        e("jal x1, puts")
        e("li x7, 0x%08x" % SAVE)
        for off in (40, 44, 48):
            e("lw x12, %d(x7)" % off)
            e("jal x1, puthex")
            e("li x13, 32")
            e("sb x13, 0(x9)")
        e("li x13, 10")
        e("sb x13, 0(x9)")
        e("li x13, 0xff")
        e("sb x13, 0(x9)")
        o.append(".Lhang: j .Lhang")
        o.append("puts:")
        e("lbu x13, 0(x10)")
        e("beqz x13, 1f")
        e("sb x13, 0(x9)")
        e("addi x10, x10, 1")
        e("j puts")
        o.append("1:  ret")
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
        e("sb x13, 0(x9)")
        e("addi x14, x14, -1")
        e("bnez x14, 2b")
        e("ret")
        o.append('msg: .asciz "STRESS_CHK="')
        o.append('msg2: .asciz " irq/retry/skip="')

        o.append('.section .text.body,"ax"')
        o.append("body_loop:")
        self.body()
        # The loop counter lives in the save area; x30/x31 are restored after use.
        e("li x31, 0x%08x" % SAVE)
        e("sw x30, 60(x31)")
        e("lw x30, 56(x31)")
        e("addi x30, x30, -1")
        e("sw x30, 56(x31)")
        e("bnez x30, 1f")
        e("lw x30, 60(x31)")
        e("j finish")
        o.append("1:")
        e("lw x30, 60(x31)")
        e("j body_loop")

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
    ap.add_argument("--iters", type=int, default=2)
    ap.add_argument("--sweeps", type=int, default=3, help="all-register-pair sweep blocks")
    ap.add_argument("--wfi", action="store_true", help="include WFI (needs INTR_RATE)")
    ap.add_argument("--wild", type=int, default=0,
                    help="weight of the wild-base-address memory category (0 = off)")
    ap.add_argument("--waw", type=int, default=0,
                    help="weight of the back-to-back same-rd write category (0 = off)")
    ap.add_argument("--retp", type=int, default=0,
                    help="weight of the ra-predicted return category (0 = off)")
    ap.add_argument("--weight", action="append", default=[], metavar="CAT=W",
                    help="override a base category weight, e.g. amo=20")
    ap.add_argument("--out", required=True)
    ap.add_argument("--ld", required=True)
    a = ap.parse_args()
    w = {k: int(v) for k, v in (x.split("=") for x in a.weight)}
    g = Gen(a.seed, a.items, a.sweeps, a.wfi, a.wild, a.waw, a.retp, w)
    with open(a.out, "w") as f:
        f.write(g.program(a.iters))
    with open(a.ld, "w") as f:
        f.write(LDS)


if __name__ == "__main__":
    main()
