#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Generates cases_hr_gen.S (functions fwd_seq and lrsc_ctx) for
rtl_cov_hr_holes.

fwd_seq (case 80): a store and a dcache-hit load of x6, 0..3 nops, then a
consumer of x6: SC/AMOADD data, LR/SC address, or an illegal JALR/branch/
load that still reads x6, so the consumer sits in IR0 or IR1 while x6 is
forwarded from the LS pipeline (FC_MA_ISSUE x_fwd_producer_consumer
ls x atomic, ls x bad). The load hits by store bypass or, after 4 nops, by
the line the store filled.

lrsc_ctx (case 81): for every ordered pair (X, Y) of IR categories (ALU, LOCAL, LS, MULT, DIV,
JAL, JALR) and every kind below, emits an LR.W (no pad) and an SC.W (one
nop pad) followed by the pair, so that the pair sits in IR0/IR1 while the
LR/SC waits in lsu_if DLY1/DLY1_WGNT or for its LSU response
(FC_MA_CONTEXT x_ir_special_ex, AMO rows):
  plain  X Y X Y                      none, plus random irq / debug runs
  err0   illegal X, Y                 ir0_err
  err1   X, illegal Y                 ir1_err
  cerr   faulting load, LR/SC, X Y X Y  commit_error
  dbg    MMIO halt request, LR/SC, X Y X Y  debug
Illegal JAL/MULT/DIV use x17 (illegal only under PMODE=1; harmless under
PMODE=0). Registers: x5 LR/SC rd, x6 ALU, x7 MULT/DIV, x13 faulting
address, x14 buffer, x10/x11/x12/x15 JALR targets.

Usage: ./gen_cases_hr.py > cases_hr_gen.S
"""

CATS = ["ALU", "LOCAL", "LS", "MULT", "DIV", "JAL", "JALR"]
ILLEGAL = {
    "ALU": 0xfe000033,    # OP, funct7 0x7f
    "LS": 0x00007003,     # LOAD, funct3 111
    "LOCAL": 0x00002063,  # BRANCH, funct3 010
    "JALR": 0x00001067,   # JALR, funct3 001
    "JAL": 0x004008ef,    # jal x17, +4
    "MULT": 0x020008b3,   # mul x17, x0, x0
    "DIV": 0x020048b3,    # div x17, x0, x0
}
JREGS = [10, 11, 12, 15]
KINDS = ["plain", "err0", "err1", "cerr", "dbg"]
FWD_CONSUMERS = [
    ("sc_rs2", "AMO(3, 7, 6, 14)"),
    ("amoadd_rs2", "AMO(0, 7, 6, 14)"),
    ("lr_rs1", "AMO(2, 7, 0, 6)"),
    ("sc_rs1", "AMO(3, 7, 5, 6)"),
    ("bad_jalr", ".word 0x00031067"),   # jalr funct3 001, rs1 x6
    ("bad_branch", ".word 0x00632063"), # branch funct3 010, rs1/rs2 x6
    ("bad_load", ".word 0x00037003"),   # load funct3 111, rs1 x6
]


def emit_fwd(out):
    out += [
        ".balign 64",
        "// The buffer holds its own address: x6 is a valid LR/SC address on",
        "// RV32; under PMODE=1 it is untagged and the LR/SC traps (skipped).",
        "fwd_seq:",
        "    PTRADD(2, 2, -128)",
        "    MOVP(14, 2)",
        "    li x5, 0",
    ]
    for name, insn in FWD_CONSUMERS:
        for warm in (0, 1):
            for align in (0, 1):
                for k in range(4):
                    out.append("// fwd %s warm=%d align=%d nops=%d" % (name, warm, align, k))
                    out.append(".balign 8")
                    out += ["    nop"] * align
                    out.append("    STW(14, 0, 14)")
                    out += ["    nop"] * (4 * warm)
                    out.append("    LDW(6, 0, 14)")
                    out += ["    nop"] * k
                    out.append("    " + insn)
    out += ["    PTRADD(2, 2, 128)", "    li x10, 0x5a5a", "    RET", ""]


def body(kind, x, y):
    if kind == "err0":
        return [(x, True), (y, False)]
    if kind == "err1":
        return [(x, False), (y, True)]
    return [(x, False), (y, False), (x, False), (y, False)]


def emit_seq(out, n, kind, x, y, pad):
    items = body(kind, x, y)
    pre, lines, jr = [], [], 0
    for k, (cat, bad) in enumerate(items):
        lbl = "hq%d_%d" % (n, k)
        if bad:
            lines.append("    .word 0x%08x" % ILLEGAL[cat])
        elif cat == "ALU":
            lines.append("    addi x6, x6, 1")
        elif cat == "LOCAL":
            lines += ["    bne x0, x0, %s" % lbl, "%s:" % lbl]
        elif cat == "LS":
            lines.append("    LDW(0, 64, 14)")
        elif cat == "MULT":
            lines.append("    mul x7, x6, x6")
        elif cat == "DIV":
            lines.append("    div x7, x6, x6")
        elif cat == "JAL":
            lines += ["    JMP(%s)" % lbl, "%s:" % lbl]
        elif cat == "JALR":
            r = JREGS[jr]
            jr += 1
            pre.append("    LAC(%d, %s)" % (r, lbl))
            lines += ["    JR(%d)" % r, "%s:" % lbl]
    out.append("// %d: %s %s/%s %s" % (n, kind, x, y, "sc+nop" if pad else "lr"))
    out += pre
    if kind == "cerr":
        out.append("    LDW(7, 0, 13)")
    elif kind == "dbg":
        out += ["    li x5, 1", "    STW(5, 0x140, 8)"]
    out.append("    AMO(3, 5, 6, 14)" if pad else "    AMO(2, 5, 0, 14)")
    if pad:
        out.append("    nop")
    out += lines


def main():
    out = [
        "// Copyright Microsoft Corporation",
        "// Licensed under the Apache License, Version 2.0, see LICENSE for details.",
        "// SPDX-License-Identifier: Apache-2.0",
        "// Generated by gen_cases_hr.py; do not edit. See the generator.",
        "// fwd_seq and lrsc_ctx return 0x5a5a in x10. Clobbers x5-x7, x10-x15",
        "// (and x17 under PMODE=0).",
        "",
    ]
    emit_fwd(out)
    out += [
        ".balign 64",
        "lrsc_ctx:",
        "    PTRADD(2, 2, -128)",
        "    MOVP(14, 2)",
        "    li x13, 0x90000000",
        "    MKPTR(13, 13)",
        "    li x6, 3",
    ]
    n = 0
    for kind in KINDS:
        for x in CATS:
            for y in CATS:
                for pad in (0, 1):
                    emit_seq(out, n, kind, x, y, pad)
                    n += 1
    out += ["    PTRADD(2, 2, 128)", "    li x10, 0x5a5a", "    RET", ""]
    print("\n".join(out))


if __name__ == "__main__":
    main()
