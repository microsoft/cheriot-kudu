#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""rtl_cov_step_trap directed test (coverage, no KUDU id).

Single-steps onto trapping instructions. Debug Spec 0.13.2 4.5.1: the trap is
taken and the hart re-enters debug mode before the first handler instruction,
so the step halt reports dcsr.cause STEP (4), dpc = handler, and mcause/mepc of
the trap; the handler then runs once (no stepping, the ROM stops at it).
Closes the zero-hit stepped trap classes of x_step_trap and cp_step_mcause in
sim/fcov/kudu_fcov_issue.sv (LSU commit errors, fetch errors, mode errors,
ebreak, CHERI faults).

Cases (framework, debug ROM and mailbox of rtl_bug_step_ebreak_cause):
  40 load access fault        45 ebreak with ebreakm = 0  (3)
  41 store access fault (7)   46 dret outside debug mode  (2, mode error)
  42 AMO access fault   (7)   47 U-mode mret              (2, mode error)
  43 misaligned AMO     (6)   48 U-mode ecall             (8)
  44 fetch access fault (1)   49 U-mode load access fault (5)
  CHERIoT only (mcause 0x1c unless noted): 50 load out of bounds, 51 store
  without permission, 52 load via untagged cap, 53 cjr to untagged cap,
  54 PCC-bounds fetch fault, 55 misaligned clc (4), 56 misaligned csc (6).
Access faults use the unmapped address 0x9000_0000.

Runs (+DBGROM=debug_rom): rv32 (simv32), cheriot (simv +PMODE=0, rv32
program), cheri (simv +PMODE=1), each also with debug-style memory delays.
Expected on HEAD: PASS, "DBGT DONE fails=0".

Run from anywhere: ./run.py [--build <dir with simv/simv32>] [--work <new dir>]
(see ../common/kudu_test.py and sim/testplan/direct_tests.md).
"""

import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "common"))
from kudu_test import Run, Test, DLY_DBG, main  # noqa: E402

ARGS = ["+DBGROM=debug_rom", "+TIMEOUT=2000000"]
# est: measured CPU seconds of a -cov build (17 CHERIoT cases vs 10 RV32 ones)
HW = (("rv32", "simv32", "rv32", [], 75),
      ("cheriot", "simv", "rv32", ["+PMODE=0"], 75),
      ("cheri", "simv", "cheri", ["+PMODE=1"], 160))

TEST = Test(
    "rtl_cov_step_trap",
    [],
    [Run(hw + ("" if not d else "_delayed"), sim, flavour, pm + ARGS + d, est=est)
     for hw, sim, flavour, pm, est in HW for d in ([], DLY_DBG)],
    r"^DBGT DONE fails=0$")

if __name__ == "__main__":
    sys.exit(main([TEST]))
