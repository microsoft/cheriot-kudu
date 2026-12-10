#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""rtl_cov_step_rv32 directed test (coverage, no KUDU id).

RV32 (PMODE=0 and simv32) debug cases that the RV32 stimulus never reached
(sim/fcov/kudu_fcov_issue.sv); the CHERIoT runs hit them through step_exec,
rtl_bug_halt_step_cause and clc/csc faults:
  80 stepped M-mode ecall               (cp_step_mcause ecall_m)
  81 stepped misaligned LR.W            (cp_step_mcause load_misalign)
  82 stepped illegal instruction        (x_step_trap illegal/on)
  83 illegal instruction in debug mode  (x_trap_dm illegal/debug)
  84 load access fault in debug mode    (x_trap_dm cmt_err/debug)
  85 stepped store raising debug_req    (cp_dbg_entry_src step_req)
Framework, debug ROM and mailbox of rtl_cov_step_trap.

Runs (+DBGROM=debug_rom): rv32 (simv32) and cheriot (simv +PMODE=0, rv32
program), each also with debug-style memory delays.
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
# est: CPU seconds of a -cov build (estimate, 6 cases)
HW = (("rv32", "simv32", "rv32", [], 30),
      ("cheriot", "simv", "rv32", ["+PMODE=0"], 30))

TEST = Test(
    "rtl_cov_step_rv32",
    [],
    [Run(hw + ("" if not d else "_delayed"), sim, flavour, pm + ARGS + d, est=est)
     for hw, sim, flavour, pm, est in HW for d in ([], DLY_DBG)],
    r"^DBGT DONE fails=0$")

if __name__ == "__main__":
    sys.exit(main([TEST]))
