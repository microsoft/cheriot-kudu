#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""rtl_cov_misc_holes directed test (coverage, no KUDU id).

Closes small zero-hit bins left by the coverage campaign (sim/fcov):
  60 divider ops x divisor {0, 1, -1, 7} with cpuctrl.data_ind_timing off
     and on (x_ind_timing_div, x_div_op_completion early div/rem)
  61 execute triggers on both instructions of an aligned pair
     (cp_brkpt_match both)
  62 trigger on an ebreak with ebreakm (cp_dbg_entry_src trigger_ebreak)
  63-65 MMIO halt request raised 0..15 instructions before an ebreak, a
     triggered nop, or a triggered ebreak (ebreak_req, trigger_req,
     other_multiple); only termination is checked
  66 instruction access fault inside debug mode (x_trap_dm fetch_err/debug)
  67 RV32 only: x16..x31 forwarded without a write reservation
     (cp_fwd_wrsv_r* pair_2)
  70 CHERIoT only: AUIPCC under a PCC with exponent 23
     (cp_auipcc_pcc_cexp exponent_08)
The PMODE=0 debug ROM also does CSRRS/CSRRC (value 0) on dpc/dscratch0/1 on
every entry (x_csr_addr_op set/clear).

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
# est: CPU seconds of a -cov build (estimate)
HW = (("rv32", "simv32", "rv32", [], 60),
      ("cheriot", "simv", "rv32", ["+PMODE=0"], 60),
      ("cheri", "simv", "cheri", ["+PMODE=1"], 60))

TEST = Test(
    "rtl_cov_misc_holes",
    [],
    [Run(hw + ("" if not d else "_delayed"), sim, flavour, pm + ARGS + d, est=est)
     for hw, sim, flavour, pm, est in HW for d in ([], DLY_DBG)],
    r"^DBGT DONE fails=0$")

if __name__ == "__main__":
    sys.exit(main([TEST]))
