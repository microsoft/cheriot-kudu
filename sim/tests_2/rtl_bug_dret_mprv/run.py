#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""rtl_bug_dret_mprv directed test.

Checks two Debug spec 1.0 rules that 0.13.2 does not have (bug_logs_3.md,
"Debug spec 1.0 compatibility"):
  DS10-1  dret to a privilege below M clears mstatus.MPRV
  DS10-2  dcsr.ebreaks is hardwired to 0 on a hart without S-mode

Random debug requests drive the sequence in debug_rom.S:
  entry 1: set MPRV, dcsr.prv = U, dret (the program then runs in U mode)
  entry 2: record mstatus/dcsr, set MPRV, dcsr.prv = M, dret
  entry 3: record mstatus/dcsr, clear MPRV, write dcsr.ebreaks = 1, read back
  R1  control: MPRV was set before the dret to U
  R2  after the dret to U, MPRV reads 0 and dcsr.prv reads U   (DS10-1)
  R3  control: after the dret to M, MPRV is still set
  R4  dcsr.ebreaks reads 0 after writing 1                     (DS10-2)

With a -cov build, sim/fcov AssertDretMprv and AssertDcsrFixedFields check
the same rules on every dret and dcsr write.

Runs: the CHERIoT program on simv at PMODE=1, with and without wait states,
and the RV32 program on simv32 and on simv at PMODE=0.

Expected: PASS once the DS10-1/DS10-2 fix in rtl/cs_registers.sv is in.

Run from anywhere: ./run.py [--build <dir with simv/simv32>] [--work <new dir>]
(see ../common/kudu_test.py and sim/testplan/direct_tests.md).
"""

import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "common"))
from kudu_test import Run, Test, DLY_ALL3, T1M, main  # noqa: E402

DBG = ["+DBG_REQ_RATE=4", "+DBGROM=debug_rom"] + T1M

TEST = Test(
    "rtl_bug_dret_mprv", [],
    [Run("cheri_default", "simv", "cheri", ["+PMODE=1"] + DBG, est=3),
     Run("cheri_waits", "simv", "cheri", ["+PMODE=1"] + DBG + DLY_ALL3, est=3),
     Run("rv32", "simv32", "rv32", ["+PMODE=0"] + DBG, est=3),
     Run("pmode0", "simv", "rv32", ["+PMODE=0"] + DBG, est=3)],
    r"DRET MPRV PASS failures=0 cases=4",
    [(r"DRET MPRV R2 ", "DS10-1"), (r"DRET MPRV R4 ", "DS10-2")])

if __name__ == "__main__":
    sys.exit(main([TEST]))
