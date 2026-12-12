#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""rtl_bug_minstret_count: KUDU-019, minstret counts retired instructions.

Eight cases read minstret around a fixed sequence and check the difference:
csrw minstret, a mixed sequence (branches in a loop, mul/div, loads/stores,
jal, fence, fence.i, AMO), a faulting load followed by younger branches,
ecall, 20 branches issued behind a divide, an AMO whose read faults,
mcountinhibit.IR, and compressed instructions. The faulting load and AMO
use +DATA_ERR_ADDR; the delayed runs let the younger branches issue before
the fault is seen.

Expected on HEAD: PASS (bug fixed).

Run from anywhere: ./run.py [--build <dir with simv/simv32>] [--work <new dir>]
(see ../common/kudu_test.py and sim/testplan/direct_tests.md).
"""

import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "common"))
from kudu_test import DLY_DATA, Run, Test, main  # noqa: E402

ARGS = ["+DATA_ERR_ADDR=8003d000", "+TIMEOUT=200000"]

TEST = Test(
    "rtl_bug_minstret_count", ["KUDU-019"],
    [Run("rv32", "simv32", "asm", ARGS),
     Run("rv32_delayed", "simv32", "asm", ARGS + DLY_DATA),
     Run("pmode0_delayed", "simv", "asm", ["+PMODE=0"] + ARGS + DLY_DATA)],
    r"^MINSTRET COUNT PASS", [(r"^MINSTRET COUNT FAIL", "KUDU-019")])

if __name__ == "__main__":
    sys.exit(main([TEST]))
