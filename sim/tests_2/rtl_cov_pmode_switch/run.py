#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""rtl_cov_pmode_switch directed test (coverage, no KUDU id).

Switches cheri_pmode at run time through the testbench register at
0x8380_0180 (+PMODE=2), in both directions (test.S has the full plan):
  - pmode0 register writes (alu, load, amo, csr, auipc, jal link, mul/div,
    lui, compressed) clear the capability metadata of x1..x15: tag 0,
    high word 0, integer value as expected
  - pmode0 stores clear the memory tag of the slot they write only
  - registers not written in pmode0 and the SCRs (mtcc, mtdc, mscratchc)
    keep their capabilities exactly; mepcc after a pmode0 ecall/mret
  - x16..x31 work in pmode0; mscratch/mtvec/mepc CSRs in pmode0
  - 16 back-to-back toggles: the same auipc encoding is auipc (imm << 12,
    untagged) in pmode0 and auipcc (imm << 11, tagged) in pmode1
Closes cp_mode (to_cheri, to_rv32) in kudu_fcov_top, which is scored only in
the +PMODE=2 (FCOV_SWITCH) coverage database.

Built with the casm flavour (CHERIoT llvm-mc, own link_test.ld). Runs:
default, and with instruction and data wait states.
Expected on HEAD: PASS (needs the one-cycle pmode_mmio delay in
sim/tb/data_mem_model.sv; without it the pmode0 store that sets pmode
completes in pmode1 and takes a CHERI tag fault).

Run from anywhere: ./run.py [--build <dir with simv/simv32>] [--work <new dir>]
(see ../common/kudu_test.py and sim/testplan/direct_tests.md).
"""

import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "common"))
from kudu_test import Run, Test, DLY_ALL3, main  # noqa: E402

ARGS = ["+PMODE=2", "+TIMEOUT=300000"]

TEST = Test(
    "rtl_cov_pmode_switch",
    [],
    [Run("default", "simv", "casm", ARGS, est=10),
     Run("delayed", "simv", "casm", ARGS + DLY_ALL3, est=15)],
    r"^PASS$")

if __name__ == "__main__":
    sys.exit(main([TEST]))
