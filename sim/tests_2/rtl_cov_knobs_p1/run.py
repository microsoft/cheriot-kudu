#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""rtl_cov_knobs_p1 directed coverage test (PMODE=1).

Exercises at PMODE=1 what the cfg1 campaign never reached there:
  K  clear/set every cpuctrl bit (cg_isa_csr cp_cpuctrl_*), with traffic
     while each bit is clear: tsafe_en (cg_ma_lsu cp_tsafe_en off), pdt_en
     (cg_ma_if cp_pdt_en off, x_jal_pdt_off), alt_en and ra_pdt_en
     (cp_alt_en / cp_ra_pdt_en off), dcache_en (cg_ma_dcache cp_enable,
     cp_enable_access off, cp_disable_valid_lines drop)
  S  misaligned word/half accesses over two cached words
     (cp_unaligned_two_matches)
  F  loads accepted behind an in-flight sc.w and misaligned load
     (x_inflight_fwd sc/unal x miss)
  W  WFI with mstatus.TW = 1 in M-mode and U-mode (cg_ma_issue cp_sysctl_tw,
     x_wfi_tw)
Runs: default; data grant waits up to 15 (cg_ma_top cp_dbus_gnt_delay d8up);
+BOOT_ADDR with nonzero low bits (cp_boot_addr other; the core only uses
boot_addr[31:8], so the reset PC is unchanged).

Expected on HEAD: PASS, "KNOB PASS fails=0".

Run from anywhere: ./run.py [--build <dir with simv/simv32>] [--work <new dir>]
(see ../common/kudu_test.py and sim/testplan/direct_tests.md).
"""

import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "common"))
from kudu_test import Run, Test, T1M, main  # noqa: E402

ARGS = ["+PMODE=1", "+INTR_RATE=3"] + T1M
VARIANTS = (("default", []),
            ("gnt15", ["+DATA_GNT_WMAX=15", "+DATA_RESP_WMAX=5"]),
            ("boot40", ["+BOOT_ADDR=80000040"]))

TEST = Test(
    "rtl_cov_knobs_p1",
    [],
    [Run(v, "simv", "cheri", ARGS + d, est=15) for v, d in VARIANTS],
    r"^KNOB PASS fails=0 ")

if __name__ == "__main__":
    sys.exit(main([TEST]))
