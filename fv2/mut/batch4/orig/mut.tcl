# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# orig: Baseline: the unmutated RTL (no mut.diff).
# Act_orig shows the modelled event is reachable (was act(orig) in
# tmpl_derr.tcl / tmpl_rvk.tcl). pre is unused by derr_bmc/rvk_bmc.
if {$mode eq "rvk"} {
  set act "dut.ls_pipeline_i.trvk_en_o && dut.ls_pipeline_i.trvk_clrtag_o"
} else {
  set act "data_rvalid_i && data_err_i"
}
set pre {^$}
