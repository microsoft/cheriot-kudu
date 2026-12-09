# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Stage 3a (METHOD.md §6.6): from-reset BMC of the liveness properties
# (check/live.sv) and their covers. Finds early hangs (a dwell counter that
# reaches its bound within the trace length) and gives the Cov_Live_*
# reachability witnesses used to set the bounds. The stage-1/2 asserts are
# disabled (they are proven separately). Instantiate with flow/mkrun.sh.

set fv2Root @FV2@
set D @RUNDIR@
source $fv2Root/flow/stage3_setup.tcl
reset ~rst_ni

set covs  [s3props cover {\.Cov_Live_[A-Za-z0-9_]*$}]
set props [s3props assert {\.Live_[A-Za-z0-9_]*$}]
foreach p [get_property_list -include {type assert}] {
  if {[lsearch -exact $props $p] < 0} { assert -disable $p }
}
set out [open $D/res.txt w]
puts $out "STAGE3 BMC NPROPS [llength $props] NCOV [llength $covs]"; flush $out
set_max_trace_length 24
set_prove_time_limit 120m
set_engine_mode {B K Ht}
set t0 [exec date +%s]
prove -property [concat $covs $props]
set dt [expr {[exec date +%s]-$t0}]
foreach p [concat $covs $props] { s3rec $out $D $p $dt }
close $out
exit
