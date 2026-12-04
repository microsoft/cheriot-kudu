# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# LSF-MINUTES: 90
# Fetch mutant (was fchmut1_*/run.tcl): from-reset BMC of the
# instruction-fetch consistency checks (check/fetch.sv) plus the C_Fetch*
# non-vacuity covers, trace length 20, 40 min. Results in res.txt.
set mode normal
source @RUNDIR@/common.tcl
load {+define+E2E_NO_MULPROD}
reset ~rst_ni
set covs {}; foreach c [get_property_list -include {type cover}] { if {[string match *C_Fetch* $c]} { lappend covs $c } }
set props {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p]} continue
  if {![regexp {\.(Fetch_Iss[01]|Inv_G_F(S0D|Ir0D|Ir1D))$} $p]} { assert -disable $p; continue }
  lappend props $p
}
set out [open $D/res.txt w]
puts $out "NPROPS [llength $props] NCOV [llength $covs]"; flush $out
set_max_trace_length 20
set_prove_time_limit 40m
set_engine_mode {B K Ht}
prove -property [concat $covs $props]
foreach p [concat $covs $props] {
  set st [get_property_info $p -list status]
  puts $out [format "%-14s %4s %s" $st [get_property_info $p -list min_length] $p]; flush $out
  if {$st eq "cex"} {
    if {[catch {
      visualize -violation -property $p -new_window
      regsub -all {[^A-Za-z0-9_.]} $p _ f
      visualize -save -vcd $D/$f.vcd -force
    } e]} { puts $out "VCDERR $p $e" }
  }
}
close $out
exit
