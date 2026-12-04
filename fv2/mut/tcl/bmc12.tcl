# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# LSF-MINUTES: 300
# Batches 1 and 2, pass 1 (was mutrun.tcl): from-reset BMC of every non-Inv
# assert, trace length 12, 20 min. Results in res.txt.
set mode normal
source @RUNDIR@/common.tcl
load {+define+E2E_NO_MULPROD}
reset ~rst_ni
set props {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p] || [string match *Inv_* $p]} { assert -disable $p; continue }
  lappend props $p
}
set out [open $D/res.txt w]
puts $out "MUTANT $m NPROPS [llength $props] start [::tcl::clock::seconds]"; flush $out
set_max_trace_length 12
set_prove_time_limit 20m
set_engine_mode {B K Ht}
prove -property $props
set ncex 0
foreach p $props {
  set st [get_property_info $p -list status]
  if {$st eq "cex"} { incr ncex; puts $out [format "cex %4s %s" [get_property_info $p -list min_length] $p] }
}
puts $out "NCEX $ncex end [::tcl::clock::seconds]"
close $out
exit
