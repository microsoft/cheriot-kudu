# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# LSF-MINUTES: 600
# Batch 4 under E2E_DERR, focused BMC (was mut4_*/runD2): Act_<m> plus only
# the non-Inv asserts matching $pre or Special_State_Mcause, length 24,
# 40 min, so the engines reach deeper than in derr_bmc. Results in
# derr_focus.txt.
set mode derr
source @RUNDIR@/common.tcl
load {+define+E2E_NO_MULPROD}
reset ~rst_ni
cover -name Act_$m $act
set props {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p] || [string match *Inv_* $p]} { assert -disable $p; continue }
  if {[regexp $pre $p] || [string match *Special_State_Mcause* $p]} { lappend props $p }
}
set c [lsearch -inline -glob [get_property_list -include {type cover}] *Act_$m]
set out [open $D/derr_focus.txt w]
puts $out "MUTANT $m FOCUS NPROPS [llength $props] start [::tcl::clock::seconds]"; flush $out
foreach p $props { puts $out "  prop $p" }; flush $out
set_max_trace_length 24
set_prove_time_limit 40m
set_engine_mode {B K Ht}
set t0 [::tcl::clock::seconds]
if {[catch { prove -property [concat [list $c] $props] } e]} { puts $out "ERR $e" }
set dt [expr {[::tcl::clock::seconds]-$t0}]
rec $out $c $dt
set ncex 0
foreach p $props {
  set st [get_property_info $p -list status]
  if {$st eq "cex"} { incr ncex; rec $out $p $dt } else { puts $out [format "%-14s %4s %s" $st [get_property_info $p -list min_length] $p] }
}
puts $out "NCEX $ncex end [::tcl::clock::seconds]"; close $out
exit
