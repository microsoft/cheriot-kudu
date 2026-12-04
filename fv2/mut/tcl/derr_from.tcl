# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# LSF-MINUTES: 600
# Batch 4 under E2E_DERR, deep hunt (was mut4_*/runD3 and, for the
# baseline, runD4): cover Act_<a> (20 min), then BMC the non-Inv asserts
# matching pre(<a>) or Special_State_Mcause with "prove -from Act_<a>",
# i.e. starting at the end of the Act witness (found traces include it as a
# prefix), length 30, 40 min. <a> is this mutant, or $E2E_MUT_ACT_FROM
# (another mutant of the batch, whose act/pre are used): run on orig with
# E2E_MUT_ACT_FROM=k002_storecause etc. for the baseline, where any cex is
# a harness problem. Results in derr_from.txt (derr_from_<a>.txt).
set mode derr
source @RUNDIR@/common.tcl
set a $m
set fname derr_from.txt
set hdr "MUTANT $m FROM"
if {[info exists ::env(E2E_MUT_ACT_FROM)] && $::env(E2E_MUT_ACT_FROM) ne ""} {
  set a $::env(E2E_MUT_ACT_FROM)
  mutsrc $a
  set fname derr_from_$a.txt
  set hdr "BASELINE $m from $a"
}
load {+define+E2E_NO_MULPROD}
reset ~rst_ni
cover -name Act_$a $act
set props {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p] || [string match *Inv_* $p]} { assert -disable $p; continue }
  if {[regexp $pre $p] || [string match *Special_State_Mcause* $p]} { lappend props $p }
}
set c [lsearch -inline -glob [get_property_list -include {type cover}] *Act_$a]
set out [open $D/$fname w]
puts $out "$hdr NPROPS [llength $props] start [::tcl::clock::seconds]"; flush $out
set_max_trace_length 30
set_engine_mode {B K Ht}
set_prove_time_limit 20m
set t0 [::tcl::clock::seconds]
if {[catch { prove -property [list $c] } e]} { puts $out "ERR $e" }
rec $out $c [expr {[::tcl::clock::seconds]-$t0}]
if {[get_property_info $c -list status] eq "covered"} {
  set_prove_time_limit 40m
  set t0 [::tcl::clock::seconds]
  if {[catch { prove -property $props -from $c } e]} { puts $out "ERR $e" }
  set dt [expr {[::tcl::clock::seconds]-$t0}]
  set ncex 0
  foreach p $props {
    set st [get_property_info $p -list status]
    if {$st eq "cex"} { incr ncex; rec $out $p $dt } else { puts $out [format "%-14s %4s %s" $st [get_property_info $p -list min_length] $p] }
  }
  puts $out "NCEX $ncex end [::tcl::clock::seconds]"
} else { puts $out "NOACT end [::tcl::clock::seconds]" }
close $out
exit
