# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# LSF-MINUTES: 300
# Batches 1 and 2, pass 2 (was steprun.tcl/steprun3.tcl/steprun4.tcl): the
# stage-2 induction step (METHOD.md 4.7, L0 form: free state, every assert
# assumed for 2 cycles, checked at length 3) on the asserts matching
# cfg(<tag>,re) in mut.tcl. tag = $E2E_MUT_TAG (default "step"); results in
# <tag>.txt. cfg(<tag>,stopat), if set, cuts that signal (the s2mull recipe
# for m3). E2E_MUT_PROPS / E2E_MUT_STOPAT override the regex / stopat.
set mode normal
source @RUNDIR@/common.tcl
set tag step
if {[info exists ::env(E2E_MUT_TAG)] && $::env(E2E_MUT_TAG) ne ""} { set tag $::env(E2E_MUT_TAG) }
if {[info exists ::env(E2E_MUT_PROPS)] && $::env(E2E_MUT_PROPS) ne ""} {
  set re $::env(E2E_MUT_PROPS)
} elseif {[info exists cfg($tag,re)]} {
  set re $cfg($tag,re)
} else { error "no cfg($tag,re) in $mutDir/mut.tcl; set E2E_MUT_PROPS" }
set sa {}
if {[info exists cfg($tag,stopat)]} { set sa $cfg($tag,stopat) }
if {[info exists ::env(E2E_MUT_STOPAT)]} { set sa $::env(E2E_MUT_STOPAT) }
set loadStopat $sa
load {+define+E2E_NO_MULPROD}
step_setup
set all [all_asserts]
set mine {}
foreach p $all { if {[regexp $re $p]} { lappend mine $p } }
set out [open $D/$tag.txt w]
puts $out "MUTANT $m STEP NPROPS [llength $mine] of [llength $all] start [::tcl::clock::seconds]"; flush $out
assume -from_assert $all -bound 2
set_max_trace_length 3
set_prove_time_limit 15m
set_engine_mode {Hp N AM}
set ncex 0
foreach p $mine {
  if {[catch {
    assert -enable $p
    set t0 [::tcl::clock::seconds]
    prove -property $p
    set st [get_property_info $p -list status]
    if {$st eq "cex"} { incr ncex }
    puts $out [format "%-14s %4s %5ds %s" $st [get_property_info $p -list min_length] [expr {[::tcl::clock::seconds]-$t0}] $p]; flush $out
  } e]} { puts $out "ERR $p $e"; flush $out }
}
puts $out "STEPNCEX $ncex end [::tcl::clock::seconds]"
close $out
exit
