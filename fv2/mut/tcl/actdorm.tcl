# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# LSF-MINUTES: 480
# Batches 3 and 4 (was tmpl_mut3.tcl / tmpl_mut4.tcl), for one mutant:
#  pass 1: from-reset BMC of every non-Inv assert plus an activation cover
#          Act_<m> = $act (the mutated logic produces a value different from
#          the fix), length 20, 30 min -> bmc.txt;
#  pass 2: the stage-2 2-induction step (free state, every assert assumed
#          for 2 cycles, checked at length 3) on Dorm_<m> = !Act and on the
#          asserts matching $pre, 15 min each -> step.txt. Every assert
#          step-passes and is proven on the real RTL, so any cex is due to
#          the mutant; a Dorm_ step-pass means the mutant is dormant.
# E2E_MUT_DORM_FIRST=1 stops pass 2 as soon as Dorm_ is step-proven (was
# mut4_*/runA2, used for k051). E2E_IERR=1 runs both passes under the
# instruction-bus-error model (was ierr_20261129_180457/k013).
set mode normal
source @RUNDIR@/common.tcl
set dormFirst [expr {[info exists ::env(E2E_MUT_DORM_FIRST)] && $::env(E2E_MUT_DORM_FIRST)}]

# ---- pass 1: BMC from reset
load {+define+E2E_NO_MULPROD}
reset ~rst_ni
cover -name Act_$m $act
set props {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p] || [string match *Inv_* $p]} { assert -disable $p; continue }
  lappend props $p
}
set c [lsearch -inline -glob [get_property_list -include {type cover}] *Act_$m]
set out [open $D/bmc.txt w]
puts $out "MUTANT $m BMC NPROPS [llength $props] start [::tcl::clock::seconds]"; flush $out
set_max_trace_length 20
set_prove_time_limit 30m
set_engine_mode {B K Ht}
set t0 [::tcl::clock::seconds]
if {[catch { prove -property [concat [list $c] $props] } e]} { puts $out "ERR $e" }
set dt [expr {[::tcl::clock::seconds]-$t0}]
rec $out $c $dt
set ncex 0
foreach p $props { if {[get_property_info $p -list status] eq "cex"} { incr ncex; rec $out $p $dt } }
puts $out "NCEX $ncex end [::tcl::clock::seconds]"; close $out

# ---- pass 2: induction step
load {}
step_setup
assert -name Dorm_$m "!($act)"
set all [all_asserts]
set mine [lsearch -all -inline -glob $all *Dorm_$m]
set dp [lindex $mine 0]
foreach p $all { if {[regexp $pre $p]} { lappend mine $p } }
assume -from_assert $all -bound 2
set out [open $D/step.txt w]
puts $out "MUTANT $m STEP NPROPS [llength $mine] of [llength $all] start [::tcl::clock::seconds]"; flush $out
set_max_trace_length 3
set_prove_time_limit 15m
set_engine_mode {B Hp N AM}
set ncex 0
foreach p $mine {
  if {[catch {
    assert -enable $p
    set t0 [::tcl::clock::seconds]
    prove -property $p
    rec $out $p [expr {[::tcl::clock::seconds]-$t0}]
    set st [get_property_info $p -list status]
    if {$st eq "cex"} { incr ncex }
    if {$dormFirst && $p eq $dp && $st eq "proven"} { puts $out "DORMANT (Dorm step-proven)"; flush $out; break }
  } e]} { puts $out "ERR $p $e"; flush $out }
}
puts $out "STEPNCEX $ncex end [::tcl::clock::seconds]"; close $out
exit
