# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# LSF-MINUTES: 300
# Deep step (was mut3_*/tmpl_k034b.tcl part (a), tmpl_k034deep.tcl):
# k-induction with k = 8, every assert assumed for 7 cycles and checked at
# length 8 (stronger than k = 2, so it still passes on the real RTL), on the
# asserts matching cfg(<tag>,re), limit cfg(<tag>,limit) each. For effects
# that show at the trap or commit several cycles after activation.
# tag = $E2E_MUT_TAG (default "deep"); results in <tag>.txt.
set mode normal
source @RUNDIR@/common.tcl
set tag deep
if {[info exists ::env(E2E_MUT_TAG)] && $::env(E2E_MUT_TAG) ne ""} { set tag $::env(E2E_MUT_TAG) }
load {}
step_setup
set all [all_asserts]
assume -from_assert $all -bound 7
set mine {}
foreach p $all { if {[regexp $cfg($tag,re) $p]} { lappend mine $p } }
set out [open $D/$tag.txt w]
puts $out "MUTANT $m DEEP k=8 NPROPS [llength $mine] start [::tcl::clock::seconds]"; flush $out
set_max_trace_length 8
set_prove_time_limit $cfg($tag,limit)
set_engine_mode {B Hp N AM}
foreach p $mine {
  if {[catch {
    assert -enable $p
    set t0 [::tcl::clock::seconds]
    prove -property $p
    rec $out $p [expr {[::tcl::clock::seconds]-$t0}]
  } e]} { puts $out "ERR $p $e"; flush $out }
}
puts $out "DEEP end [::tcl::clock::seconds]"; close $out
exit
