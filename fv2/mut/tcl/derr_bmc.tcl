# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# LSF-MINUTES: 600
# Batch 4 under E2E_DERR (data-bus errors modelled, spec out_derr; was
# mut4_*/tmpl_derr.tcl). BMC only (pass 2 needs invariants extended for this
# model): from-reset BMC of Act_<m>, the *Cov_Derr* non-vacuity covers and every
# non-Inv assert, length 20, 60 min. orig = the unmutated RTL (baseline).
# Results in derr_bmc.txt.
set mode derr
source @RUNDIR@/common.tcl
load {+define+E2E_NO_MULPROD}
reset ~rst_ni
cover -name Act_$m $act
set props {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p] || [string match *Inv_* $p]} { assert -disable $p; continue }
  lappend props $p
}
set c [lsearch -inline -glob [get_property_list -include {type cover}] *Act_$m]
set covs [lsearch -all -inline -glob [get_property_list -include {type cover}] *Cov_Derr*]
set out [open $D/derr_bmc.txt w]
puts $out "MUTANT $m BMC NPROPS [llength $props] start [::tcl::clock::seconds]"; flush $out
set_max_trace_length 20
set_prove_time_limit 60m
set_engine_mode {B K Ht}
set t0 [::tcl::clock::seconds]
if {[catch { prove -property [concat [list $c] $covs $props] } e]} { puts $out "ERR $e" }
set dt [expr {[::tcl::clock::seconds]-$t0}]
rec $out $c $dt
foreach q $covs { rec $out $q $dt }
set ncex 0
foreach p $props { if {[get_property_info $p -list status] eq "cex"} { incr ncex; rec $out $p $dt } }
puts $out "NCEX $ncex end [::tcl::clock::seconds]"; close $out
exit
