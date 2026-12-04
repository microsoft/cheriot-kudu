# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# LSF-MINUTES: 600
# k051 deep hunt under E2E_REVOKE (was mut4_*/runR2). Hazard cover Hz_k051:
# an AMO in IR reads a register with a pending trvk (act of k051_lrschz)
# while a trvk entry is known to clear a tag (stage 1: valid, good, in
# range, tsmap bit set; or stage 2: trvk_clrtag_o). Then BMC the non-Inv
# asserts matching pre(k051_lrschz) "-from Hz_k051", length 30. Run on
# k051_lrschz and on orig (baseline: any cex there is a harness issue).
# Results in rvk_from.txt.
set mode rvk
source @RUNDIR@/common.tcl
mutsrc k051_lrschz
set TV dut.ls_pipeline_i.gen_trvk.cheri_trvk_stage_i
set hz "($act) && dut.cheri_pmode_i && (($TV.clc_valid_q\[1\] && $TV.cap_good_q\[1\] && $TV.range_ok_q\[1\] && $TV.tsmap_rdata_i\[$TV.bitpos_q\]) || ($TV.trvk_en_o && $TV.trvk_clrtag_o))"
load {+define+E2E_NO_MULPROD}
reset ~rst_ni
cover -name Hz_k051 $hz
set props {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p] || [string match *Inv_* $p]} { assert -disable $p; continue }
  if {[regexp $pre $p]} { lappend props $p }
}
set c [lsearch -inline -glob [get_property_list -include {type cover}] *Hz_k051]
set out [open $D/rvk_from.txt w]
puts $out "MUTANT $m RVK FROM NPROPS [llength $props] start [::tcl::clock::seconds]"; flush $out
set_max_trace_length 30
set_engine_mode {B K Ht}
set_prove_time_limit 25m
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
} else { puts $out "NOHZ end [::tcl::clock::seconds]" }
close $out
exit
