# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Stage 3b (README.md §5.3): unbounded proof of the liveness lemmas from
# reset. The dwell lemmas (Live_D_* except D_Shadow), Live_StepK, Live_Wake
# and Live_Irq have no spec in their cone, so the full engines see only
# Kudu, the environment and the counters (D_Shadow and Progress read
# shadow_q, which the spec trap sets; they come last). Each lemma is proven
# separately; proven lemmas are then assumed for the rest (the order below
# follows the dependency chain: units, issuer states, global properties).
#
# Proven stage-1/2 assertions whose names match helperRe are assumed too.
# Default: every Inv_*/Mem_* invariant (stage 2 proved them inductive, so
# assuming them is sound). They pull the spec and follower records into the
# cone, but without them the dwell lemmas fail induction from unreachable
# states (e.g. cmplx_unit in AMO_WAIT_RD with no request in flight):
# D_Cpx and D_WCmplx stayed undetermined with no helpers or with only
# Kudu-local ones, and were proven with all of them. Needs about 110 GB.

set fv2Root @FV2@
set D @RUNDIR@
source $fv2Root/flow/stage3_setup.tcl
reset ~rst_ni

set helperRe {\.(Inv|Mem)_[A-Za-z0-9_]+$}
set order {
  D_Lsu D_TrvkO D_Div D_Cpx D_CmtErr D_HdA0 D_HdA1 D_HdMul D_HdLs D_SbdHd D_Lsq
  D_Boot D_Flush D_Special D_Trvk D_WCmplx D_Cmt0 D_Final D_Fetch D_Issue
  Wake StepK D_Shadow Irq Progress
}

set lives [s3props assert {\.Live_[A-Za-z0-9_]*$}]
set helpers {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p]} continue
  if {[lsearch -exact $lives $p] >= 0} continue
  if {[regexp $helperRe $p]} { lappend helpers $p } else { assert -disable $p }
}
if {[llength $helpers]} { assume -from_assert $helpers }

set out [open $D/res.txt w]
puts $out "STAGE3 PROVE NLIVE [llength $lives] NHELP [llength $helpers]"; flush $out
set_prove_time_limit 60m
set_engine_mode {N AM Hp Mp B}
foreach n $order {
  set p [lsearch -inline -regexp $lives "\\.Live_${n}\$"]
  if {$p eq ""} { puts $out "MISSING Live_$n"; flush $out; continue }
  if {[catch {
    set t0 [exec date +%s]
    prove -property $p
    s3rec $out $D $p [expr {[exec date +%s]-$t0}]
    if {[get_property_info $p -list status] eq "proven"} { assume -from_assert $p }
  } e]} { puts $out "ERR $p $e"; flush $out }
}
close $out
exit
