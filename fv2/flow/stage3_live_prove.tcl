# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Stage 3b (METHOD.md §6.6): unbounded proof of the liveness lemmas from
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
# Assume-guarantee order: every lemma was proven assuming only lemmas
# listed before it (R_* relational/ranking helpers and the D_*E tails sit
# right before the dwell lemma they support; see live.sv).
set order {
  D_Lsu D_TrvkO D_Div D_Boot D_Flush D_Special D_Trvk D_Fetch Wake D_Cpx
  D_WCmplx D_CmtErr
  D_HdA0 D_HdA1 D_HdLs D_HdMul R_HdPl R_HdA0 R_HdA1 R_HdLs R_HdMul R_HdErr
  R_HdMulDiv D_SbdHd R_LsqHd D_Lsq R_SbdN
  R_Cmt0Rk D_Cmt0E R_Cmt0Tl D_Cmt0 R_FinalRk R_FinalTl D_FinalE D_Final
  R_IssRk R_IssTl R_ShRk R_ShTl D_Shadow
  R_IssRdy R_IssWr R_StepFl R_StepNl R_TrsvTs R_TrsvSp R_IssTr D_IssueE D_Issue
  R_StepPh R_StepP R_StepRk StepK R_IrqStep Irq
  R_ProgSh R_ProgSt Progress
}

# Closed by the 2-induction step (stage3_live_step.tcl) instead: here only
# their base case is needed, so one that is undetermined at bound >= 3 from
# reset is assumed (logged STEPBASE). This is sound only if the step run
# passed for the same build; otherwise drop the lemma from this list.
set stepLemmas {R_TrsvSp R_IssTr}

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
# Per lemma. Live_D_HdMul took 3179 s on the 11-28 harness and over 3600 s
# on the 12-04 one; a time-out cascades (the lemma is not assumed later).
set_prove_time_limit 180m
set_engine_mode {N AM Hp Mp B}
foreach n $order {
  set p [lsearch -inline -regexp $lives "\\.Live_${n}\$"]
  if {$p eq ""} { puts $out "MISSING Live_$n"; flush $out; continue }
  if {[catch {
    set isStep [expr {[lsearch -exact $stepLemmas $n] >= 0}]
    # a base case only needs a few cycles of BMC
    set_prove_time_limit [expr {$isStep ? "30m" : "180m"}]
    set t0 [exec date +%s]
    prove -property $p
    s3rec $out $D $p [expr {[exec date +%s]-$t0}]
    set st [get_property_info $p -list status]
    if {$st eq "proven"} {
      assume -from_assert $p
    } elseif {$st eq "undetermined" && $isStep &&
              [get_property_info $p -list min_length] >= 3} {
      puts $out "STEPBASE $p"; flush $out
      assume -from_assert $p
    }
  } e]} { puts $out "ERR $p $e"; flush $out }
}
close $out
exit
