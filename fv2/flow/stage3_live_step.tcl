# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Stage 3b induction step for the lemmas that full-engine induction from
# reset does not close (METHOD.md §6.6): Live_R_IssTr with its helpers
# Live_R_TrsvTs and Live_R_TrsvSp (check/live.sv). As stage2_step.tcl: free
# initial state, every assertion (stage-1/2 checks, Inv_*/Mem_*, Live_*)
# assumed for 2 cycles, each target checked at cycle 3. A target is closed
# when it passes here (undetermined at bound 4 = no cex up to the step
# length) and its base case holds from reset to bound >= 3 in
# stage3_live_prove.tcl, which then assumes it (stepLemmas there).

set fv2Root @FV2@
set D @RUNDIR@
source $fv2Root/flow/stage3_setup.tcl
reset -init_state @RUNDIR@/empty.init
assume -name Ind_NoReset {rst_ni}
assume -name Ind_PastValid {past_valid}

set all {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p]} continue
  lappend all $p
}
set targets {}
foreach n {R_TrsvTs R_TrsvSp R_IssTr} {
  set p [lsearch -inline -regexp $all "\\.Live_${n}\$"]
  if {$p ne ""} { lappend targets $p }
}
assume -from_assert $all -bound 2
set out [open $D/res.txt w]
puts $out "STAGE3 STEP NALL [llength $all] TARGETS [llength $targets]"; flush $out
set_max_trace_length 3
set_engine_mode {B Hp N AM}
set_prove_time_limit 120m
foreach p $targets {
  if {[catch {
    assert -enable $p
    set t0 [exec date +%s]
    prove -property $p
    s3rec $out $D $p [expr {[exec date +%s]-$t0}]
  } e]} { puts $out "ERR $p $e"; flush $out }
}
close $out
exit
