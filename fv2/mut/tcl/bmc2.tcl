# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# LSF-MINUTES: 200
# Focused from-reset BMC (was mut3_*/tmpl_k015b.tcl, tmpl_k034c.tcl): Act_<m>
# plus only the non-Inv asserts matching cfg(bmc2,re), so the engines reach
# deeper; length cfg(bmc2,len), limit cfg(bmc2,limit), engines {Ht B K}.
# Results in bmc2.txt.
set mode normal
source @RUNDIR@/common.tcl
set re $cfg(bmc2,re)
load {+define+E2E_NO_MULPROD}
reset ~rst_ni
cover -name Act_$m $act
set props {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p] || [string match *Inv_* $p]} { assert -disable $p; continue }
  if {[regexp $re $p]} { lappend props $p } else { assert -disable $p }
}
set c [lsearch -inline -glob [get_property_list -include {type cover}] *Act_$m]
set out [open $D/bmc2.txt w]
puts $out "MUTANT $m BMC2 NPROPS [llength $props] start [::tcl::clock::seconds]"; flush $out
set_max_trace_length $cfg(bmc2,len)
set_prove_time_limit $cfg(bmc2,limit)
set_engine_mode {Ht B K}
set t0 [::tcl::clock::seconds]
if {[catch { prove -property [concat [list $c] $props] } e]} { puts $out "ERR $e" }
set dt [expr {[::tcl::clock::seconds]-$t0}]
rec $out $c $dt
foreach p $props { rec $out $p $dt }
puts $out "BMC2 end [::tcl::clock::seconds]"; close $out
exit
