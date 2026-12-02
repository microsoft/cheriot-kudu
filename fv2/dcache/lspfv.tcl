# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# ls_pipeline-level dcache checks (dcache/lspfv.sv): Eq_*, Waw_*, Obi_*.
# Joint k-induction as in div/divfv.tcl:
#   base: BMC from reset (all properties, plus covers);
#   step: free state, rst_ni high, every assertion assumed for 2 cycles,
#         each one checked at cycle 3.
# Results go to $DCOUT/res.txt. Run from fv2/:
#   DCOUT=<scratch dir> submit -i -q interactive jg -batch -fpv dcache/lspfv.tcl -proj <scratch dir>/jg
# DCFILE overrides the dcache RTL (mutation runs on a scratch copy).

set fv2Root [expr {[info exists ::env(FV2ROOT)] ? $::env(FV2ROOT) : [file dirname [file dirname [file normalize [info script]]]]}]
set rtlRoot [file normalize $fv2Root/../rtl]
set dcFile [expr {[info exists ::env(DCFILE)] ? $::env(DCFILE) : "$rtlRoot/dcache.sv"}]
set D $::env(DCOUT)
set out [open $D/res.txt a]

proc load_design {} {
  global rtlRoot fv2Root dcFile
  clear -all
  analyze -sv12 +define+SYNTHESIS +define+CHERIoT $rtlRoot/cheri_pkg.sv $rtlRoot/csr_pkg.sv $rtlRoot/super_pkg.sv \
    $rtlRoot/waw_tracking_fifo.sv $rtlRoot/wt_fifo.sv $rtlRoot/lsu_if.sv $rtlRoot/load_store_unit.sv \
    $rtlRoot/cheri_trvk_stage.sv $rtlRoot/ls_pipeline.sv $dcFile
  # LSPDEFS: extra harness defines, e.g. "+define+LSP_FREE_FLUSH"
  set xd [expr {[info exists ::env(LSPDEFS)] ? $::env(LSPDEFS) : ""}]
  analyze -sv12 +define+SYNTHESIS +define+CHERIoT {*}$xd $fv2Root/dcache/lspfv.sv
  elaborate -top lspfv_top -disable_auto_bbox
  clock clk_i
}

proc dcreport {tag} {
  global out
  foreach p [get_property_list -include {type {assert cover}}] {
    if {[string match *precondition* $p]} continue
    puts $out [format "%-5s %-14s %4s %s" $tag [get_property_info $p -list status] \
                 [get_property_info $p -list min_length] $p]
  }
  flush $out
}

if {![info exists ::env(SKIP_BASE)]} {
load_design
reset ~rst_ni
set_max_trace_length [expr {[info exists ::env(BASE_LEN)] ? $::env(BASE_LEN) : 25}]
set_engine_mode {B K N}
set_prove_time_limit [expr {[info exists ::env(BASE_TL)] ? $::env(BASE_TL) : "20m"}]
prove -all
dcreport BASE
foreach p [get_property_list -include {type assert status cex}] {
  if {[catch {
    visualize -violation -property $p -new_window
    regsub -all {[^A-Za-z0-9_]} $p _ f
    visualize -save -vcd $D/$f.vcd -force
  } e]} { puts $out "VCDERR $p $e" }
}
}

if {![info exists ::env(SKIP_STEP)]} {
load_design
close [open $D/empty.init w]
reset -init_state $D/empty.init
assume -name Ind_NoReset {rst_ni}
set all {}
# STEP_PROVEN: properties already proven unbounded in a base run, assumed at
# every step cycle (sound: they hold in every reachable state).
# STEP_ONLY: the step targets (default: every other assertion).
set pv [expr {[info exists ::env(STEP_PROVEN)] ? $::env(STEP_PROVEN) : ""}]
set only [expr {[info exists ::env(STEP_ONLY)] ? $::env(STEP_ONLY) : ""}]
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p]} continue
  set short [lindex [split $p .] end]
  if {[lsearch -exact $pv $short] >= 0} { assume -from_assert $p; continue }
  lappend all $p
}
assume -from_assert $all -bound 2
set_max_trace_length 3
set_engine_mode {B Hp N AM}
set_prove_time_limit [expr {[info exists ::env(STEP_TL)] ? $::env(STEP_TL) : "10m"}]
foreach p $all {
  if {$only ne "" && [lsearch -exact $only [lindex [split $p .] end]] < 0} continue
  assert -enable $p
  set t0 [exec date +%s]
  prove -property $p
  puts $out [format "STEP  %-14s %4s %5ds %s" [get_property_info $p -list status] \
               [get_property_info $p -list min_length] [expr {[exec date +%s]-$t0}] $p]
  flush $out
  if {$only ne "" && [get_property_info $p -list status] eq "cex"} {
    catch {
      visualize -violation -property $p -new_window
      regsub -all {[^A-Za-z0-9_]} $p _ f
      visualize -save -vcd $D/step_$f.vcd -force
    }
  }
}
}
puts $out "DONE"
close $out
exit
