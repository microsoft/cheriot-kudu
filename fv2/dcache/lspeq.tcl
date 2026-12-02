# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Induction for lspfv.sv Eq_*: A/B state-equality helpers (H_*), filtered by a base check.
# Joint k-induction (as in dcfv.tcl):
#   base: helpers checked from reset (Eq_* base: lspfv.tcl);
#   step: free state, rst_ni high, every assertion assumed for 2 cycles,
#         each one checked at cycle 3.
# Results go to $DCOUT/res.txt. Run from fv2/:
#   DCOUT=<scratch dir> submit -i -q interactive jg -batch -fpv dcache/lspeq.tcl -proj <scratch dir>/jg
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
  analyze -sv12 +define+SYNTHESIS +define+CHERIoT $fv2Root/dcache/lspfv.sv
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

# Equality helpers: every flop that exists in both copies (the dcache's own
# flops exist only in ua). Unreset flops may differ from reset; the base check
# below drops every helper that fails.
proc mk_helpers {flist} {
  set i 0; set names {}
  foreach f $flist {
    assert -name H_$i "ua.$f == ub.$f"
    lappend names H_$i
    incr i
  }
  return $names
}

proc common_flops {} {
  set a {}; set b {}
  foreach f [get_design_info -list flop] {
    if {[string match ua.* $f]} { lappend a [string range $f 3 end] }
    if {[string match ub.* $f]} { lappend b [string range $f 3 end] }
  }
  set c {}
  foreach f [lsort -unique $a] { if {[lsearch -exact $b $f] >= 0} { lappend c $f } }
  return $c
}

load_design
reset ~rst_ni
set flops [common_flops]
set hs [mk_helpers $flops]
puts $out "HELPERS [llength $hs]"
set_max_trace_length [expr {[info exists ::env(BASE_LEN)] ? $::env(BASE_LEN) : 12}]
set_engine_mode {B N AM}
set_prove_time_limit [expr {[info exists ::env(BASE_TL)] ? $::env(BASE_TL) : "20m"}]
prove -property $hs
set keep {}
for {set i 0} {$i < [llength $hs]} {incr i} {
  set st [get_property_info [lindex $hs $i] -list status]
  puts $out [format "HBASE %-14s %4s %s" $st [get_property_info [lindex $hs $i] -list min_length] [lindex $flops $i]]
  if {$st ne "cex"} { lappend keep [lindex $flops $i] }
}
flush $out

load_design
close [open $D/empty.init w]
reset -init_state $D/empty.init
assume -name Ind_NoReset {rst_ni}
set hs [mk_helpers $keep]
set all {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p]} continue
  # only the Eq_* targets and helpers: Waw_*/Obi_* are not needed and have
  # their own base results
  if {![string match *.Eq_* $p] && ![string match *H_* $p]} continue
  lappend all $p
}
assume -from_assert $all -bound 2
set_max_trace_length 3
set_engine_mode {B Hp N AM}
set_prove_time_limit [expr {[info exists ::env(STEP_TL)] ? $::env(STEP_TL) : "10m"}]
set tgt [concat [list lspfv_top.Eq_Out lspfv_top.Eq_Bus lspfv_top.Eq_Rdy lspfv_top.Eq_Trvk lspfv_top.Eq_Csr] $hs]
foreach p $tgt {
  assert -enable $p
  prove -property $p
  set st [get_property_info $p -list status]
  set nm $p
  if {[regexp {H_([0-9]+)$} $p -> k]} { set nm [lindex $keep $k] }
  puts $out [format "STEP  %-14s %4s %s" $st [get_property_info $p -list min_length] $nm]
  flush $out
  if {$st eq "cex" && [lsearch {lspfv_top.Eq_Out} $p] >= 0} {
    catch {
      visualize -violation -property $p -new_window
      visualize -save -vcd $D/step_Eq_Out.vcd -force
    }
  }
}
puts $out "DONE"
close $out
exit
