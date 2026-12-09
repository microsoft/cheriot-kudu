# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Common set-up of the mutation templates in fv2/mut/tcl (README.md there).
# run_mutant.sh substitutes @FV2@, @RUNDIR@ and @MUT@ in a template, which
# sets "mode" (normal, derr or rvk) and sources this file. It defines:
#   fv2Root, D (run directory, also the output directory), mutDir, m (mutant
#   name), rtlRoot (the mutated RTL copy, $D/rtl), specBld, sailLib, rtlDefs,
#   rtlFiles; the per-mutant settings of $mutDir/mut.tcl (act, pre, ...);
#   proc load {extra}  analyze + elaborate kudu_e2e_top, stopat $loadStopat
#                      if set, clock clk_i
#   proc rec {out p dt} write one status line (+ a .vcd for cex/covered)
#   proc mutsrc {name}  source the mut.tcl of another mutant of the batch
if {[info exists ::env(E2E_TOOLS)]} {
  set tools $::env(E2E_TOOLS)
} elseif {[info exists ::env(T)]} {
  set tools $::env(T)
} else {
  error "E2E_TOOLS is not set (source fv2/spec_build/env.sh, fv2/SPEC.md §7)"
}
set fv2Root @FV2@
set D       @RUNDIR@
set mutDir  @MUT@
set m       [file tail $mutDir]
set rtlRoot $D/rtl
set specBld $tools/upstream_spec/out
set sailLib $tools/src/sail/lib/sv
set rtlDefs {+define+SYNTHESIS +define+CHERIoT +define+KUDU_FORMAL_RTL}
if {![info exists mode]} { set mode normal }
# E2E_IERR=1 (VARIANTS.md §4, e.g. the k013 rerun) switches to the spec with
# fetch bus errors. The derr templates force the out_derr spec plus
# E2E_IERR/E2E_DERR, the rvk templates force E2E_REVOKE.
set ierr [expr {[info exists ::env(E2E_IERR)] && $::env(E2E_IERR)}]
if {$mode eq "derr"} {
  set specBld $tools/upstream_spec/out_derr
  lappend rtlDefs +define+E2E_IERR +define+E2E_DERR
} elseif {$ierr} {
  set specBld $tools/upstream_spec/out_ierr
  lappend rtlDefs +define+E2E_IERR
}
if {$mode eq "rvk"} { lappend rtlDefs +define+E2E_REVOKE }
if {[info exists ::env(E2E_SPEC_BLD)] && $::env(E2E_SPEC_BLD) ne ""} { set specBld $::env(E2E_SPEC_BLD) }
set rtlFiles {
  cheri_pkg csr_pkg super_pkg kudu_cfg_pkg
  dual_fifo stage_fifo wt_fifo waw_tracking_fifo regfile
  ir_decoder ir_stage issuer
  fetch_fifo64 prefetch_buffer64 compressed_decoder if_stage
  alu_decoder rv32_alu cheri_alu alu_pipeline
  load_store_unit lsu_if dcache cheri_trvk_stage ls_pipeline
  multdiv32 mult_pipeline committer branch_unit branch_predict
  ibex_counter ibex_csr cs_registers cmplx_unit kudu_top
}
# Hierarchy shorthands for the act() expressions in mut.tcl.
set CS dut.cs_registers_i
set FF dut.if_stage_i.prefetch_buffer_i.fifo_i
set L  dut.ls_pipeline_i.load_store_unit_i
set I  dut.issuer_i

proc mutsrc {name} {
  uplevel #0 [list source [file join [file dirname $::mutDir] $name mut.tcl]]
}
mutsrc $m

proc load {extra} {
  global fv2Root specBld sailLib rtlDefs rtlFiles rtlRoot
  clear -all
  set rtlPaths {}
  foreach f $rtlFiles { lappend rtlPaths $rtlRoot/$f.sv }
  analyze -sv12 {*}$rtlDefs +incdir+$rtlRoot {*}$rtlPaths
  analyze -sv12 -incdir $sailLib -incdir $specBld $specBld/ibexspec.sv
  analyze -sv12 $fv2Root/spec/stub.sv
  analyze -sv12 $specBld/extracted.sv
  analyze -sv12 $fv2Root/spec/ext_bounds.sv
  analyze -sv12 {*}$rtlDefs $fv2Root/spec/cheri.sv
  analyze -sv12 {*}$rtlDefs $fv2Root/spec/spec_api.sv
  analyze -sv12 {*}$rtlDefs {*}$extra +incdir+$fv2Root/check $fv2Root/check/top.sv
  elaborate -top kudu_e2e_top -disable_auto_bbox
  if {[info exists ::loadStopat] && $::loadStopat ne ""} { stopat $::loadStopat }
  clock clk_i
}
proc rec {out p dt} {
  global D
  regsub {^<embedded>::} $p {} short
  set st [get_property_info $p -list status]
  puts $out [format "%-14s %4s %5ds %s" $st [get_property_info $p -list min_length] $dt $p]; flush $out
  if {$st eq "cex" || $st eq "covered"} {
    if {[catch {
      if {$st eq "cex"} { visualize -violation -property $p -new_window } else { visualize -property $p -new_window }
      regsub -all {[^A-Za-z0-9_.]} $short _ f
      visualize -save -vcd $D/$f.vcd -force
    } e]} { puts $out "VCDERR $p $e"; flush $out }
  }
}
# Step set-up of METHOD.md 4.7: free initial state, no reset.
proc step_setup {} {
  global D
  reset -init_state $D/empty.init
  assume -name Ind_NoReset {rst_ni}
  assume -name Ind_PastValid {past_valid}
}
proc all_asserts {} {
  set all {}
  foreach p [get_property_list -include {type assert}] {
    if {[string match *precondition* $p]} continue
    lappend all $p
  }
  return $all
}
