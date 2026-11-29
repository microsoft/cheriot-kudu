# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Stage-3 (liveness) common setup, sourced by the stage3_*.tcl templates
# after they set fv2Root (README.md §5.3, §8). Same sources as stage 1/2,
# with the harness built with +define+E2E_LIVE (check/live.sv) and, when
# liveNative is 1, +define+E2E_LIVE_NATIVE (the s_eventually forms).
# Leaves the design elaborated and clocked; the caller sets the reset.

if {[info exists ::env(T)]} {
  set tools $::env(T)
} elseif {[info exists ::env(E2E_TOOLS)]} {
  set tools $::env(E2E_TOOLS)
} else {
  set tools /home/scratch/fortress/kunyanliu/e2e_tools
}
if {![info exists liveNative]} { set liveNative 0 }

set rtlRoot  [file normalize $fv2Root/../rtl]
set specBld  $tools/upstream_spec/out
set sailLib  $tools/src/sail/lib/sv

clear -all

set rtlDefs  {+define+SYNTHESIS +define+CHERIoT +define+KUDU_FORMAL_RTL}
set liveDefs {+define+E2E_LIVE}
if {$liveNative} { lappend liveDefs +define+E2E_LIVE_NATIVE }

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
set rtlPaths {}
foreach f $rtlFiles { lappend rtlPaths $rtlRoot/$f.sv }
analyze -sv12 {*}$rtlDefs +incdir+$rtlRoot {*}$rtlPaths

analyze -sv12 -incdir $sailLib -incdir $specBld $specBld/ibexspec.sv
analyze -sv12 $fv2Root/spec/stub.sv
analyze -sv12 $specBld/extracted.sv
analyze -sv12 $fv2Root/spec/ext_bounds.sv
analyze -sv12 {*}$rtlDefs $fv2Root/spec/cheri.sv
analyze -sv12 {*}$rtlDefs $fv2Root/spec/spec_api.sv

analyze -sv12 {*}$rtlDefs {*}$liveDefs +incdir+$fv2Root/check $fv2Root/check/top.sv

elaborate -top kudu_e2e_top -disable_auto_bbox
clock clk_i

# Results: one line per property in $D/res.txt; a VCD per cex / cover.
proc s3rec {out D p dt} {
  regsub {^<embedded>::} $p {} short
  set st [get_property_info $p -list status]
  puts $out [format "%-14s %4s %5ds %s" $st [get_property_info $p -list min_length] $dt $p]; flush $out
  if {$st eq "cex" || $st eq "covered"} {
    if {[catch {
      # a cover's witness: -violation applies to asserts only (EVS171)
      if {$st eq "cex"} { visualize -violation -property $p -new_window } else { visualize -property $p -new_window }
      regsub -all {[^A-Za-z0-9_.]} $short _ f
      visualize -save -vcd $D/$f.vcd -force
    } e]} { puts $out "VCDERR $p $e"; flush $out }
  }
}
# Stage-3 properties: Live_* asserts and Cov_Live_* covers (check/live.sv).
proc s3props {kind re} {
  set l {}
  foreach p [get_property_list -include [list type $kind]] {
    if {[string match *precondition* $p]} continue
    if {[regexp $re $p]} { lappend l $p }
  }
  return $l
}
