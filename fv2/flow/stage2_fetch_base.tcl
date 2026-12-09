# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Stage-1 end-to-end proof of kudu_top against the cheriot-sail spec
# (README.md). Structure follows cheriot-ibex dv/formal/verify.tcl.
#
# Run from fv2/ (paths are relative to this script), e.g. with the JasperGold
# project in scratch:
#   export E2E_TOOLS=<tools dir>; source fv2/spec_build/env.sh
#   cd fv2 && submit -i jg verify.tcl -proj $E2E_TOOLS/kudu_e2e/jgproject
#
# Generated spec inputs come from $E2E_TOOLS (or $T), see spec_build/.

if {[info exists ::env(E2E_TOOLS)]} {
  set tools $::env(E2E_TOOLS)
} elseif {[info exists ::env(T)]} {
  set tools $::env(T)
} else {
  error "E2E_TOOLS is not set (source fv2/spec_build/env.sh, fv2/SPEC.md §7)"
}

set fv2Root @FV2@
set rtlRoot  [file normalize $fv2Root/../rtl]
set specBld  $tools/upstream_spec/out
set sailLib  $tools/src/sail/lib/sv

clear -all

# SYNTHESIS drops the tracer and simulation-only code; KUDU_FORMAL_RTL selects
# the Jasper-friendly regfile read mux (as in fv/kudu.jp.f).
set rtlDefs {+define+SYNTHESIS +define+CHERIoT +define+KUDU_FORMAL_RTL}
# Instruction-bus errors (VARIANTS.md §4): E2E_IERR=1 uses the spec built with
# fetch_bus_err (upstream_spec/out_ierr) and removes Env_NoInstrErr.
if {[info exists ::env(E2E_IERR)] && $::env(E2E_IERR)} {
  set specBld $tools/upstream_spec/out_ierr
  lappend rtlDefs +define+E2E_IERR
}
# Data-bus errors (VARIANTS.md §5): E2E_DERR=1 uses the spec built with
# data_rd_err/data_wr_err as well (upstream_spec/out_derr, a superset of
# out_ierr, so it implies E2E_IERR) and removes Env_NoDataErr.
if {[info exists ::env(E2E_DERR)] && $::env(E2E_DERR)} {
  set specBld $tools/upstream_spec/out_derr
  if {[lsearch $rtlDefs +define+E2E_IERR] < 0} {lappend rtlDefs +define+E2E_IERR}
  lappend rtlDefs +define+E2E_DERR
}
# Load-time revocation (VARIANTS.md §6): E2E_REVOKE=1 models one symbolic revoked
# heap granule on both sides (any spec build) instead of Env_NoRevoke.
if {[info exists ::env(E2E_REVOKE)] && $::env(E2E_REVOKE)} {
  lappend rtlDefs +define+E2E_REVOKE
}
# RV32 (VARIANTS.md §7): E2E_RV32=1 proves kudu_top with CHERIoTEn=0 against the
# plain RV32 spec (spec_build VARIANT=rv32): no CHERIoT define (RegW=32), the
# rv32 type shim instead of ext_bounds.sv. Exclusive with IERR/DERR/REVOKE.
# E2E_PMODE0=1 proves the CHERIoT build (CHERIoTEn=1, CHERIoT define kept)
# with cheri_pmode_i=0 against the same spec; it implies the E2E_RV32 harness.
set extSv $fv2Root/spec/ext_bounds.sv
set pm0 [expr {[info exists ::env(E2E_PMODE0)] && $::env(E2E_PMODE0)}]
if {$pm0 || ([info exists ::env(E2E_RV32)] && $::env(E2E_RV32))} {
  foreach v {E2E_IERR E2E_DERR E2E_REVOKE} {
    if {[info exists ::env($v)] && $::env($v)} {error "E2E_RV32/E2E_PMODE0 cannot be combined with $v"}
  }
  set specBld $tools/upstream_spec/out_rv32
  if {$pm0} {
    lappend rtlDefs +define+E2E_PMODE0
  } else {
    set rtlDefs [lsearch -all -inline -not -exact $rtlDefs +define+CHERIoT]
  }
  lappend rtlDefs +define+E2E_RV32
  set extSv $fv2Root/spec/rv32_types.sv
}
# Pipeline configuration (VARIANTS.md §9, §10): E2E_CFG2=1 builds kudu_top with KuduCfg2
# (4-stage front end: IR stage bypassed, compressed decode in IF, BTB) instead
# of KuduCfg1; check/top.sv selects it, inv.sv/fetch.sv switch the group G model.
if {[info exists ::env(E2E_CFG2)] && $::env(E2E_CFG2)} {
  lappend rtlDefs +define+E2E_CFG2
}
# E2E_CFG3=1 builds KuduCfg3 (6-stage: IR s0 FIFO without write-through,
# IrStageBypass = 00); otherwise identical to KuduCfg1, so the CFG1 model applies.
if {[info exists ::env(E2E_CFG3)] && $::env(E2E_CFG3)} {
  if {[info exists ::env(E2E_CFG2)] && $::env(E2E_CFG2)} {error "E2E_CFG2 cannot be combined with E2E_CFG3"}
  lappend rtlDefs +define+E2E_CFG3
}
# Bus timing bounds (VARIANTS.md §3): E2E_IGNT_MAX, E2E_DGNT_MAX, E2E_IRSP_MAX and
# E2E_DRSP_MAX override the defaults in check/top.sv.
foreach v {E2E_IGNT_MAX E2E_DGNT_MAX E2E_IRSP_MAX E2E_DRSP_MAX} {
  if {[info exists ::env($v)] && $::env($v) ne ""} {lappend rtlDefs +define+$v=$::env($v)}
}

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

# Sail spec and its support code, in the Ibex order.
analyze -sv12 -incdir $sailLib -incdir $specBld $specBld/ibexspec.sv
analyze -sv12 {*}$rtlDefs $fv2Root/spec/stub.sv
analyze -sv12 $specBld/extracted.sv
analyze -sv12 $extSv
analyze -sv12 {*}$rtlDefs $fv2Root/spec/cheri.sv
analyze -sv12 {*}$rtlDefs $fv2Root/spec/spec_api.sv

# Harness (check/top.sv includes abs, spec_instance, follower, checks).
analyze -sv12 {*}$rtlDefs +define+E2E_NO_MULPROD +incdir+$fv2Root/check $fv2Root/check/top.sv

# No auto black-boxing: the regfile and mult/div arrays must stay real.
elaborate -top kudu_e2e_top -disable_auto_bbox

clock clk_i
reset ~rst_ni

# From-reset BMC (base case) of the instruction-fetch consistency checks
# (check/fetch.sv) plus non-vacuity covers.
set D @RUNDIR@
set covs {}; foreach c [get_property_list -include {type cover}] { if {[string match *C_Fetch* $c]} { lappend covs $c } }
set props {}
foreach p [get_property_list -include {type assert}] {
  if {[string match *precondition* $p]} continue
  
  lappend props $p
}
set out [open $D/res.txt w]
puts $out "NPROPS [llength $props] NCOV [llength $covs]"; flush $out
set_max_trace_length 5
set_prove_time_limit 180m
set_engine_mode {B K Ht}
prove -property [concat $covs $props]
foreach p [concat $covs $props] {
  set st [get_property_info $p -list status]
  puts $out [format "%-14s %4s %s" $st [get_property_info $p -list min_length] $p]; flush $out
  if {$st eq "cex"} {
    if {[catch {
      visualize -violation -property $p -new_window
      regsub -all {[^A-Za-z0-9_.]} $p _ f
      visualize -save -vcd $D/$f.vcd -force
    } e]} { puts $out "VCDERR $p $e" }
  }
}
close $out
exit
