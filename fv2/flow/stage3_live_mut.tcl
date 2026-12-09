# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Stage 3c (METHOD.md §6.6): deadlock mutants. Each mutant cuts one
# handshake with a stopat and an assumption, which makes Kudu hang; the
# liveness properties listed for it must then fail (cex), showing that they
# are not vacuous and that the bounds are reachable. Built with
# E2E_LIVE_NATIVE, so the s_eventually forms (lasso counterexamples, no bound
# needed) are checked too. The design is re-elaborated per mutant.
#
#   name           stopat signal                                   assumption
#   TrvkStuck      dut.trvk_outstanding     set while in WAIT_TRVK (entered after every flush)
#   CmplxNoDone    dut.cmplx_instr_done     never set
#   LsuNoResp      ...load_store_unit_i.lsu_resp_valid  never set
#   NoWake         dut.irq_pending          0 while in SLEEP
# Each assumption rebuilds the cut signal from its internal driver (not from
# a port, which the stopat may alias). live.sv reads the interrupt state at
# its source, so the NoWake mutant is not hidden by the idle exemption.

set fv2Root @FV2@
set D @RUNDIR@
set liveNative 1

set mutants {
  TrvkStuck   dut.trvk_outstanding
              {dut.trvk_outstanding == ((|dut.ls_pipeline_i.gen_trvk.cheri_trvk_stage_i.clc_valid_q) || dut.issuer_i.ctrl_fsm_cs[4])}
              {\.Live_(D_Trvk|StepK|Progress|EvProgress)$}
  CmplxNoDone dut.cmplx_instr_done
              {!dut.cmplx_instr_done}
              {\.Live_(D_WCmplx|D_Cpx|StepK|Progress|EvProgress)$}
  LsuNoResp   dut.ls_pipeline_i.load_store_unit_i.lsu_resp_valid
              {!dut.ls_pipeline_i.load_store_unit_i.lsu_resp_valid}
              {\.Live_(D_Lsu|D_SbdHd|StepK|Progress|EvProgress)$}
  NoWake      dut.irq_pending
              {dut.irq_pending == ((|(dut.cs_registers_i.mip & dut.cs_registers_i.mie_q)) && !dut.issuer_i.ctrl_fsm_cs[11])}
              {\.Live_(Wake|Irq|Progress|EvProgress)$}
}
# E2E_RV32 (CHERIoTEn=0): no gen_trvk, trvk_outstanding is tied to 0; the
# mutant holds it high in WAIT_TRVK only.
if {[info exists ::env(E2E_RV32)] && $::env(E2E_RV32) && !([info exists ::env(E2E_PMODE0)] && $::env(E2E_PMODE0))} {
  lset mutants 2 {dut.trvk_outstanding == dut.issuer_i.ctrl_fsm_cs[4]}
}

set out [open $D/res.txt w]
puts $out "STAGE3 MUTANTS [expr {[llength $mutants] / 4}]"; flush $out
foreach {name sig asm want} $mutants {
  if {[catch {
    source $fv2Root/flow/stage3_setup.tcl
    stopat $sig
    reset ~rst_ni
    assume -name Mut_$name $asm
    set props [s3props assert $want]
    foreach p [get_property_list -include {type assert}] {
      if {[lsearch -exact $props $p] < 0} { assert -disable $p }
    }
    puts $out "MUTANT $name [llength $props] props"; flush $out
    # deep enough to reach the unit (about 10-20 cycles from reset) and then
    # exceed the largest bound in $want (D_WCmplx/D_Cpx 32; D_SbdHd 96 is
    # out of reach, so those mutants rely on the unit lemma)
    set_max_trace_length 80
    # CmplxNoDone needs about 8800 s (D_WCmplx cex at depth 41, 11-28 and 12-05)
    set_prove_time_limit 240m
    set_engine_mode {B Ht AM N}
    # one cex kills the mutant, so stop there: the other properties (Progress,
    # StepK, EvProgress) never resolve under a mutant and otherwise keep all
    # engines unrolling to the time limit (about 4x the run time and 340-400 GB)
    set_prove_stop_on_cex_limit 1
    set t0 [exec date +%s]
    prove -property $props
    set dt [expr {[exec date +%s]-$t0}]
    set killed 0
    foreach p $props {
      s3rec $out $D $p $dt
      # a mutant is killed if any of its properties fails
      if {[get_property_info $p -list status] eq "cex"} { set killed 1 }
    }
    puts $out [expr {$killed ? "KILLED $name" : "SURVIVED $name"}]; flush $out
    set tag [file join $D mut_$name]
    file mkdir $tag
    foreach f [glob -nocomplain $D/*.vcd] { file rename -force $f $tag }
  } e]} { puts $out "ERR $name $e"; flush $out }
}
close $out
exit
