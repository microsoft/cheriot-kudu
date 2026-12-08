# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Unreachability proofs for code-coverage holes left by the simulation
# campaign (see "Unreachable coverage holes" in sim/testplan/README.md):
#   issuer.sv  CSM_WAIT_CMPLX with cmt_err_i (the CSM_CMT_FLUSH transition)
#   lsu_if.sv  flush_i in DLY1 (line 112)
# For each hole there is a cover, which must be unreachable, and the same
# condition as an assert, which must be proven. The sanity covers on the
# neighbouring states must be covered, which shows that the environment
# does not make the holes vacuously unreachable.
#
# Same environment as G0_Long in fv_kudu.tcl (kudu.jp.f, KuduCfg1,
# CHERIoTEn = 1, the global bus and pmode assumptions of module_fv_ext.sv).
# The 68 G0_Long helper lemmas are proven one by one in this session and
# only proven ones are assumed.
#
# Run from fv1/ (paths are relative):
#   source fv_hr_holes.tcl; run_hr_holes [<summary file>]
# Batch: a w.tcl with those two lines plus "exit", see fv1/README.md.
# Prints one "HRRES <property> <status> <trace length>" line per property.

proc hr_props {} {
  cover -name hr_sanity_wait_cmplx {issuer_i.ctrl_fsm_cs[4'ha]}
  cover -name hr_sanity_dly1       {ls_pipeline_i.lsu_if_i.lsif_fsm_q == 3'h2}
  cover -name hr_sanity_final_err  {issuer_i.ctrl_fsm_cs[4'h9] && issuer_i.cmt_err_i}
  cover -name hr_cmplx_cmt_err     {issuer_i.ctrl_fsm_cs[4'ha] && issuer_i.cmt_err_i}
  cover -name hr_dly1_flush        {(ls_pipeline_i.lsu_if_i.lsif_fsm_q == 3'h2) && ls_pipeline_i.lsu_if_i.flush_i}
  assert -name hr_a_cmplx_cmt_err  {!(issuer_i.ctrl_fsm_cs[4'ha] && issuer_i.cmt_err_i)}
  assert -name hr_a_dly1_flush     {!((ls_pipeline_i.lsu_if_i.lsif_fsm_q == 3'h2) && ls_pipeline_i.lsu_if_i.flush_i)}
}

proc run_hr_holes {{summary hr_holes_summary.txt}} {
  clear -all
  set rtlRoot ../rtl
  analyze -sv17 +define+KUDU_FORMAL_G0_Long -f ./kudu.jp.f
  elaborate -parameter CHERIoTEn 1 -parameter CFG KuduCfg1 -top kudu_top
  reset ~rst_ni
  clock clk_i

  # G0_Long helper lemmas, in dependency order
  set helpers {
    AssertHxSbdValid AssertHxLsNotRdyHold AssertHbPlLegalAll AssertHbCnt
    AssertHfaAlu0Eq AssertHfaAlu1Eq AssertHfaMulEq AssertHfaAlu0Claim AssertHfaAlu1Claim
    AssertHfaMulEx2Claim AssertHfaMulWbClaim AssertHfaIraRdWe AssertHfaIrbRdWe AssertHfaCmplxNoLs
    AssertHfaLsCnt AssertHfaLsHold AssertHfaLsDly0 AssertHfaLsDly1 AssertHfaLsReqHead
    AssertHfaLsEntClaim AssertHfaLsFwdClaim
    AssertHpcSpecSetpc AssertHpcExcSetpc AssertHpcFsmOH AssertHpcS0Status AssertHpcS1Full
    AssertHpcIfAddrP AssertHpcBootEmpty AssertHpcS1PtakenCti0 AssertHpcS1PtakenCti1
    AssertHpcSpecValid AssertHpcStepUnk AssertHpcSpecCase AssertHpcS1Excl0 AssertHpcS1Excl1
    AssertHpcChainAll AssertHpcCmplxExcl AssertHpcCmplxExcl2 AssertHpcWbFv AssertHpcDcV0
    AssertHpcLsIfMatch AssertHpcLdWeIss AssertHpcLdWePend AssertHpcAmoNoCache AssertHpcFwdLiveAll
    AssertHpcFwdOH AssertHpcPLock AssertHpcStepEsc AssertHpcS1Pl0 AssertHpcS1Pl1
    AssertHpcFwdCanonLS AssertHpcFwdCanonM AssertHpcFwd0Canon AssertHpcAluQ AssertHpcFwdCanonA0
    AssertHpcFwdCanonA1 AssertHpcOpA AssertHpcOpB AssertHpcOpCanon AssertHpcPCjalrComb
    AssertHpcPCjalr AssertHpcPccAll
  }
  set all [get_property_list -include {type assert}]
  foreach h $helpers {
    foreach p $all {
      if {![string match "*.$h" $p]} continue
      # prove -property takes glob patterns, so generate-block brackets become ?
      prove -property [list [string map {[ ? ] ?} $p]] -engine_mode {N Tri AM I Hp} -time_limit 10m
      set st [get_property_info $p -list status]
      puts "Helper $st: $p"
      if {$st eq "proven"} { assume -from_assert $p -remove_original }
    }
  }

  hr_props
  foreach p {hr_sanity_wait_cmplx hr_sanity_dly1 hr_sanity_final_err hr_cmplx_cmt_err hr_dly1_flush} {
    prove -property [list *$p] -time_limit 20m
  }
  foreach p {hr_a_cmplx_cmt_err hr_a_dly1_flush} {
    prove -property [list *$p] -engine_mode {N Tri AM I Hp} -time_limit 90m
  }
  report -summary -force -file $summary
  foreach p [get_property_list] {
    if {![string match "*hr_*" $p]} continue
    puts "HRRES $p [get_property_info $p -list status] [get_property_info $p -list trace_length]"
  }
}
