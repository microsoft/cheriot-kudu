# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Spec-side narrowing lemma (METHOD.md §3.2): the 256-bit product the Sail
# spec computes for MUL/MULH* (execute_MUL, see spec_mul_check.sh) equals a
# 66-bit product of the 33-bit sign/zero-extended operands. Self-contained:
# it restates the spec expression and does not read the generated spec.
# Started by run_mult.sh mulnarrow; results go to E2E_RUNDIR/res.txt.
set here [file dirname [file normalize [info script]]]
set D $::env(E2E_RUNDIR)
analyze -sv12 $here/mulnarrow.sv
elaborate -top mulnarrow -disable_auto_bbox
clock clk_i
reset -expression !rst_ni
set_prove_time_limit 20m
prove -all
set out [open $D/res.txt w]
foreach p [get_property_list -include {type {assert}}] {
  set l "RES [get_property_info -list status $p] [get_property_info -list time $p] $p"
  puts $l; puts $out $l
}
close $out
exit
