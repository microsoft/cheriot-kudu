# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Multiplier lemma, part 2 (METHOD.md §3.2): the 5-stage pipelined Wallace
# multiplier (plStageNum=5) returns, one cycle after an enabled input, the
# product of the combinational instance (plStageNum=0), and holds it while
# en_i is low. Started by run_mult.sh mulpipe, which extracts wallace.sv
# from rtl/multdiv32.sv into the run directory E2E_RUNDIR.
set here [file dirname [file normalize [info script]]]
set D $::env(E2E_RUNDIR)
analyze -sv12 $D/wallace.sv $here/mulpipe.sv
elaborate -top mulpipe -disable_auto_bbox
clock clk_i
reset -expression !rst_ni
set out [open $D/res.txt w]
set_prove_time_limit 20m
prove -property mulpipe.P_Pipe
puts $out "[get_property_info -list status mulpipe.P_Pipe] P_Pipe"; flush $out
assume -from_assert mulpipe.P_Pipe
prove -property mulpipe.P_MulProd
puts $out "[get_property_info -list status mulpipe.P_MulProd] P_MulProd"
prove -property mulpipe.P_Hold
puts $out "[get_property_info -list status mulpipe.P_Hold] P_Hold"
puts $out DONE; close $out
exit
