# Debugging with Verdi

## Dump a waveform

FSDB dumping is on unless the simulator was built with **-nowave**
(NO_FSDB). The testbench then dumps the whole of tb_kudu_top, with
memories and structs (+all), to **tb_kudu_top.fsdb** in the run directory:

```
cd sim/run
./vcscomp                            # no -nowave
./simv +TEST=isa_test1               # writes ./tb_kudu_top.fsdb
```

Dumping slows the simulation and a long test (CoreMark) produces a large
file, so build with -nowave for regressions and rebuild without it only to
debug a particular test. Each run overwrites tb_kudu_top.fsdb; rename it
if you want to keep it.

## Open Verdi

**sim/run/runverdi** loads the design source and the FSDB:

```
cd sim/run
./runverdi                 # CHERIoT build (simv)
./runverdi -rv32           # RV32 build (simv32)
./runverdi -conf2          # match the -conf option used to compile
./runverdi -riscv_test     # with RISCV_TEST_SUITE defined
```

Use the same pipeline-configuration and RV32 options as the compile, so that
Verdi elaborates the same design as the simulator. runverdi runs:

```
verdi -licwait -sv -vc +incdir+../../rtl +define+RVFI <defines> \
      -f ./kudu.vcs.f -ssf ./tb_kudu_top.fsdb
```

It always reads **./tb_kudu_top.fsdb** in sim/run. For a run elsewhere (a
build made with -outdir, a regression work directory), run the same
command from sim/run with -ssf pointing at that FSDB. A DII-mode waveform
also needs +define+DII_SIM, which runverdi has no option for; add it to the
command line by hand.

!!! warning "Known limitations of runverdi"
    - **-dw** sets the DesignWare define but still loads kudu.vcs.f instead
      of kudu_dw.vcs.f.
    - **signal_simple.rc** (a saved signal list) opens an FSDB at an
      absolute path from another checkout. Edit the two FSDB paths in it
      before restoring it with File, Restore Session.

## Where to look

| Hierarchy | Contents |
|---|---|
| tb_kudu_top | Clock, reset, plusarg values, end-of-test logic |
| tb_kudu_top.u_data_mem | Memory model: DRAM (dram), debug ROM (dbgrom), TSRAM, MMIO registers, UART and tohost, interrupt and debug-request generators |
| tb_kudu_top.u_data_mem.u_instr_if, u_data_if | The fetch and data bus responders (grant and response wait states, error injection) |
| tb_kudu_top.dut | kudu_top; its ports are the integration interfaces |
| dut.if_stage_i, dut.ir_stage_i | Fetch and instruction register stages |
| dut.issuer_i | Issue logic and scoreboard |
| dut.alu_pipeline0_i, alu_pipeline1_i, mult_pipeline_i, ls_pipeline_i, branch_unit_i | Execution pipelines |
| dut.committer_i, dut.regfile_i | Commit and register file |
| dut.cs_registers_i | CSRs, traps, debug mode |
| dut.comlx_unit_i | Complex unit (note the spelling) |
| dut.tracer_i | Retirement tracer; the source of the trace and RVFI log |

The integration ports are described in the
[integration guide](https://microsoft.github.io/cheriot-kudu/integration/),
the internal blocks in the
[design document](https://microsoft.github.io/cheriot-kudu/design/).

## Finding the failing instruction

Start from the instruction trace rather than the waveform:

1. Find the first wrong line, usually from a [trace comparison](run/vcs.md#comparing-traces)
   against the golden trace.
2. Take its **Time** column. Under VCS it is in ps, and Verdi displays ns
   (the timescale is 1ns/1ps), so 70305000 in the trace is 70305 ns in
   Verdi. The **Cycle** column counts clock cycles from reset; one cycle is
   10 ns.
3. Jump to that time in Verdi and work backwards from the retiring
   instruction in dut.tracer_i and dut.committer_i to the stage where it
   went wrong.

For bus problems, look at u_data_mem.u_instr_if and u_data_if together with
the DUT's instr_* and data_* ports; for DII runs, rvfi_kudu_core.log holds
the same information per retired instruction.

## Coverage in Verdi

Coverage databases (see [Coverage](regress/coverage.md)) can be browsed
in Verdi:

```
verdi -cov -covdir <database>.vdb
```

urg's HTML reports (urgReport_*/dashboard.html) are an alternative that
needs only a browser.
