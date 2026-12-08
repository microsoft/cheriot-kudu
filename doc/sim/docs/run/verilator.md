# Building and running with Verilator

The Verilator flow in **sim/verilator** builds the same testbench and
supports the same tests, in both plain and DII mode. It needs no licence,
but has no coverage, waveforms or statistics. It was last checked with
Verilator 5.038.

## Compile { #compile }

```
cd sim/verilator
./vericomp [options]
JOBS=8 ./vericomp -dii        # parallel C++ build
```

**vericomp** always builds two models:

| Directory | Defines | Simulates |
|---|---|---|
| **obj_dir/Vtb_kudu_top** | CHERIoT | the CHERIoT core (like simv) |
| **obj_dir_rv32/Vtb_kudu_top** | (none) | the RV32 core (like simv32) |

| Option | Effect |
|---|---|
| (none) | Pipeline configuration 1, plain mode |
| -conf1, -conf2, -conf3 | Pipeline configuration (KUDU_PPL_CFG) |
| -dii | DII mode (DII_SIM) |
| JOBS=&lt;n&gt; | Environment variable: parallel make jobs (default 2) |

Every build also defines TraceDPI (the C++ trace formatter) and NO_FSDB.
The Verilator options are -cc --timing --unroll-count 128 --top-module
tb_kudu_top, plus the warning waivers at the top of
**kudu.verilator.f**. The C++ main program is **swci_main.cpp**.

Verilator predefines the VERILATOR macro, which makes the testbench leave
out the statistics module (kudu_stats) and the branch log (kudu_branch_log).

!!! warning "Known limitations of vericomp"
    - **-dw does not work**: it selects kudu_dw.vcs.f, which does not exist
      in sim/verilator, and would also drop the TraceDPI define.
    - The error text for an unknown option lists -conf0, but only -conf1
      to -conf3 are accepted; configuration 1 is the default.

**kudu.verilator.f** is maintained by hand. When an RTL file is added to
the VCS file lists, add it here too.

## Run

Like plain-mode simv, the model reads its test images from +BINDIR
(default **./bin**) and debug ROM images from **./bin**. Create the link
once:

```
cd sim/verilator
ln -s ../run/bin bin
./obj_dir/Vtb_kudu_top +TEST=isa_test1
./obj_dir_rv32/Vtb_kudu_top +TEST=hello_world
./obj_dir/Vtb_kudu_top +TEST=hello_world +PMODE=0 +DATA_GNT_WMAX=3
```

The plusargs are the same as for VCS (see
[Defines and plusargs](../tb/control.md)). The random seed is set with
**+verilator+seed+&lt;n&gt;** instead of +ntb_random_seed; Verilator's own
plusargs (+verilator+help and others) also work.

Output files (**trace_kudu_core.log**, and **rvfi_kudu_core.log** in DII
mode) are the same as under VCS and can be compared with the same tools
(see [Comparing traces](vcs.md#comparing-traces)).

!!! note "Pass or fail"
    swci_main.cpp does not set a meaningful exit status. Judge a run by its
    log (the UART output, "RISCV Test passed" for riscv-tests, or a trace
    comparison), not by the exit code.

## Waveforms

VCD tracing is present in swci_main.cpp but commented out. To get a VCD,
uncomment the VerilatedVcdC code, add --trace to the verilator command in
vericomp and rebuild. For most debugging it is simpler to rerun the test
under VCS and use Verdi (see [Debugging with Verdi](../debug.md)).
