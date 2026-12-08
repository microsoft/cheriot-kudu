# CHERIoT-Kudu simulation environment

The testbench and simulation guide is published at
https://microsoft.github.io/cheriot-kudu/sim/ (source in
[doc/sim](../doc/sim)). It covers:

- the testbench design: plain and DII (sparse memory) modes, the address
  map, and the compile-time defines and run-time plusargs;
- how to write and build tests;
- building and running with VCS and Verilator;
- debugging with Verdi;
- regressions and coverage.

Quick start (VCS, from sim/run):

```
./vcscomp
./simv +TEST=isa_test1            # CHERIoT test
./simv32 +TEST=hello_world        # RV32 test
```

Quick start (Verilator, from sim/verilator):

```
./vericomp
ln -s ../run/bin bin
./obj_dir/Vtb_kudu_top +TEST=isa_test1
```
