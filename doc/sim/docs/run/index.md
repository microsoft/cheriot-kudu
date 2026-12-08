# Building and running

The testbench builds with two simulators:

| | VCS | Verilator |
|---|---|---|
| Directory | **sim/run** (and **sim/run_dii** for DII coverage runs) | **sim/verilator** |
| Compile script | **vcscomp** | **vericomp** |
| Outputs | **simv** (CHERIoT), **simv32** (RV32) | **obj_dir/Vtb_kudu_top** (CHERIoT), **obj_dir_rv32/Vtb_kudu_top** (RV32) |
| Plain and DII modes | Yes | Yes |
| Waveforms | FSDB, for Verdi | No (VCD tracing is disabled in swci_main.cpp) |
| Code and functional coverage | Yes | No (Verilator has no covergroups) |
| Statistics and branch log | Yes | No |
| DesignWare multiplier (-dw) | Yes | No |
| Regression and coverage scripts | Yes | No |
| Licence | Needed | None |

Use VCS for regressions, coverage and debugging. Verilator is a
licence-free way to run tests, and is what TestRIG uses by default.

Both compile scripts must be run from their own directory: the file lists
locate the RTL and testbench with paths relative to it (they export
rtlRoot=../../rtl and verifRoot=..).

- [Building and running with VCS](vcs.md)
- [Building and running with Verilator](verilator.md)

## Typical run times

Most hand-written tests, riscv-tests and directed tests take a few seconds
of CPU time. CoreMark and the CSR tests (isa_test_csr, rv32_test_csr) take
one to two minutes under VCS. Compiling both VCS simulators takes a few
minutes; with -cov it takes longer, and simulations with coverage run
noticeably slower.
