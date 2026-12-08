# Simulation modes

The testbench has two memory modes, chosen at compile time by the DII_SIM
define (the **-dii** option of **vcscomp** or **vericomp**).

| | Plain mode | DII mode (sparse memory) |
|---|---|---|
| Define | none | DII_SIM |
| Used for | Hand-written tests, directed tests, random stress tests, riscv-tests, CoreMark, regressions | Replaying TestRIG-generated programs; coverage closure in **sim/run_dii** |
| Test image | **&lt;BINDIR&gt;/&lt;test&gt;.vhx** (64-bit hex words) | **&lt;BINDIR&gt;/&lt;test&gt;.elf** |
| Memory | 256 KB DRAM, 8 KB debug ROM, 4 KB TSRAM, fixed decoding | DPI sparse memory over the whole 4 GB address space, with a capability tag per 64-bit word |
| MMIO test registers | Yes | No |
| Bus errors | Random and by address | None |
| Random interrupts and debug requests | Yes | Do not use (see below) |
| Store-conditional | Uses a reservation; can succeed | Always fails |
| RVFI log | No | **rvfi_kudu_core.log** |
| End of test | UART or tohost stop, or +TIMEOUT | +RVFI_MAX retired instructions, or +TIMEOUT (a UART stop does not end the run) |
| Register and CSR start state | Reset values | Forced at each reset (see below) |

Both modes use the same bus models, so the wait-state plusargs work in
both.

## Plain mode

The default. The image is a .vhx file produced by the test build scripts
(**bin2vhx64.pl**), and is loaded with $readmemh into the DRAM array,
starting at 0x8000_0000. With +DBGROM=&lt;name&gt;, **bin/&lt;name&gt;.vhx**
is also loaded into the debug ROM. The test image is read from +BINDIR
(default **./bin**); the debug ROM image is always read from **./bin**.

Memory is a fixed set of arrays with fixed address decoding (see
[Address map](address-map.md)). Every address outside the decoded regions
returns a bus error, so a stray access or jump is visible immediately.

## DII mode (sparse memory)

DII stands for direct instruction injection, the TestRIG mode in which the
verification engine supplies the instruction stream. This testbench does not
inject instructions over a socket. Instead it runs a TestRIG-generated
program that has been converted to an ELF file, then compares the resulting
RVFI stream offline. See [Random tests and TestRIG](../tests/random.md).

In DII mode:

- **Memory** is the C++ sparse memory in **sparse_mem.cpp**, accessed by
  DPI. It covers the full 32-bit address space, stores a byte map and a tag
  map, and allocates on first write. Unwritten memory reads as zero.
- **ELF loading**: at reset, the loader reads **&lt;BINDIR&gt;/&lt;test&gt;.elf**
  (+BINDIR defaults to ./bin). It accepts only little-endian 32-bit RISC-V
  executables (ET_EXEC), and loads every PT_LOAD segment at its physical
  address. If the ELF has the optional **.addata_info**, **.addata_main**
  and **.addata_tags** sections, the loader also applies the extra data and
  capability tags they describe.
- **Start state** is forced at every reset release, to match the
  cheriot-sail reference model:
    - on simv, registers x1 to x15 hold the root capability (forced for two
      cycles, then released); on simv32 they keep their reset value of zero;
    - the mtvec (mtcc) reset address is 0x807f_0000;
    - mstatus.MPP is machine mode. This force is never released, because the
      Sail configuration has no user mode.
- **mcycle** reads return a pseudo-random LFSR sequence, not a cycle count.
  This is done in **rtl/cs_registers.sv** under DII_SIM, so that
  cycle-dependent values do not cause trace mismatches against the model.
- **TSMAP** reads (the revocation-map port) are served from sparse memory
  at 0x8300_0000 + 4 × tsmap_addr, so tests can place revocation bits
  there as ordinary data.
- **RVFI dump**: RvfiDumpEn is set, so the tracer also writes
  **rvfi_kudu_core.log**, one line per retired instruction.
- **End of test**: the run stops when the tracer has written +RVFI_MAX
  packets (default 1000), or at +TIMEOUT. A UART stop write prints its
  message and switches off stimulus, but the simulation keeps running.

There is no MMIO block in DII mode. The interrupt mask register does not
exist, so **do not use +INTR_RATE or +DBG_REQ_RATE with a DII build**:
the interrupt generator would raise lines through an undriven mask.
+PMODE=2 does not work either, because the pmode register is part of MMIO;
use +PMODE=0 or +PMODE=1.

## CHERIoT and RV32 builds

Independently of the memory mode, every build produces two simulators:

| Simulator | CHERIoT define | Core |
|---|---|---|
| **simv** (VCS), **obj_dir/** (Verilator) | Set | CHERIoTEn = 1. Runs CHERIoT code, or plain RV32 code with +PMODE=0 |
| **simv32** (VCS), **obj_dir_rv32/** (Verilator) | Not set | CHERIoTEn = 0. Plain RV32 core with the CHERIoT logic removed |

The regression and coverage flows run RV32 tests on both: on simv32, and on
simv with +PMODE=0. That checks both the hardware that is removed when
CHERIoTEn = 0 and the run-time switch.

## The cheriot-ibex build

[sim/run_ibex](https://github.com/microsoft/cheriot-kudu/tree/main/sim/run_ibex)
compiles cheriot-ibex into the same testbench, with the IBEX define. It
produces the golden instruction traces used by the mini regression
(**.clog** files in sim/run_ibex). The ibex build has its own file list
(**ibexc.vcs.f**) and statistics module (**ibex_stats.sv**).
