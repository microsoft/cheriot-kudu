# Testbench design

The testbench is a plain SystemVerilog testbench with no UVM: one top
level, one memory model and a few monitors. It runs the same way on VCS and
Verilator, and the same top level also builds cheriot-ibex as the golden
reference (with the IBEX define).

![Testbench block diagram](../img/tb.svg)

## Files

All files are in [sim/tb](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tb).

| File | Role |
|---|---|
| [tb_kudu_top.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/tb_kudu_top.sv) | Top level: clock and reset, plusarg handling, DUT instance and configuration, image loading, end-of-test control, waveform dumping |
| [data_mem_model.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/data_mem_model.sv) | Memory, debug ROM, revocation-map RAM (TSRAM), MMIO test registers, UART and tohost monitor, random interrupt and debug-request generators, bus-error injection |
| [mem_obi_if.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/mem_obi_if.sv) | Bus slave for one interface: random grant and response wait states, up to 8 outstanding requests |
| [sparse_mem.cpp](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/sparse_mem.cpp) | DPI sparse memory covering the full 32-bit address space, with ELF loader (DII mode) |
| [kudu_dv_pkg.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/kudu_dv_pkg.sv) | Shared types: the sys_cfg_t stimulus configuration and the mem_cmd_t bus record |
| [kudu_stats.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/kudu_stats.sv) | Performance counters (issue, hazards, branch prediction, dcache), printed at the end of the run |
| [kudu_branch_log.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/kudu_branch_log.sv) | Per-branch log, **kudu.branch.log** |
| [ibex_stats.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/ibex_stats.sv) | Statistics for the cheriot-ibex build |
| [tb_fifo.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/tb_fifo.sv) | Testbench FIFO (not used by the current file lists) |

The instruction tracer, [rtl/tracer.sv](https://github.com/microsoft/cheriot-kudu/blob/main/rtl/tracer.sv),
is part of the RTL directory but simulation-only: **kudu_top** instantiates
it when the RVFI define is set, which every simulation file list does.

## DUT configuration

The DUT is instantiated with three parameters:

| Parameter | Source |
|---|---|
| CHERIoTEn | 1 when the CHERIoT define is set (simv), 0 otherwise (simv32) |
| CFG | KuduCfg1, KuduCfg2 or KuduCfg3 from **rtl/kudu_cfg_pkg.sv**, selected by the KUDU_PPL_CFG define (default 1) |
| UseDWMult | The KUDU_DW_MULT define (default 0) |

RvfiDumpEn is set only in DII mode. The configurations themselves are
described in the integration guide,
[Configuration](https://microsoft.github.io/cheriot-kudu/integration/config/).

Static inputs:

| Input | Value |
|---|---|
| hart_id_i | 0 |
| boot_addr_i | +BOOT_ADDR, default 0x8000_0000 |
| cheri_pmode_i | 0 on simv32; on simv, from +PMODE (default 1) or, with +PMODE=2, from an MMIO register (see [Defines and plusargs](control.md#run-control)) |

## Sequence of a run

1. Clock: 10 ns period (timescale 1 ns / 1 ps).
2. The plusargs are read and the configuration is printed with a "TB>"
   prefix: wait states, error rates, stimulus rates and the DUT's CFG
   fields.
3. Reset is asserted, the test image is loaded (a .vhx file in plain mode,
   an ELF in DII mode), and reset is released after 10 clock cycles.
4. Random bus errors, interrupts and debug requests are enabled (each
   still needs its plusarg; most also need the test to enable them through
   MMIO).
5. The simulation runs until the test stops it through the UART or tohost,
   the cycle count exceeds +TIMEOUT, or (in DII mode) +RVFI_MAX RVFI
   packets have retired. See [Outputs and end of test](outputs.md).

## Bus models

Each bus interface has its own **mem_obi_if** instance:

- **Grant**: for each request the model draws a wait count; it grants with
  no wait 50 % of the time, and otherwise after 0 to WMAX cycles, uniformly.
  WMAX comes from +INSTR_GNT_WMAX or +DATA_GNT_WMAX (0 to 15, default 0,
  which means always grant immediately).
- **Response**: granted requests enter an 8-entry queue, and each response
  is delayed the same way by +INSTR_RESP_WMAX or +DATA_RESP_WMAX. Responses
  return in order; rdata is zero when rvalid is low.
- **Errors**: the memory behind the bus model can flag a bus error for a
  response (see [Bus errors](control.md#bus-errors)); err is returned with
  rvalid.

The fetch side returns 64-bit words and supports the unaligned (32-bit
aligned) fetches Kudu issues. The data side is 65 bits wide (64 data bits
plus the capability tag), so capability accesses complete in one beat; a
32-bit access selects the half by address bit 2.

## Known limitations

These are recorded as testbench issues in
[bug_logs_3.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/bug_logs_3.md#tb--test-issues-found)
and the [integration issues](https://microsoft.github.io/cheriot-kudu/dv/bugs/integration/):

- In plain mode, instruction fetches use only 14 bits of the DRAM index,
  so fetches above 0x8002_0000 alias to the first 128 KB. Keep code in the
  first 128 KB; data can use the full 256 KB.
- On a fetch bus error the model returns real memory data rather than
  garbage.
- Interrupt lines stay high until the test acknowledges them, and
  debug_req has no pulse mode, so withdrawn requests are not exercised.
