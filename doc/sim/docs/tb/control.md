# Defines and plusargs

The testbench is controlled at two levels:

- **Compile-time defines** select the core build (CHERIoT or RV32, pipeline
  configuration, multiplier), the memory mode and the optional features.
  They are set by the options of the compile scripts.
- **Run-time plusargs** select the test and the random stimulus. They are
  passed on the simulator command line.

## Compile-time defines

| Define | Set by | Effect |
|---|---|---|
| CHERIoT | Always for **simv** and **obj_dir**; never for **simv32** and **obj_dir_rv32** | CHERIoTEn = 1 |
| KUDU_PPL_CFG=n | **-conf1**, **-conf2**, **-conf3** (default 1) | Selects KuduCfg1, KuduCfg2 or KuduCfg3 for the CFG parameter. Any other value selects KuduCfg1 |
| KUDU_DW_MULT | **-dw** (VCS only) | Uses the Synopsys DesignWare multiplier. Switches the file list to **kudu_dw.vcs.f** |
| DII_SIM | **-dii** | Sparse memory and ELF loading, RVFI log, forced start state. See [Simulation modes](modes.md) |
| NO_FSDB | **-nowave** (VCS); always set by **vericomp** | Do not dump an FSDB waveform |
| TraceDPI | **-trace_dpi** (VCS); always set by **vericomp** | Use the C++ trace formatter (**rtl/tracer_dpi.cpp**) in place of the SystemVerilog one. Both write the same log format |
| RVFI | File lists | Builds the RVFI outputs and the tracer into **kudu_top**. Required |
| RISCV_TEST_SUITE | Not set by vcscomp; set by **runverdi -riscv_test** | Selects the tohost monitor instead of the UART by default. The +RISCV_TEST_SUITE plusarg does the same at run time and is what the regression scripts use |
| VERILATOR | Verilator itself | Leaves out **kudu_stats** and **kudu_branch_log** |
| IBEX | **sim/run_ibex** build scripts | Builds cheriot-ibex in place of Kudu, for golden traces |

**-cov** is not a define: it adds the functional coverage model
(**sim/fcov/kudu_fcov.f**) to the compile and turns on VCS code coverage.
See [Coverage](../regress/coverage.md).

The compile options are described with each simulator:
[VCS](../run/vcs.md#compile), [Verilator](../run/verilator.md#compile).

## Run-time plusargs

### Test selection and run control { #run-control }

| Plusarg | Default | Mode | Effect |
|---|---|---|---|
| +TEST=&lt;name&gt; | hello_world | Both | Plain mode loads **&lt;BINDIR&gt;/&lt;name&gt;.vhx**; DII mode loads **&lt;BINDIR&gt;/&lt;name&gt;.elf** |
| +BINDIR=&lt;dir&gt; | ./bin | Both | Directory of the test images (.vhx in plain mode, .elf in DII mode). A missing image is not fatal: $readmemh warns and the run ends at +TIMEOUT |
| +DBGROM=&lt;name&gt; | none | Plain | Loads **./bin/&lt;name&gt;.vhx** into the debug ROM at 0x8400_0000. Always read from ./bin; +BINDIR does not apply |
| +TIMEOUT=&lt;cycles&gt; | 1000000 | Both | Stop after this many clock cycles |
| +RVFI_MAX=&lt;n&gt; | 1000 | DII | Stop after n retired instructions |
| +BOOT_ADDR=&lt;hex&gt; | 80000000 | Both | boot_addr_i. The first fetch is at {BOOT_ADDR[31:8], 0x80} |
| +PMODE=&lt;0,1,2&gt; | 1 | Both | cheri_pmode_i on simv: 0 = RV32 mode, 1 = CHERIoT mode, 2 = driven by bit 0 of the MMIO register at 0x8380_0180 (plain mode only). No effect on simv32, which is always RV32 |
| +RISCV_TEST_SUITE | off | Both | Use the tohost pass/fail protocol instead of the UART |
| +STAT_MCYCLE=1 | 0 | Both | Statistics window: by default the counters start at cycle 100 and stop at the end of the run. With 1, each read of mcycle toggles counting on or off, so a test can bracket the code it measures (CoreMark does) |

The value formats matter: +BOOT_ADDR, +INSTR_ERR_ADDR and +DATA_ERR_ADDR
are read as hexadecimal without a 0x prefix; all others are decimal.

### Bus wait states

| Plusarg | Range | Default | Effect |
|---|---|---|---|
| +INSTR_GNT_WMAX | 0–15 | 0 | Maximum grant delay on the fetch interface |
| +INSTR_RESP_WMAX | 0–15 | 0 | Maximum response delay on the fetch interface |
| +DATA_GNT_WMAX | 0–15 | 0 | Maximum grant delay on the data interface |
| +DATA_RESP_WMAX | 0–15 | 0 | Maximum response delay on the data interface |

For each request the delay is 0 with probability one half; otherwise it is
uniform in 0 to WMAX cycles. Values above 15 wrap (only 4 bits are kept).
With all four at zero, every request is granted at once and answered the
next cycle. A typical stress setting is 3 or 4 for all four.

### Bus errors { #bus-errors }

Plain mode only.

| Plusarg | Range | Default | Effect |
|---|---|---|---|
| +INSTR_ERR_RATE | 0–7 | 0 | Random error rate on DRAM fetches |
| +DATA_ERR_RATE | 0–7 | 0 | Random error rate on DRAM and TSRAM data accesses |
| +INSTR_ERR_ADDR=&lt;hex&gt; | none | | Every fetch request at this address gets a bus error |
| +DATA_ERR_ADDR=&lt;hex&gt; | none | | Every data access to this 32-bit word gets a bus error |

With rate r > 0, each access gets an error with probability 1 / 2^(8 − r):
1/128 for rate 1, up to 1/2 for rate 7. Random errors need both the plusarg
and the test's permission:

- fetch errors need bit 0 of the err_enable register (0x8380_0100);
- DRAM data errors need bit 1 of err_enable;
- TSRAM data errors need only the plusarg.

Random errors never hit the page at 0x8000_0000 – 0x8000_0FFF, so that the
trap handler can run. The fixed-address errors apply everywhere,
including that page. Errors are suppressed again when the test stops.

### Interrupts and debug requests

Plain mode only.

| Plusarg | Range | Default | Effect |
|---|---|---|---|
| +INTR_RATE | 0–7 | 0 | Random interrupt rate. 0 = none |
| +DBG_REQ_RATE | 0–7 | 0 | Random debug request rate. 0 = none. Needs +DBGROM |

Both generators start 100 cycles after reset. Each one waits a random
(rand mod 2^(7 − rate) + 1) × 10 cycles, so higher rates mean shorter gaps,
then raises its request:

- **Interrupts**: a random subset of the lines that are not masked in
  intr_mask (0x8380_0108; all masked at reset). The lines stay high until
  the test acknowledges them by writing their bits to intr_ack
  (0x8380_0104); the generator waits until all of them are acknowledged
  before it draws the next set. A test that never unmasks a line sees no
  interrupts.
- **Debug requests**: debug_req goes high (with probability one half per
  draw) and stays high until the debug ROM writes the debug_req register
  (0x8380_0140). Independently, a test can raise debug_req itself by
  writing 1 to bit 0 of that register.

To stop interrupts during a test, write 0x3ffff to intr_mask and then
acknowledge any pending lines.

### Random seed

All random stimulus uses $urandom, seeded by the simulator:

| Simulator | Fixed seed | Random seed |
|---|---|---|
| VCS | +ntb_random_seed=&lt;n&gt; | +ntb_random_seed_automatic (the seed is printed in the log) |
| Verilator | +verilator+seed+&lt;n&gt; | Choose n yourself |

Record the seed of any failing random run so it can be replayed.

## Start-up messages

Every run prints its configuration first, for example:

```
TB> Loading test isa_test1
TB> Test timeout =     1000000
TB> MemDataWidth = 65, CFG.pmode_cfg = 1
TB> INSTR_GNTW =  0, INSTR_RESPW =  0, DATA_GNTW =  0, DATA_RESPW =  0
TB> INSTR_ERR_RATE = 0, DATA_ERR_RATE = 0
TB> INTR_RATE = 0, DBG_REQ_RATE = 0, STAT_MCYCLE = 0
TB> DUT: Kudu configuration parameters
TB> DUT: CHERIoTEn = 1, DualIssue = 1
TB> DUT: EarlyLoad = 1, DCahceEn = 1, TSMapSize = 1024
TB> UseDWMult = 0
TB> DUT: IrStageBypass = 1, IfRdataBypass = 0, UnalignedFetch = 0
TB> DUT: PrefetchDepth = 3, IrS0Depth = 4
TB> DUT: IfCompDecEn = 0, IrCompDecEn = 1, IfBTCacheEn = 0
TB> DUT: PredictBhtSize = 32, PredictUseBtb = 0
TB> DUT: AltEnable = 1, PredictRA = 1
```

Check these lines first when a run does not behave as expected: they show
the configuration the simulator was actually built and started with.
