# Outputs and end of test

## How a run ends

| Event | Mode | Message | Then |
|---|---|---|---|
| UART stop: a store with bit 7 set to the UART | Plain | TB> Simulation stopped by UART request @ N cycles | Stimulus is switched off, statistics are printed, and the simulation finishes 5 cycles later |
| tohost pass or fail (riscv-tests) | Plain | RISCV Test passed :) or RISCV Test failed :(, then the UART stop message | As for the UART stop |
| +RVFI_MAX instructions retired | DII | TB> Simulation stopped after N RVFI packets | Finishes at once |
| UART stop | DII | TB> Simulation stopped by UART request @ N cycles | Stimulus off and statistics printed, but the run continues until +RVFI_MAX or +TIMEOUT |
| +TIMEOUT cycles reached | Both | TB> Simulation timed out after N cycles | Finishes 5 cycles later, without statistics |

The testbench does not decide whether a test passed. The verdict comes
from one of:

- the test's own UART output (for example "Test passed :-)", printed by the
  self-checking tests before they stop);
- the tohost message, for riscv-tests;
- a comparison of the instruction trace against a golden trace, from
  cheriot-ibex or the cheriot-sail model (see
  [Comparing traces](../run/vcs.md#comparing-traces));
- for DII runs, an offline comparison of the RVFI log with the TestRIG
  reference model.

A timeout always means failure. The regression scripts treat it as such.

## Output files

All files are written to the directory the simulator is started in, and
each run overwrites them. Rename or move them before the next run in the
same directory; the regression scripts run each test in its own directory.

| File | Written | Contents |
|---|---|---|
| **trace_kudu_core.log** | Always | One line per retired instruction (see below) |
| **rvfi_kudu_core.log** | DII mode only | One multi-line record per RVFI packet: order, halt, trap, intr, pc_rdata, pc_wdata, insn, rs1/rs2/rd addresses and data, memory address, masks and data |
| **tb_kudu_top.fsdb** | VCS builds without -nowave | Waveform of the full hierarchy (see [Debugging with Verdi](../debug.md)) |
| **kudu.branch.log** | VCS only, once the test reads mcycle | One line per branch while the mcycle window is open: cycle, instruction count, PC, target, taken, mispredicted |
| Simulator log | Always (stdout) | TB> configuration lines, the test's UART output, end message, statistics |

### Instruction trace

```
Time      Cycle  PC        Insn      Decoded instruction   Register and memory contents
185000    9      80000092  0823135b  CH.cincaddrimm c6,c6,130  x6:0x8000008e+0x15e0e0000  x6=0x80000110+0x15e0e0000
...
70305000  7021   80000d50  00052223  csw  x0,4(c10)       x10:0x80004024+0x17e005824  x0:0x00000000 PA:0x80004028 store:0x00000000
53015000  5292   8000069e  004404e7  -->CH.cjalr c0,4(c8) x8:0x83800804+0x026380000  x0=0x00000000+0x000000000
```

- **Time** is the simulation time (ps under VCS); **Cycle** counts from
  reset. Instructions on the same cycle retired together (dual issue).
- **xN:value** is a source register read, **xN=value** a register write. For
  a capability, the value is the address followed by + and the 33-bit
  metadata (tag and compressed bounds and permissions).
- Memory accesses add **PA:** (the address) and **load:** or **store:**
  (the data).
- **-->** before the mnemonic marks an instruction that trapped.

The SystemVerilog tracer and the C++ one (TraceDPI) produce the same
format. **sim/scripts/clean_trace.pl** strips the timing columns to make a
**.clog** file that can be diffed against the golden model's trace; see
[Comparing traces](../run/vcs.md#comparing-traces).

### Statistics

At a UART stop, **kudu_stats** prints counters for the statistics window
(from cycle 100, or between mcycle reads with +STAT_MCYCLE=1):

```
TB> STAT: cycle_cnt          =  ...,  issue_cnt         =  ...
TB> STAT: dual_issue_cnt     =  ...,  single_issue_cnt  =  ...,  idle_cnt = ...
TB> STAT: Branch stats ---------------------------------------------
TB> STAT: pc_set_cnt         =  ...,  alt_apply_cnt     =  ...
TB> STAT: ir0_branch_mis_cnt =  ...,  ir0_mis_not_taken =  ...
TB> STAT: IR0 stats ------------------------------------------------
TB> STAT: ir0_hazard_cnt     =  ...,  ir0_raw_cnt       =  ...
...
```

They cover issue rate, branch prediction, hazards and stalls per issue
slot, and the data cache. Statistics are not available under Verilator.
