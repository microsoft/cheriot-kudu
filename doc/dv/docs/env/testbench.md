# Testbench

The top level is
[sim/tb/tb_kudu_top.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/tb_kudu_top.sv).
It instantiates kudu_top with the configuration selected by the
KUDU_PPL_CFG define, the instruction and data memory models, the tracer and
the statistics modules.

| File | Role |
|---|---|
| tb_kudu_top.sv | Top level: clock/reset, plusarg handling, random interrupts and debug requests, end-of-test detection |
| data_mem_model.sv | Instruction and data memory, wait-state and bus-error injection, MMIO registers (UART, interrupt control, debug and trigger helpers, pmode control), riscv-tests tohost monitor |
| mem_obi_if.sv | OBI bus interface between the core and the memory models |
| sparse_mem.cpp | Sparse DPI memory used in DII mode |
| kudu_dv_pkg.sv | Shared testbench types and helpers |
| kudu_stats.sv, ibex_stats.sv | Performance statistics |
| kudu_branch_log.sv | Branch-prediction log |
| tb_fifo.sv | Testbench FIFO |

## End of test

A simulation ends on a UART write with bit 7 set (UART at 0x8380_0200,
aliased to 0x1000_0000; other writes print a character), on +TIMEOUT, on a
riscv-tests tohost write (with +RISCV_TEST_SUITE), or, in DII mode, after
+RVFI_MAX RVFI packets.

## Plusargs

| Plusarg | Meaning |
|---|---|
| +TEST=name | Load bin/name.vhx (bin/name.elf in DII mode) |
| +BINDIR=dir | Directory of test images (default ./bin) |
| +TIMEOUT=n | Timeout in cycles (default 1e6) |
| +RVFI_MAX=n | DII mode: stop after n RVFI packets |
| +DBGROM=name | Load a debug ROM |
| +BOOT_ADDR=hex | Boot address (default 0x8000_0000) |
| +PMODE=n | cheri_pmode_i: 0 = RV32 mode, 1 = CHERIoT mode (default), 2 = controlled by the test through the MMIO register at 0x8380_0180 (bit 0, reset 0); values of 3 and above are not supported. Only meaningful on the CHERIoT build (simv) |
| +INSTR_GNT_WMAX, +INSTR_RESP_WMAX, +DATA_GNT_WMAX, +DATA_RESP_WMAX | Maximum random grant and response wait states |
| +INSTR_ERR_RATE, +DATA_ERR_RATE | Random bus-error injection rate |
| +INSTR_ERR_ADDR=hex, +DATA_ERR_ADDR=hex | Bus error on every access to one address |
| +INTR_RATE=0..7 | Random interrupt rate (0 = none) |
| +DBG_REQ_RATE=0..7 | Random debug-request rate (0 = none; needs +DBGROM) |
| +RISCV_TEST_SUITE | Use the riscv-tests tohost protocol to end the test |
| +STAT_MCYCLE | Statistics control |

Notes for test writers:

- Random interrupts are seen only for lines the test unmasks in intr_mask
  (0x8380_0108; 1 = masked, reset all masked). A pending line stays raised
  until it is acknowledged by a write to 0x8380_0104.
- Random bus errors never hit the 4 KB page at 0x8000_0000–0x8000_0FFF, so
  trap handlers and their data should live there when random errors are
  enabled. +INSTR_ERR_ADDR and +DATA_ERR_ADDR still fault inside that page.
- With +PMODE=2, cheri_pmode_i changes in the cycle after the response to
  the store to 0x8380_0180, while younger instructions may already be in
  flight. Switch with the sequence in the integration guide
  ([Switching cheri_pmode_i at run time](https://microsoft.github.io/cheriot-kudu/integration/clock-reset/#pmode-switch)):
  interrupts off, the store, a poll of misa.X until it shows the new mode,
  then fence.i. rtl_cov_pmode_switch is the reference test.

## Interface assumptions

The testbench drives the core within the integration rules recorded in
[integration_issues.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/integration_issues.md):
interrupt lines and debug_req must not be withdrawn before they are taken
(INT-1, INT-2), and the word above the early-load region must be free of
side effects (INT-3). See [Integration issues](../bugs/integration.md).
