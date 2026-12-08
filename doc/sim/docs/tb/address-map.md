# Address map

## Plain mode

| Region | Address range (decoded) | Size (aliased within the range) | Fetch | Data | Notes |
|---|---|---|---|---|---|
| DRAM | 0x8000_0000 – 0x8007_FFFF | 256 KB (2^15 × 65-bit words: 64 data bits plus a tag) | Yes, first 128 KB only | Read/write, capabilities | Test image loaded here |
| TSRAM | 0x8300_0000 – 0x8307_FFFF | 4 KB (1024 × 32 bits) | No | Read/write, 32-bit | Revocation map; also read by the core's TSMAP port |
| MMIO test registers | 0x8380_0000 – 0x8380_03FF | 1 KB | No | Read/write, 32-bit | See below |
| UART | 0x8380_0200, alias 0x1000_0000 | one word | No | Write | Character output and simulation stop |
| tohost | 0x8000_8000, 0x8000_8004 | two words, inside DRAM | — | Write | Pass/fail protocol for riscv-tests (when enabled) |
| Debug ROM | 0x8400_0000 – 0x8407_FFFF | 8 KB (1024 × 64 bits) | Yes | **No** (bus error) | Loaded with +DBGROM |
| Anything else | | | Bus error | Bus error | |

Points to note:

- **Fetch is limited to the first 128 KB of DRAM.** The fetch path indexes
  DRAM with one bit fewer than the data path, so a fetch from
  0x8002_0000 – 0x8003_FFFF returns the code at 0x8000_0000 – 0x8001_FFFF.
  Code must sit below 0x8002_0000; data can use the full 256 KB.
- **The debug ROM is fetch-only.** Data loads and stores to it return a bus
  error, so debug ROM code must keep its data (saved registers, flags) in
  DRAM or in the MMIO scratch registers.
- **The first 4 KB page (0x8000_0000 – 0x8000_0FFF) never gets a random
  bus error**, on either the fetch or the data side. Put trap handlers, and
  any data they use, in this page when a test enables random errors;
  elsewhere a random error can hit the handler itself and recurse. The
  page is not exempt from +INSTR_ERR_ADDR / +DATA_ERR_ADDR, and TSRAM random
  errors are not exempt.
- Accesses inside a decoded range but beyond the physical size alias (wrap
  around). They do not return an error.
- **TSRAM is reset to zero** at every reset, to match the cheriot-sail
  model. The DUT's TSMAP port reads the same array through a second,
  read-only port (32-bit word index tsmap_addr), with the read data one
  cycle after tsmap_cs and no wait states. The DUT's configuration matches
  this: TSMapSize = 1024 words, and the revocation map covers the heap from
  0x8000_0000.
- The UART address lies inside the MMIO range; reading it returns
  0xdeadbeef like any other unmapped MMIO word.

The test linker scripts use this map:
[link_test.ld](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tests/link_test.ld)
(CHERIoT tests) and
[link_test_rv32.ld](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tests/link_test_rv32.ld)
(RV32 tests). See [Hand-written tests](../tests/manual.md#memory-layout).

### MMIO test registers

All registers are 32-bit and reset to zero unless stated.

| Address | Name | Access | Function |
|---|---|---|---|
| 0x8380_0000 | scratch0 | RW | Scratch register (used by debug ROM code, which cannot write its own memory) |
| 0x8380_0004 | scratch1 | RW | Scratch register |
| 0x8380_0100 | err_enable | W | Bit 0: allow random fetch errors. Bit 1: allow random DRAM data errors. The rates come from +INSTR_ERR_RATE and +DATA_ERR_RATE. Reads as 0xdeadbeef |
| 0x8380_0104 | intr_ack | W | Write 1s to clear the matching pending interrupt lines (bit layout as intr_mask) |
| 0x8380_0108 | intr_mask | W | 1 = masked. Bit 0 external, bit 1 software, bit 2 timer, bits 17:3 fast interrupts 0–14. Resets to all ones (all masked) |
| 0x8380_0140 | debug_req | RW | Write: bit 0 sets the level of the MMIO debug request line; any write also acknowledges a random debug request. Read: bits 31:24 count writes with bit 0 = 1, bits 23:16 count writes with bit 0 = 0 |
| 0x8380_0144 | dcsr_r | RW | Mailbox: debug ROM writes dcsr here for the test to read |
| 0x8380_0148 | dcsr_w | RW | Mailbox: test writes a dcsr value here for the debug ROM to apply |
| 0x8380_014C | tmatch_ctrl0 | RW | Bit 2 only: trigger 0 control mailbox for debug tests |
| 0x8380_0150 | tmatch_ctrl1 | RW | Bit 2 only: trigger 1 control mailbox |
| 0x8380_0154 | tmatch_val0 | RW | Trigger 0 match-value mailbox |
| 0x8380_0158 | tmatch_val1 | RW | Trigger 1 match-value mailbox |
| 0x8380_0180 | pmode | RW | Bit 0 drives cheri_pmode_i when the run uses +PMODE=2 |
| 0x8380_0200 | UART | W | See below |

Unmapped MMIO words read as 0xdeadbeef. The mailbox registers have no
hardware effect; they are a convention between debug tests and their debug
ROMs (see [sim/tests/dbg_test*.c and debug_rom*.S](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests)).

Random TSRAM data errors are not gated by err_enable; only by
+DATA_ERR_RATE.

With +PMODE=2, cheri_pmode_i changes in the cycle after the response
(data_rvalid) of the store to the pmode register, while younger instructions
may already have been fetched and decoded in the old mode. Switch with the
sequence in the integration guide,
[Switching cheri_pmode_i at run time](https://microsoft.github.io/cheriot-kudu/integration/clock-reset/#pmode-switch):
interrupts off, the store, a poll of misa.X (bit 23) until it shows the new
mode, then fence.i, with only mode-independent instructions in between. The
SW_TO1 and SW_TO0 macros in
[sim/tests_2/rtl_cov_pmode_switch/test.S](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tests_2/rtl_cov_pmode_switch/test.S)
are working examples.

### UART and tohost

**UART** (default): a store of a value with bit 7 clear to 0x8380_0200 or
0x1000_0000 prints that character on the simulator's standard output. A
store with bit 7 set (the test library's stop_sim() writes 0xff) stops the
test: see [Outputs and end of test](outputs.md).

**tohost** replaces the UART when the RISCV_TEST_SUITE define or the
+RISCV_TEST_SUITE plusarg is set. A store of 1 to 0x8000_8000 followed by a
store of 0 to 0x8000_8004 prints "RISCV Test passed :)" and stops the test;
any other value at 0x8000_8000 followed by 0 at 0x8000_8004 prints
"RISCV Test failed :(". The UART is ignored in this mode. The tohost words
are ordinary DRAM; the riscv-tests images in sim/run/bin are built so that
their tohost symbol lands at 0x8000_8000.

## DII mode (sparse memory)

In DII mode there is no address decoding: every address in the 4 GB space
is ordinary read/write memory, for fetches and data, with a capability tag
per 64-bit word. There are no bus errors.

What remains special:

| Address | Behaviour |
|---|---|
| 0x8380_0200, 0x1000_0000 | UART (writes are also stored in memory). A stop write does not end a DII run |
| 0x8000_8000, 0x8000_8004 | tohost, when enabled |
| 0x8300_0000 + 4 × n | Word n of the revocation map, as read by the TSMAP port |

Everything else that plain mode puts at fixed addresses is absent: there
are no MMIO registers (so no interrupt mask, no pmode register, no debug
mailboxes), and the debug ROM range is plain memory. The core still starts
at the boot address plus 0x80 (0x8000_0080 by default), and traps go to
the forced mtvec of 0x807f_0000, so the ELF must place code at both.
