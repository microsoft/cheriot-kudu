# Hand-written tests

## Layout

Each test is a directory under
[sim/tests](https://github.com/microsoft/cheriot-kudu/tree/main/sim/tests),
named after the test:

| Test type | Files in the test directory | Shared code | Linker script |
|---|---|---|---|
| CHERIoT | **test_main.c** (defines mymain), **cheri_atest.S** | **csrc_cheri/**: startup.S, cstart.c, util.c | **link_test.ld** |
| RV32 | **test_main.c** (defines mymain), **rv32_atest.S** | **csrc_rv32/**: startup.S, vector.S, cstart.c, util.c | **link_test_rv32.ld** |
| Debug | as CHERIoT, plus **debug_rom.S** | as CHERIoT | **link_test.ld**, and **link_dbgrom.ld** for the ROM |

The assembly file is always linked in, even if the test does not use it;
an empty one is fine. Existing tests to copy from:

| Test | Type | Content |
|---|---|---|
| hello_world | RV32 | Prints a message and stops |
| isa_test1, isa_test1a, isa_test2, isa_test2a, isa_test3 | CHERIoT | Capability instructions and faults (bounds, seal, tsafe, jumps, load/store faults) |
| cheri_test1 | CHERIoT | Capability instruction checks (a variant of isa_test3) |
| isa_test_csr | CHERIoT | CSR access |
| rv32_test1, rv32_test_csr, rv32_test_dcache | RV32 | RV32 instructions, CSRs, data cache |
| dbg_test1, step_exec | Debug | Debug mode entry, debug ROM, single step |
| coremark | CHERIoT or RV32 | CoreMark benchmark (separate build scripts) |

## Program start-up

**CHERIoT** (csrc_cheri/startup.S, linked at 0x8000_0080, the reset PC):

1. Reads the memory root capability from mtdc and derives the stack
   pointer at 0x8001_fff0.
2. Installs the default trap handler (the mtvec label in startup.S) in mtcc.
3. Sets mstatus.MIE and MPIE, clears MPP.
4. Builds cgp, the bounded capability for global data, from
   __cgp_start to __cgp_end.
5. Calls cstart(root, cap_relocs, n), which fills in the capability
   relocations, derives the UART pointer (0x8380_0200) from the root, calls
   **mymain()** and then **stop_sim()**.

The default trap handler acknowledges interrupts (writes 3 to intr_ack:
external and software lines) and returns with mret, so an exception
returns to the faulting instruction. Tests that expect faults install their
own handler; isa_test1's cheri_atest.S is an example.

**RV32** (csrc_rv32/startup.S): a vector table (vector.S, every entry
jumps to default_handler) is linked at 0x8000_0000, where mtvec points out
of reset; startup code at 0x8000_0080 sets sp to 0x8001_ff00, enables
interrupts in mstatus and calls cstart, which calls mymain() and
stop_sim().

## Memory layout

| Address | CHERIoT (link_test.ld) | RV32 (link_test_rv32.ld) |
|---|---|---|
| 0x8000_0000 | .pcc start | Vector table |
| 0x8000_0080 | startup.S, then all code and read-only data | startup.S, then .tohost and code |
| 0x8000_4000 | .cgp: data, sdata, bss | sbss, rodata, data, bss |
| 0x8001_fff0 / 0x8001_ff00 | Top of stack (grows down) | Top of stack |

Keep in mind the testbench limits (see [Address map](../tb/address-map.md)):
code must be below 0x8002_0000; the first 4 KB page is the only one free of
random bus errors; and there is no data memory beyond 0x8004_0000 except
TSRAM and MMIO.

## Printing and ending a test

From csrc_cheri/util.h (the RV32 library is the same):

| Function | Effect |
|---|---|
| prints(char \*s) | Writes up to 100 characters of s to the UART |
| send_char(c) | Writes one character. c must be below 0x80 |
| stop_sim() | Writes 1 / 0 to the tohost words and 0xff to the UART, which ends the simulation |
| get_tmrval() | Returns a fixed-step fake timer (+100000 per call), so traces match the reference model. Build with -DUSE_MCYCLE_TICK to read mcycle instead |

The convention for self-checking tests is to print "Test passed" or
"Test failed" (and any diagnostic) before returning from mymain(). A test
does not need to call stop_sim() itself; cstart does after mymain()
returns. In assembly, a store of 0xff to 0x8380_0200 stops the test the same
way.

## Using testbench features from a test

- **Interrupts**: run with +INTR_RATE=n and unmask the wanted lines by
  clearing their bits in intr_mask (0x8380_0108). The handler must
  acknowledge each line through intr_ack (0x8380_0104), or the line stays
  high and the core re-enters the handler at once.
- **Random bus errors**: run with +INSTR_ERR_RATE / +DATA_ERR_RATE and set
  bits 0 and 1 of err_enable (0x8380_0100). Put the trap handler and its data
  in 0x8000_0000 – 0x8000_0FFF.
- **Debug**: build the program and its ROM with build_dbg_test.sh and run
  with +DBGROM=debug_rom. Raise a debug request by writing 1 to 0x8380_0140
  (or run with +DBG_REQ_RATE). The ROM runs at 0x8400_0000 (DmHaltAddr;
  exceptions inside debug mode go to 0x8400_0008), cannot store to itself,
  and must write 0x8380_0140 to drop the request before dret. It is linked
  at 0x8004_0000 but executed at 0x8400_0000, so ROM code must be
  position-independent. The dcsr_r, dcsr_w and tmatch registers are
  mailboxes for passing values between the test and the ROM.
- **Switching pmode**: run with +PMODE=2 and write bit 0 of 0x8380_0180 (see
  [Address map](../tb/address-map.md#mmio-test-registers) for the ordering
  rules).

## Building

Run the build scripts from **sim/tests** with the test name:

```
cd sim/tests
../scripts/build_test.sh isa_test1         # CHERIoT
../scripts/build_test_rv32.sh rv32_test1   # RV32
../scripts/build_dbg_test.sh dbg_test1     # CHERIoT + debug_rom.vhx
../scripts/build_coremark.sh               # CoreMark, CHERIoT
../scripts/build_coremark_rv32.sh          # CoreMark, RV32
```

The CoreMark scripts set their own defines and output names (for example
**coremark.cheriot_mcycle**, built with -DUSE_MCYCLE_TICK so CoreMark times
itself with mcycle; run it with +STAT_MCYCLE=1 to get statistics for the
timed region only). Edit POSTFIX and DEFS at the top of the script for
other variants.

Each script compiles into **sim/tests/work/** (object files, .elf, .bin,
and a disassembly in **&lt;test&gt;.dis**) and copies **&lt;test&gt;.vhx** and
**&lt;test&gt;.elf** to **sim/run/bin**, where +TEST finds them.

Compiler options:

- CHERIoT: clang -target riscv32-unknown-unknown -mcpu=cheriot
  -mabi=cheriot -mxcheri-rvc -mrelax -Oz -nostdlib -DCHERIOT.
- RV32: gcc -march=rv32imac_zicsr -mabi=ilp32 -mcmodel=medany -O2
  -nostdlib -ffreestanding.

A CHERIoT test can run on simv with the default +PMODE=1. An RV32 test runs
on simv32, or on simv with +PMODE=0.

## riscv-tests { #riscv-tests }

The riscv-tests images (the rv32ui, rv32ua, rv32uzba, rv32uzbb, rv32uzbc and
rv32uzbs families, for example rv32ui-p-add) in
**sim/run/bin** are converted from a riscv-tests build by
**sim/scripts/conv_riscv_test.sh &lt;name&gt;** (a 128-byte pad is added so the
test entry lands at the reset PC, 0x8000_0080). They report through
tohost, so run them with +RISCV_TEST_SUITE, and on simv also +PMODE=0:

```
./simv32 +TEST=rv32ui-p-add +RISCV_TEST_SUITE +TIMEOUT=10000
./simv   +TEST=rv32ui-p-add +RISCV_TEST_SUITE +PMODE=0 +TIMEOUT=10000
```
