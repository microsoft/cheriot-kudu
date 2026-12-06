# Memory map requirements

The core has no fixed memory map; the SoC decides where memory and
peripherals live. A few addresses and regions are set by the build
configuration or by the core's address decoders, and the memory behind them
must meet the rules on this page.

| Region | Set by | Default | Requirement |
|---|---|---|---|
| Boot code | boot_addr_i | first fetch at {boot_addr_i[31:8], 0x80} | Fetchable at reset release |
| Early-load region | decode_early_load_addr | 0x8000_0000–0x80FF_FFFF | No read side effects, and the first word above it too (INT-3) |
| dcache region | decode_dcache_addr | 0x8000_0000–0x80FF_FFFF | Not written by other masters while the dcache is on |
| Revocable heap | HeapBase, TSMapSize | 0x8000_0000, 256 KiB | Covered by the revocation map RAM |
| Return-address window | RALimitLo, RALimitHi | 0x8000_0000–0x8003_FFFF | Should cover the code; performance only |
| Debug entry | DmHaltAddr, DmExcAddr | 0x8400_0000, 0x8400_0008 | Debug ROM, fetchable |
| Instruction bus | — | — | Safe to read speculatively |

## Boot address

The core starts at {boot_addr_i[31:8], 0x80}, and the trap vector (mtvec, or
MTCC in CHERIoT mode) starts at {boot_addr_i[31:2], 2'b00}. A trap taken
before software sets mtvec therefore goes to the boot address itself. A
common layout is a trap stub at the 256-byte-aligned boot address and the
reset code at offset 0x80. See
[Clock, reset and static inputs](clock-reset.md#static-inputs).

## Early-load region

With **EarlyLoad** = 1, a load (LB to LW, or CLC; not LR) whose address is in
the early-load region is sent to the bus in the EX1 stage, before its
CHERIoT bounds, permission and tag checks have finished. The checks are
applied when the response returns. If they fail, the load faults and its
data is discarded, **but the memory read has already happened**. So:

- The early-load region must contain only memory without read side effects:
  RAM or ROM, never a device register whose read changes state (such as a
  FIFO or a clear-on-read status register).
- Software cannot use capabilities to protect read-sensitive locations in
  the region.

### INT-3: the word above the region

!!! warning "Requirement INT-3"
    The first word above the early-load region (0x8100_0000 by default) must
    also be free of read side effects.

The region is decoded from the load's base address only. A misaligned load
that starts in the last 3 bytes of the region is split, and its second half,
in the next word above the region, is also sent early. See
[Integration issues](https://microsoft.github.io/cheriot-kudu/dv/bugs/integration/).

## dcache region

With **DCacheEn** = 1, integer loads and stores to the dcache region pass
through a small, write-through data cache (4 lines of one word) that
forwards load data to dependent instructions before the bus response
returns. The bus access still happens, and the register file is written from
the bus response, but the forwarded value comes from the cache. The cache
does not snoop the bus:

- If another master (DMA, a second core, a debug module) writes a word that
  the core has cached, a dependent instruction can see the old value.
- A device register whose value changes by itself would give the same
  problem.

So keep the dcache region for memory that only this core writes, or keep
the shared buffers outside it. Otherwise clear **cpu_ctrl.dcache_en** while
other masters write to the region (clearing it invalidates all lines), or
narrow the region with a custom decode. This caution follows from the design
of the dcache; it is not a scenario covered by the verification
environments, which have a single bus master.

See [dcache](https://microsoft.github.io/cheriot-kudu/design/backend/load-store/#dcache)
in the design document.

## Customising the decoders

Both regions are decoded by two functions in
[rtl/ls_pipeline.sv](https://github.com/microsoft/cheriot-kudu/blob/main/rtl/ls_pipeline.sv).
To change them, define **KUDU_CUSTOM_ADDR_DECODE** and put a file named
**kudu_custom_addr_decode.sv** on the include path, with both functions:

```systemverilog
// kudu_custom_addr_decode.sv - included inside module ls_pipeline
function automatic logic decode_early_load_addr (logic [31:0] addr);
  // 1 = loads to addr may be issued early (no read side effects)
  return (addr[31:20] == 12'h800);     // example: 0x8000_0000 - 0x800F_FFFF
endfunction

function automatic logic decode_dcache_addr (logic [31:0] addr);
  // 1 = integer accesses to addr may use the dcache
  return (addr[31:20] == 12'h800);
endfunction
```

- Keep the functions combinational and simple: they are on the load issue
  path.
- INT-3 applies to the upper end of every early-load range.
- The functional-coverage assertions that check the region boundaries
  assume the default decode and are compiled out under
  KUDU_CUSTOM_ADDR_DECODE.

## Revocation map and heap

The revocable heap starts at **HeapBase** and spans TSMapSize × 256 bytes.
Place the heap allocator's memory inside it, and provide a map RAM of
TSMapSize 32-bit words that is readable by the core's revocation port and
writable by software through the data bus. See
[Revocation map interface](interfaces/tsmap.md).

## Return-address prediction window

With **PredictRA** = 1, the core predicts returns (jumps through ra) only
when ra lies in [RALimitLo × 4 KiB, RALimitHi × 4 KiB). Set the window to
cover the code that makes calls. Returns outside it are not predicted; this
costs performance, not correctness.

## Debug addresses

On entering debug mode, the core jumps to **DmHaltAddr**; on an exception in
debug mode, to **DmExcAddr**. Map the debug module's ROM there, on the
instruction bus and the data bus. See [Interrupts and debug](irq-debug.md#debug).

## Instruction bus

Fetch is speculative (see
[What the core fetches](interfaces/fetch.md#what-the-core-fetches)): map
only memory on the instruction bus, and answer unmapped addresses with an
error response rather than hanging.

## Bus errors for unmapped addresses

Return an error response (instr_err_i or data_err_i) for unmapped
addresses. Never leave a request ungranted or a grant unanswered: the core
waits forever for the response, and no timeout exists inside the core.
