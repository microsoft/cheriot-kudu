# CHERIoT-Kudu integration guide

This guide is for engineers who put the CHERIoT-Kudu core into an SoC. It
describes what the core expects from its surroundings: the ports and their
timing, the bus protocols, the memory map, and how to choose the build
configuration. It does not describe the internal micro-architecture; for that
see the [design document](https://microsoft.github.io/cheriot-kudu/design/).
The [verification document](https://microsoft.github.io/cheriot-kudu/dv/)
describes how the core is verified.

CHERIoT-Kudu is a 32-bit RISC-V core (RV32IMAC with the Zba, Zbb, Zbc and Zbs
bit-manipulation extensions, plus the CHERIoT capability extension), with an
in-order, dual-issue pipeline. In CHERIoT mode the integer base is RV32E:
only x0 to x15 are usable. The top module
is **kudu_top**
([rtl/kudu_top.sv](https://github.com/microsoft/cheriot-kudu/blob/main/rtl/kudu_top.sv)).

## The core in an SoC

![CHERIoT-Kudu in an SoC](img/soc.svg){ .wave }

The instruction fetch and data ports are bus masters on the SoC bus matrix,
which connects them to memory, the debug module ROM, peripherals and the
write port of the revocation map RAM. The revocation map port bypasses the
bus matrix and connects directly to a read port of the map RAM.

!!! warning "The revocation map read cannot be stalled"
    tsmap_rdata_i has no handshake: the core samples it exactly one cycle
    after tsmap_cs_o. Connect the port directly to a dedicated RAM read port
    (or a port on which the core always has priority), never through the bus
    matrix or any logic that can add wait states. See
    [Revocation map interface](interfaces/tsmap.md#protocol).

The core has three memory-side ports:

| Port | Purpose | Protocol |
|---|---|---|
| [Instruction fetch](interfaces/fetch.md) | 64-bit instruction fetch | req/gnt + rvalid, up to PrefetchDepth requests outstanding |
| [Data](interfaces/data.md) | Loads, stores, capability accesses, atomics | req/gnt + rvalid, one transaction outstanding |
| [Revocation map](interfaces/tsmap.md) | Reads the CHERIoT revocation bitmap (TSMAP) | Fixed one-cycle synchronous read, no handshake; cannot be stalled or delayed |

## Integration checklist

Each item links to the page that explains it.

**Interfaces**

- [ ] The fetch and data buses return exactly one response per grant, in
      order, at least one cycle after the grant, and keep data_rvalid_i free
      of any combinational path from data_req_o
      ([bus interfaces](interfaces/index.md)).
- [ ] instr_err_i, data_err_i and data_sc_fail_i are driven only together
      with the matching rvalid and are 0 otherwise.
- [ ] For a CHERIoT build, data memory stores one tag bit per 8-byte granule,
      and every write updates it from data_wdata_o[64], so integer writes
      clear it ([capability accesses](interfaces/data.md#capability-accesses)).
- [ ] LR/SC reservations and the read-write pair of an AMO are kept atomic by
      the memory system ([atomics](interfaces/data.md#atomics)).
- [ ] The revocation map RAM returns read data one cycle after tsmap_cs_o,
      with no wait states ([revocation map](interfaces/tsmap.md)).

**Memory map**

- [ ] The early-load region, and the first word above it, are free of read
      side effects (INT-3, [memory map](memory-map.md#early-load-region)).
- [ ] Data in the dcache region is not changed by other bus masters while
      the dcache is enabled ([memory map](memory-map.md#dcache-region)).
- [ ] boot_addr_i, DmHaltAddr and DmExcAddr point to fetchable memory
      ([memory map](memory-map.md)).

**Clock, reset, interrupts and debug**

- [ ] rst_ni is asserted asynchronously and released synchronously to clk_i
      ([clock and reset](clock-reset.md)).
- [ ] boot_addr_i and hart_id_i are tied off, or changed only in reset
      ([static inputs](clock-reset.md#static-inputs)).
- [ ] cheri_pmode_i is tied off, or switched by software through a
      control register that follows the
      [run-time switch protocol](clock-reset.md#pmode-switch), with its
      false path removed.
- [ ] Interrupt lines stay asserted until acknowledged at their source (INT-1),
      and debug_req_i stays asserted until the hart has halted (INT-2)
      ([interrupts and debug](irq-debug.md)).

**Build**

- [ ] CHERIoTEn and the CHERIoT define are set together
      ([configuration](config.md#top-level-parameters)).
- [ ] CFG is KuduCfg1 or a configuration derived from it
      ([configuration](config.md#choosing-cfg)).
- [ ] The file list keeps the package order, and synthesis defines
      SYNTHESIS ([files and synthesis](files-build.md)).

## Conventions

- Signal names are those of the kudu_top ports. A suffix _i is an input, _o
  an output, and _ni an active-low input.
- In the timing diagrams, the numbers above the clock count rising edges.
  A signal shown changing just after an edge is a register output or a
  combinational function of register outputs. Inputs are sampled at the next
  rising edge.
- All interfaces are synchronous to clk_i, on its rising edge.
