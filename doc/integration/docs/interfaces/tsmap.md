# Revocation map interface

CHERIoT temporal safety uses a revocation bitmap (TSMAP), with one bit per 8
bytes of heap. When a tagged capability is loaded, the core looks up the bit
for the capability's base address; if it is set, the core clears the tag of
the loaded capability. The allocator sets and clears the bits.

The map lives in a RAM outside the core. The core reads it through the
revocation map port; software writes it through the data bus. The block is
[rtl/cheri_trvk_stage.sv](https://github.com/microsoft/cheriot-kudu/blob/main/rtl/cheri_trvk_stage.sv),
described in the design document under
[Load/store pipeline](https://microsoft.github.io/cheriot-kudu/design/backend/load-store/#cheri_trvk_stage).

## Signals

| Port | Dir | Width | Description |
|---|---|---|---|
| **tsmap_cs_o** | out | 1 | Read enable |
| **tsmap_addr_o** | out | 16 | Word index into the map |
| **tsmap_rdata_i** | in | 32 | Map word |

## Protocol

The port is a synchronous RAM read port with a fixed latency of one cycle,
and no handshake.

!!! warning "No backpressure"
    tsmap_rdata_i cannot be stalled, backpressured or delayed. Connect the
    port directly to the map RAM, not through the bus matrix.

- In cycle N the core raises tsmap_cs_o with tsmap_addr_o.
- The core samples tsmap_rdata_i at the end of cycle N + 1. A synchronous
  SRAM that registers the address at the clock edge and returns data in the
  next cycle meets this directly.
- The core cannot stall the read: the RAM must answer every read with no
  wait states. If the map RAM is shared with another port, give the core's
  port priority, or use a true dual-port RAM.
- Reads can come on consecutive cycles.

![Revocation map read](../img/tsmap_read.svg){ .wave }

## Addressing

For a loaded capability with base address **base**:

```
granule      = (base - HeapBase) >> 3       // 8-byte granule index
tsmap_addr_o = granule[20:5]                // 32-bit word index
bit          = granule[4:0]                 // bit within tsmap_rdata_i
```

So word k of the map covers the 256 bytes from HeapBase + 256 * k, and bit b
of that word covers the 8 bytes from HeapBase + 256 * k + 8 * b.

The result is used only if granule[31:5] < **TSMapSize** and the capability
is not a sealing capability. tsmap_cs_o is still raised for capabilities
outside the map; such reads, at any 16-bit address, must complete normally,
and their data is ignored. A RAM smaller than 65536 words can ignore the
upper address bits.

## Sizing the map

| Parameter | Rule |
|---|---|
| **HeapBase** | Start of the heap that the allocator revokes. Capabilities with a base below HeapBase wrap to a large granule index and are not checked. |
| **TSMapSize** | Number of 32-bit map words. The revocable heap is TSMapSize × 256 bytes from HeapBase. At most 65536 (tsmap_addr_o is 16 bits), which covers 16 MiB. |
| Map RAM | TSMapSize × 32 bits, read by the core and written by software. |

The default (KuduCfg1) is HeapBase = 0x8000_0000 and TSMapSize = 1024, which
covers 256 KiB of heap with a 4 KiB map.

## Writing the map

Software (the allocator) writes the map through the data bus, so the map RAM
also needs a port on the data bus. In the testbench the map is mapped at
0x8300_0000.

- Make a write visible on the core's read port by the time the write
  response (data_rvalid_i) returns, so that a capability load issued after
  the store sees the new bit.
- Return data_rdata_i[64] = 0 for map reads; the map holds no capabilities.

## Enabling the check

The check runs only when all of the following hold: CHERIoTEn = 1,
cheri_pmode_i = 1, and cpu_ctrl.tsafe_en = 1 (its reset value in CHERIoT
builds). See
[cpu_ctrl](https://microsoft.github.io/cheriot-kudu/design/config/cpu-ctrl/#effective-temporal-safety).

In a build with CHERIoTEn = 0 the port is unused: tsmap_cs_o and
tsmap_addr_o are 0. Tie tsmap_rdata_i to 0.
