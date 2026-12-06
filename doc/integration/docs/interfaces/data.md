# Data interface

The load/store unit
([rtl/load_store_unit.sv](https://github.com/microsoft/cheriot-kudu/blob/main/rtl/load_store_unit.sv))
drives one data access at a time. It follows the
[common rules](index.md#common-rules); this page adds what is specific to
data accesses.

## Signals

| Port | Dir | Width | Description |
|---|---|---|---|
| **data_req_o** | out | 1 | Request |
| **data_gnt_i** | in | 1 | Grant |
| **data_we_o** | out | 1 | 1 = write |
| **data_addr_o** | out | 32 | Word address; bits [1:0] are 0 |
| **data_be_o** | out | 4 | Byte enables, for reads and writes |
| **data_is_cap_o** | out | 1 | Capability access (CHERIoT builds) |
| **data_amo_flag_o** | out | 4 | {AMO write, AMO read, SC, LR} |
| **data_wdata_o** | out | MemW | Write data |
| **data_rvalid_i** | in | 1 | Response valid |
| **data_rdata_i** | in | MemW | Read data |
| **data_err_i** | in | 1 | Bus error; only with data_rvalid_i |
| **data_sc_fail_i** | in | 1 | SC failed; only with data_rvalid_i |

MemW is 65 in a CHERIoT build and 32 otherwise. Bits [31:0] carry the data
word; bits [63:32] and [64] are used by capability accesses (see
[below](#capability-accesses)).

## One transaction at a time

The core has at most one data transaction outstanding. The next request,
including the second half of a misaligned access, can be raised in the same
cycle as the response to the previous one. data_req_o and the attributes are
then driven combinationally from data_rvalid_i, so **data_rvalid_i must not
depend combinationally on data_req_o**.

![Data: load then store](../img/data_basic.svg){ .wave }

A word load from A is granted at once and answered in the next cycle. In the
same cycle, the core raises the halfword store to B; the bus delays its grant
by one cycle and its response by one more. data_err_i stays low.

Every request and its attributes (data_addr_o, data_we_o, data_be_o,
data_wdata_o for writes, data_is_cap_o, data_amo_flag_o) stay stable until
the grant. This is proven formally (fv2 Bus_DataReqHold, dcache
Obi_ReqStable) and checked in simulation (fcov AssertBusAttrStable).

## Byte enables and data alignment

data_addr_o is always word aligned; data_be_o selects the bytes.

| Access | Offset (addr[1:0]) | First data_be_o | Second data_be_o |
|---|---|---|---|
| Byte | 0 / 1 / 2 / 3 | 0001 / 0010 / 0100 / 1000 | — |
| Halfword | 0 / 1 / 2 | 0011 / 0110 / 1100 | — |
| Halfword | 3 | 1000 | 0001 (next word) |
| Word | 0 | 1111 | — |
| Word | 1 / 2 / 3 | 1110 / 1100 / 1000 | 0001 / 0011 / 0111 (next word) |
| Capability | 0 (8-byte aligned) | 1111 | — |

**Writes.** Store data is rotated onto the byte lanes: byte k of the
register goes to lane (k + offset) mod 4. For a split store, both halves
drive the same rotated word; data_be_o picks the lanes for each half. The
memory must write only the enabled bytes.

**Reads.** The memory may return the whole word; the core uses data_be_o
internally to pick the bytes, sign- or zero-extend them, and merge the two
halves of a split load. For a non-capability read, drive
data_rdata_i[64:32] to 0.

## Misaligned accesses

A word or halfword access that crosses a word boundary becomes two bus
transactions, to the lower word first and then the next word, back to back.

![Data: misaligned load](../img/data_misaligned.svg){ .wave }

- The two halves are not atomic. Another master can access memory between
  them, and a store can be half done if its second half faults.
- If either half returns an error, the core takes a load or store access
  fault with mtval = the address of the failing half.
- Device registers that are sensitive to access width should be accessed
  with aligned accesses only; this is a software rule.

## Capability accesses

In a CHERIoT build, CLC and CSC transfer a 64-bit capability plus its tag in
one transaction:

- data_is_cap_o = 1, data_be_o = 1111, and the address is 8-byte aligned (a
  misaligned capability access faults before reaching the bus).
- data_wdata_o and data_rdata_i carry **{tag, upper word, lower word}**: bit
  [64] is the tag, bits [63:32] the word at address + 4 (the capability
  metadata), bits [31:0] the word at the address (the capability address).
  The memory treats the 64 data bits as opaque.

![Data: capability store and load](../img/data_cap.svg){ .wave }

### Tag memory requirements

Capability integrity depends on the memory system:

1. Every memory that may hold capabilities stores **one tag bit per
   8-byte-aligned granule**.
2. **Every write** updates the tag of the granule it touches from
   data_wdata_o[64]. Non-capability writes, of any size, drive
   data_wdata_o[64] = 0, so they clear the tag. A memory that only writes
   the tag on capability writes lets software forge capabilities.
3. A capability read returns the tag in data_rdata_i[64].
4. Memories and devices that cannot store tags ignore data_wdata_o[64] and
   return data_rdata_i[64] = 0. A capability loaded from them is untagged.
5. Other bus masters (DMA, debug) that write tagged memory must clear the
   tag of each granule they write.

The testbench memory model
([sim/tb/data_mem_model.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/data_mem_model.sv))
implements rules 1 to 4.

## Atomics

With RV32A = 1, the core issues LR, SC and AMO accesses, marked by
data_amo_flag_o. The memory system implements the reservation and the
atomicity; the core does not.

| data_amo_flag_o | data_we_o | Meaning |
|---|---|---|
| 0000 | any | Ordinary access |
| 0001 | 0 | LR.W: load and set a reservation |
| 0010 | 1 | SC.W: store only if the reservation is still valid |
| 0100 | 0 | AMO read (first half of an AMO) |
| 1000 | 1 | AMO write (second half of an AMO) |

### LR and SC

![Data: LR and SC](../img/data_lrsc.svg){ .wave }

- On an LR, the memory system sets a reservation for the address.
- On an SC, it checks the reservation. If the reservation is valid, it
  writes and returns data_sc_fail_i = 0. Otherwise it must **not write**,
  and returns data_sc_fail_i = 1 with data_rvalid_i. The core writes
  data_sc_fail_i to rd (0 = success).
- A write by any master to the reserved address, and any SC, clears the
  reservation. The reservation set may be larger than the word (for example
  one reservation for the whole memory, as in the testbench, which sets it
  on every LR and clears it on every write).
- LR and SC are never early loads and are never served by the dcache.

### AMOs

The core executes an AMO (AMOSWAP, AMOADD and so on) as two data
transactions: a read with data_amo_flag_o = 0100, then a write of the result
to the same address with data_amo_flag_o = 1000. The core issues no other
data access between them.

![Data: AMO](../img/data_amo.svg){ .wave }

- In a single-master system, the pair is atomic as issued.
- With other masters, the interconnect or memory must keep the pair atomic,
  for example by locking the target from the AMO read until the AMO write
  completes.
- If the read returns an error, the core takes a fault and does not issue
  the write. A lock taken on the read must then be released by the error
  response.

## Bus errors

Signal a failed access by raising data_err_i with data_rvalid_i.

![Data: bus error](../img/data_error.svg){ .wave }

The core takes a load access fault (mcause 5) or a store/AMO access fault
(mcause 7), with mtval = the address of the failing transaction. For a load
the read data is ignored and rd is not written.

Accesses that fail the CHERIoT checks (bounds, permissions, tag, alignment)
normally fault before reaching the bus: data_req_o is not raised. The
exception is an early load; see
[Memory map requirements](../memory-map.md#early-load-region).

The core has no PMP, so there is no PMP error path on this interface.
