# Instruction fetch interface

The fetch unit
([rtl/prefetch_buffer64.sv](https://github.com/microsoft/cheriot-kudu/blob/main/rtl/prefetch_buffer64.sv))
reads 64 bits at a time and keeps several requests in flight. It follows the
[common rules](index.md#common-rules); this page adds what is specific to
fetch.

## Signals

| Port | Dir | Width | Description |
|---|---|---|---|
| **instr_req_o** | out | 1 | Fetch request |
| **instr_gnt_i** | in | 1 | Grant |
| **instr_addr_o** | out | 32 | Address, 8-byte aligned (bits [2:0] are 0) |
| **instr_rvalid_i** | in | 1 | Response valid |
| **instr_rdata_i** | in | 64 | Bits [31:0] are the word at instr_addr_o, bits [63:32] the word at instr_addr_o + 4 |
| **instr_err_i** | in | 1 | Bus error; only with instr_rvalid_i |

## Pipelined requests

The fetch unit issues a new request each cycle while its FIFO has room. It
does not wait for a response before the next request, and it does not wait
for the grant to compute the next address.

![Fetch: pipelined requests](../img/fetch_basic.svg){ .wave }

In this example the bus grants A and A+8 at once, then inserts one wait state
for A+16: the request and its address stay on the bus until the grant in
cycle 4. The responses return one cycle after each grant. With
IfRdataBypass = 0 the core registers the response, so the data reaches the
fetch FIFO one cycle after instr_rvalid_i.

## Outstanding requests

At most **PrefetchDepth** requests (3 in KuduCfg1, 2 in KuduCfg2) are
outstanding, counting from the grant to the response. A request also needs
room in the fetch FIFO for its data, so the actual number can be lower. A
bus with a long response latency should therefore accept at least
PrefetchDepth requests to keep the core fed.

![Fetch: outstanding requests](../img/fetch_outstanding.svg){ .wave }

Here the bus grants three requests without responding, so the core drops
instr_req_o in cycle 4 until responses come back. Responses must return in
the order of the grants.

## Branches do not cancel bus requests

When the core redirects fetch (a taken branch, jump, trap, mispredict or
fence.i), it does not withdraw anything from the bus:

- A request that has been raised but not yet granted stays on the bus, with
  the same address, until it is granted. The new target is requested after
  that.
- Requests already granted still get their responses. The core discards the
  data.

![Fetch: a branch does not cancel bus requests](../img/fetch_branch.svg){ .wave }

In the example, A+16 is requested in cycle 1 and not granted. The branch to
B in cycle 2 does not change instr_addr_o: A+16 stays until its grant in
cycle 3, and B is requested in cycle 4. D(A+8) and D(A+16) are returned and
discarded. If no request is pending when a branch resolves, the branch
target goes on the bus in the same cycle (instr_addr_o is a late output; see
[timing paths](index.md#timing-paths-at-the-boundary)).

Stability of ungranted requests is proven formally (fv2 Bus_InstrReqHold in
[fv2/check/checks.sv](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/check/checks.sv)).

## Bus errors

Signal a failed fetch by raising instr_err_i with instr_rvalid_i. The rdata
of an error response is ignored.

![Fetch: bus error](../img/fetch_error.svg){ .wave }

An error does not trap at once. It marks the instructions in that 64-bit
word; the core takes an instruction access fault (mcause 1) only if one of them reaches execution. Errors on
prefetched words that are never executed, for example past the end of code
or on a discarded path, are harmless.

## What the core fetches

Fetch is speculative. Besides the program path, the core fetches:

- sequentially ahead of the current instruction, as far as the fetch FIFO
  has room;
- predicted branch and jump targets, and the alternate (fall-through) path
  when AltEnable = 1;
- the trap vector and the debug addresses (DmHaltAddr, DmExcAddr) when it
  takes a trap or enters debug mode.

So every address reachable on the instruction bus must be safe to read
speculatively: map memory there, not devices with read side effects. Return
an error for unmapped addresses; the core faults only if it executes from
them.

## Unaligned fetch

With **UnalignedFetch** = 1 the address is only 4-byte aligned. No
predefined configuration uses it, it is not verified, and its fetch-error
handling is incomplete; leave it at 0.
