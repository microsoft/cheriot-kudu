# Bus interfaces

The fetch and data interfaces use the same request/grant, response-valid
handshake (an OBI-like protocol with separate address and response phases).
The revocation map interface is a plain synchronous RAM read port.

## Common rules

**Address phase.**

- The core raises **req** with the address and attributes. The bus accepts
  the request by raising **gnt** in a cycle where req is high; that cycle is
  the handshake.
- Once raised, req stays high and the address and every attribute stay
  stable until the grant. The core never withdraws a request, even when a
  branch or trap makes it unwanted.
- **gnt** may be raised in the same cycle as req (zero wait states), or any
  number of cycles later. Raise gnt only while req is high; verification
  covers only that case.
- req does not depend combinationally on gnt, so a combinational grant (for
  example from an arbiter) does not create a loop.

**Response phase.**

- Every granted request gets exactly one response: **rvalid** high for one
  cycle, with rdata and err valid in that cycle.
- Responses come back in the order the requests were granted, at least one
  cycle after the grant. rvalid in the same cycle as the grant is not
  allowed.
- There is no response back-pressure: the core always accepts rvalid.
- **err**, and data_sc_fail_i on the data interface, must be 0 whenever
  rvalid is 0. The verification environments assume this, and the fetch
  unit samples instr_err_i without qualifying it by instr_rvalid_i.
- The core may not use the data of a response (for example after a branch,
  or for a failed early load), but the bus must still return it.

## Differences between the two buses

| | Fetch | Data |
|---|---|---|
| Data width | 64 bits | 32 bits, or 65 with CHERIoT |
| Address alignment | 8 bytes | 4 bytes (8 bytes for capabilities) |
| Outstanding requests | up to **PrefetchDepth** (2 or 3) | 1 |
| Next request in the rvalid cycle | not from the rvalid of that cycle | yes, combinationally from data_rvalid_i |
| Response inputs registered at the boundary | yes when IfRdataBypass = 0 | no |
| Attributes | none | we, be, is_cap, amo_flag |

## Timing paths at the boundary

Plan the SoC timing budget for these paths:

| Path | Kind | Notes |
|---|---|---|
| instr_addr_o, instr_req_o | late output | Depend combinationally on the branch resolution in the EX stage, a long path inside the core. Register the request in the interconnect if the bus has little budget. |
| instr_rdata_i, instr_rvalid_i, instr_err_i | early input with IfRdataBypass = 0 | Registered at the boundary (KuduCfg1, KuduCfg3). With IfRdataBypass = 1 (KuduCfg2) they feed the fetch FIFO and decode directly. |
| data_rvalid_i to data_req_o, data_addr_o, data_we_o, data_be_o, data_wdata_o | combinational | The next request, or the second half of a split access, can start in the response cycle. data_rvalid_i must not depend combinationally on data_req_o, or a loop forms. |
| data_rdata_i, data_err_i, data_sc_fail_i | late input | Feed the load alignment, CHERIoT checks and write-back. |
| tsmap_rdata_i | input | Sampled into the revocation check one cycle after tsmap_cs_o. |

## Bus timing that has been verified

The protocol rules above are the contract. Simulation and formal
verification have exercised these bus behaviours:

| Environment | Grant latency | Response latency | Other |
|---|---|---|---|
| Simulation testbench ([mem_obi_if.sv](https://github.com/microsoft/cheriot-kudu/blob/main/sim/tb/mem_obi_if.sv)) | 0 to 15 random wait states (+INSTR_GNT_WMAX, +DATA_GNT_WMAX) | 1 to 16 cycles after the grant (+INSTR_RESP_WMAX, +DATA_RESP_WMAX) | random bus errors, 8-deep command FIFO |
| fv1 formal ([fv1/fv_fcov_env.sv](https://github.com/microsoft/cheriot-kudu/blob/main/fv1/fv_fcov_env.sv)) | fetch 0 to 3, data 0 to 1 cycles | exactly 1 cycle | |
| fv2 end-to-end proof ([fv2/check/top.sv](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/check/top.sv)) | fetch 0 to 3, data 0 to 1 cycles by default | 1 cycle by default; longer with the E2E_*RSP_MAX defines | proves request stability on both buses |

See the [verification document](https://microsoft.github.io/cheriot-kudu/dv/)
for details.
