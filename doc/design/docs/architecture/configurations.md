# Pipeline configurations

Kudu's front end can be built with 4, 5 or 6 pipeline stages. The choice
trades clock frequency against fetch-to-issue latency, and therefore against
the branch-mispredict penalty. The back end (issuer, execution pipelines and
commit) is the same in every configuration.

## How a configuration is selected

Configuration is a single struct, not a set of module parameters.
**rtl/kudu_cfg_pkg.sv** defines the type **kudu_cfg_t** and four constants:

| Constant | Stages | Front-end stages (IF rdata – s0 – s1) | Notes |
|---|---|---|---|
| **KuduCfg1** | 5 | 1-0-1 | Default |
| **KuduCfg1x** | 5 | 1-0-1 | KuduCfg1 with CJALRErrEn = 0 (CHERIoT 1.0 compatible) |
| **KuduCfg2** | 4 | 0-1-0 | Shortest pipeline |
| **KuduCfg3** | 6 | 1-1-1 | Most timing slack |

The testbench picks one with the **KUDU_PPL_CFG** define and passes it to the
core as the **CFG** parameter. New configurability belongs in **kudu_cfg_t**,
not in a new module parameter. Every field is described in
[Top-level parameters](../config/parameters.md).

## Front-end register stages

Two fields decide where the front-end flops are:

- **IfRdataBypass**: when 0, the 64-bit instruction-memory read data is
  registered before alignment. When 1, alignment works on the raw memory
  output.
- **IrStageBypass[1:0]**: bit 0 makes the IR s0 FIFO write-through (no cycle);
  bit 1 removes the s1 register so s0 feeds decode directly.

![Front-end register stages for CFG1, CFG2 and CFG3](../img/kudu_cfg_pipeline.svg)

## Timing budget per cycle

The diagram below shows which logic shares each clock cycle. Navy bars are
pipeline flops; the dashed grey outline is the synchronous instruction-memory
read. Block widths are qualitative, not synthesis data.

![Front-end timing budget for CFG1, CFG2 and CFG3](../img/kudu_cfg_timing.svg)

| Configuration | Critical cycle |
|---|---|
| CFG1 | Cycle 3: rdata register → align → s0 write-through → RVC expand → decode → s1, in parallel with align → branch predict → next fetch address |
| CFG2 | Cycle 2: raw memory rdata → align → branch predict → fetch address in one cycle. This is why CFG2 uses a BTB, a 16-entry BHT, and no RA prediction or ALT path. Cycle 3 holds decode, register-file read and issue. |
| CFG3 | Align and branch predict in cycle 3; RVC expand and decode in cycle 4. Most slack, at the cost of one more cycle of fetch-to-issue latency. |

## Parameter differences

| Parameter | CFG1 | CFG2 | CFG3 | Effect |
|---|---|---|---|---|
| IfRdataBypass | 0 | **1** | 0 | Instruction rdata register |
| IrStageBypass | 2'b01 | **2'b10** | 2'b00 | [0] s0 write-through, [1] no s1 |
| IfCompDecEn / IrCompDecEn | 0 / 1 | **1 / 0** | 0 / 1 | Where RVC instructions are expanded |
| PredictUseBtb / PredictBhtSize | 0 / 32 | **1 / 16** | 0 / 32 | Branch target source, history size |
| PredictRA | 1 | **0** | 1 | Return-address prediction |
| AltEnable | 1 | **0** | 1 | [ALT](../frontend/fetch.md#alternate-path-alt) fall-through buffer |
| PrefetchDepth / IrS0Depth | 3 / 4 | **2 / 2** | 3 / 4 | Buffer depths |

All other fields (DCacheEn, EarlyLoad, DualIssue, RV32M/B/A, debug trigger
settings, TSMAP size) are the same in every shipped configuration.

!!! warning "Prohibited combination"
    UnalignedFetch = 1 together with AltEnable = 1 is not supported. The
    functional-coverage model stops simulation with a fatal error if a
    configuration enables both.
