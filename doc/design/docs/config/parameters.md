# Top-level parameters

The core's top module, **kudu_top**, has four parameters:

| Parameter | Type | Default | Description |
|---|---|---|---|
| **CHERIoTEn** | bit | 0 | Build in CHERIoT capability support. When 0 the core is a plain RV32 core and cheri_pmode_i has no effect. |
| **CFG** | kudu_cfg_t | KuduCfg1x | Micro-architecture configuration struct; see [below](#the-kudu_cfg_t-struct). |
| **UseDWMult** | bit | 0 | Use the Synopsys DesignWare multiplier in the multiply/divide unit instead of the generic one. |
| **RvfiDumpEn** | bit | 0 | Simulation only: make the instruction tracer print every RVFI packet. |

!!! note "CHERIoTEn and the CHERIoT define"
    The data-bus width **MemW** comes from **super_pkg**, which is set by the
    **CHERIoT** macro: 65 bits (32-bit word, 32-bit capability metadata and a
    tag) when it is defined, 32 bits otherwise. Build CHERIoT cores with both
    the macro defined and CHERIoTEn = 1. The testbench derives CHERIoTEn from
    the same macro.

## The kudu_cfg_t struct

All other build-time options are fields of one struct, **kudu_cfg_t**, defined
in **rtl/kudu_cfg_pkg.sv**. New configurability belongs in this struct rather
than in a new module parameter.

### Predefined configurations

| Constant | Pipeline | Notes |
|---|---|---|
| **KuduCfg1** | 5 stages | Default for simulation (KUDU_PPL_CFG = 1) |
| **KuduCfg1x** | 5 stages | KuduCfg1 with CJALRErrEn = 0, for CHERIoT 1.0 compatibility. Default of the CFG parameter. |
| **KuduCfg2** | 4 stages | Shortest pipeline, simpler branch prediction |
| **KuduCfg3** | 6 stages | Most timing slack |

The testbench selects one with the **KUDU_PPL_CFG** define. The front-end
differences are drawn in
[Pipeline configurations](../architecture/configurations.md).

### Fields

#### Memory system and CHERIoT

| Field | KuduCfg1 | Description |
|---|---|---|
| **DCacheEn** | 1 | Build the load data cache in the LS pipeline. Also makes **cpu_ctrl.dcache_en** writable. |
| **EarlyLoad** | 1 | Allow early (EX1) loads to the early-load region, currently addresses 0x80xx_xxxx. Use it only for memory without read side effects. See [Load/store pipeline](../backend/load-store.md). |
| **HeapBase** | 0x8000_0000 | Start of the heap region covered by the revocation map (TSMAP). |
| **TSMapSize** | 1024 | TSMAP size in 32-bit words. Each bit covers 8 bytes, so 1024 words cover 256 KiB of heap. |
| **CJALRErrEn** | 1 | Raise the CJALR target-check errors computed by the branch unit at issue. Set to 0 for CHERIoT 1.0 compatibility (KuduCfg1x). |

#### ISA

| Field | KuduCfg1 | Description |
|---|---|---|
| **RV32M** | 1 | Multiply/divide instructions. When 0 they are illegal. |
| **RV32B** | 1 | Bit-manipulation instructions (Zba, Zbb, Zbc, Zbs). |
| **RV32A** | 1 | Atomic instructions (LR/SC and AMOs). When 0 they are illegal. |

#### Issue

| Field | KuduCfg1 | Description |
|---|---|---|
| **DualIssue** | 1 | Allow IR1 to issue in the same cycle as IR0. When 0 the core is single-issue. |

#### Front end

| Field | KuduCfg1 | Description |
|---|---|---|
| **UnalignedFetch** | 0 | Unaligned 64-bit instruction fetch. Not used by any predefined configuration, and fetch-error handling for it is incomplete (see fetch_fifo64.sv). Must not be combined with AltEnable = 1. |
| **IfRdataBypass** | 0 | 1 = no register on the instruction-memory read data. |
| **IrStageBypass** | 2'b01 | Bit 0: IR s0 FIFO write-through. Bit 1: no s1 register. |
| **IfCompDecEn** | 0 | Expand compressed (RVC) instructions in the IF stage. |
| **IrCompDecEn** | 1 | Expand compressed (RVC) instructions in the IR stage. |
| **PrefetchDepth** | 3 | Fetch FIFO depth, in 64-bit entries. |
| **IrS0Depth** | 4 | IR s0 FIFO depth. |

#### Branch prediction

| Field | KuduCfg1 | Description |
|---|---|---|
| **PredictUseBtb** | 0 | Look branch and JAL targets up in tables (BTB, 4-entry JTB) instead of computing them; better for timing. |
| **PredictBhtSize** | 32 | Number of branch-history-table entries. |
| **PredictRA** | 1 | Return-address prediction. Also makes **cpu_ctrl.ra_pdt_en** writable. |
| **RALimitHi** / **RALimitLo** | 0x080040 / 0x080000 | Address window, in 4 KiB units, for return-address prediction (0x8000_0000 to 0x8004_0000 by default). Values of ra outside the window are ignored. |
| **AltEnable** | 1 | Build the [ALT](../frontend/fetch.md#alternate-path-alt) table, which keeps the fall-through path of predicted-taken branches to cut the mispredict penalty. Also makes **cpu_ctrl.alt_en** writable. |

#### Debug

| Field | KuduCfg1 | Description |
|---|---|---|
| **DbgTriggerEn** | 1 | Implement the debug trigger CSRs. When 0 they are illegal. |
| **BrkptNum** | 2 | Number of hardware breakpoint triggers. |
| **DmHaltAddr** | 0x8400_0000 | Debug-module entry address on halt. |
| **DmExcAddr** | 0x8400_0008 | Debug-module address for exceptions taken in debug mode. |

!!! warning "Prohibited combination"
    UnalignedFetch = 1 with AltEnable = 1 is not supported. The functional
    coverage model stops simulation with a fatal error if both are set.
