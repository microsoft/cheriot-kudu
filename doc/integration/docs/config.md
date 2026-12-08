# Configuration

The core is configured at three levels:

| Level | What | Set by |
|---|---|---|
| Build time | Four **kudu_top** parameters, one of which is the **CFG** struct | The SoC's instance of kudu_top |
| Reset | cheri_pmode_i, boot_addr_i, hart_id_i | Tie-offs (cheri_pmode_i can also be switched by software); see [Static inputs](clock-reset.md#static-inputs) |
| Run time | The **cpu_ctrl** CSR (0x7C0) | Boot software; see [cpu_ctrl](https://microsoft.github.io/cheriot-kudu/design/config/cpu-ctrl/) |

This page explains how to choose the build-time values. The meaning of every
field is described in the design document,
[Top-level parameters](https://microsoft.github.io/cheriot-kudu/design/config/parameters/).

## Top-level parameters

| Parameter | Default | How to set it |
|---|---|---|
| **CHERIoTEn** | 0 | 1 for a CHERIoT core, and define the **CHERIoT** macro for every RTL file. 0 for a plain RV32 core, with the macro undefined. Always set it explicitly: the default builds a plain RV32 core. |
| **CFG** | — | Always pass it explicitly; the default value is not one of the configurations described here. See [Choosing CFG](#choosing-cfg). |
| **UseDWMult** | 0 | 0 unless the Synopsys DesignWare library is available. 1 replaces the generic multiplier with DW_mult_pipe, which needs the DW02_mult and DW_mult_pipe models in simulation and dw_foundation in synthesis. |
| **RvfiDumpEn** | 0 | Leave at 0. It only affects the simulation tracer, which is not built without the RVFI define. |

!!! warning "CHERIoTEn and the CHERIoT macro must agree"
    The data-bus width comes from the CHERIoT macro, not from CHERIoTEn
    (**super_pkg.sv**): 65 bits with the macro, 32 without. The two supported
    builds are CHERIoTEn = 1 with the macro, and CHERIoTEn = 0 without it.
    Mixed settings are not built by any flow.

A CHERIoT build can still run plain RV32 software: drive cheri_pmode_i = 0.
It can also boot in RV32 mode and switch to CHERIoT mode later; see
[Switching cheri_pmode_i at run time](clock-reset.md#pmode-switch).
A build with CHERIoTEn = 0 is smaller but can never run CHERIoT code.

```systemverilog
kudu_top #(
  .CHERIoTEn (1'b1),                    // with +define+CHERIoT
  .UseDWMult (1'b0),
  .CFG       (kudu_cfg_pkg::KuduCfg1)
) u_kudu (
  .clk_i, .rst_ni,
  // ...
);
```

## Choosing CFG

Use one of these configurations from **rtl/kudu_cfg_pkg.sv**. They differ
mainly in the number of front-end pipeline stages, which trades clock frequency against
branch-mispredict penalty
([Pipeline configurations](https://microsoft.github.io/cheriot-kudu/design/architecture/configurations/)).

| Constant | Stages | Use it when | Verification |
|---|---|---|---|
| **KuduCfg1** | 5 | Recommended starting point. | Full simulation regression, coverage campaign, formal (fv1 and fv2) |
| **KuduCfg2** | 4 | The clock is slow enough for a 4-stage front end, and the shorter mispredict penalty matters. | Simulation only; not in the sign-off regression, coverage or formal |
| **KuduCfg3** | 6 | Frequency matters more than branch penalty. | Simulation only; not in the sign-off regression, coverage or formal |

As a rough guide to the frequency trade-off: in the synthesis experiments
(**syn/experiments.md**, Experiment 4) KuduCfg1 came within about 0.27 ns of a
2.0 ns clock, while KuduCfg2 needed about 3.0 ns.

## Customising a configuration

Start from a predefined configuration and override only the fields that
describe the SoC. A constant function keeps every other field at the verified
value:

```systemverilog
module soc_core import kudu_cfg_pkg::*; ( /* ports */ );

  function automatic kudu_cfg_t soc_kudu_cfg();
    kudu_cfg_t cfg = KuduCfg1;
    cfg.HeapBase   = 32'h2004_0000;  // revocable heap
    cfg.TSMapSize  = 2048;           // 2048 words: 512 KiB of heap
    cfg.RALimitLo  = 21'h20000;      // return-address prediction window:
    cfg.RALimitHi  = 21'h20040;      //   0x2000_0000 - 0x2004_0000
    cfg.DmHaltAddr = 32'h0000_0800;  // debug module ROM
    cfg.DmExcAddr  = 32'h0000_0808;
    return cfg;
  endfunction

  localparam kudu_cfg_t SocKuduCfg = soc_kudu_cfg();

  kudu_top #(
    .CHERIoTEn (1'b1),
    .CFG       (SocKuduCfg)
  ) u_kudu ( /* ... */ );

endmodule
```

This pattern compiles in VCS for both simulation and SYNTHESIS builds. For
tools that cannot pass a struct parameter, the synthesis experiments pass
CFG as its packed 315-bit value; a wrapper like the one above avoids that.

### SoC fields

These fields describe the memory map and the system. Set them for every SoC.

| Field | How to set it |
|---|---|
| **HeapBase**, **TSMapSize** | The revocable heap and the size of its revocation map; see [Sizing the map](interfaces/tsmap.md#sizing-the-map). TSMapSize ≤ 65536. |
| **RALimitLo**, **RALimitHi** | The address window, in 4 KiB units, in which return addresses are predicted. Cover the code that makes calls; see [Return-address prediction window](memory-map.md#return-address-prediction-window). Ignored when PredictRA = 0. |
| **DmHaltAddr**, **DmExcAddr** | The debug module's halt and exception entry points; see [Debug addresses](memory-map.md#debug-addresses). |
| **EarlyLoad** | 1 if the early-load region has no read side effects (see [Early-load region](memory-map.md#early-load-region)); otherwise 0, or change the region with KUDU_CUSTOM_ADDR_DECODE. |
| **DCacheEn** | 1 if no other bus master changes the dcache region while the cache is enabled (see [dcache region](memory-map.md#dcache-region)). With 0 the cache is not built and cpu_ctrl.dcache_en reads 0. |

### ISA and issue

| Field | How to set it |
|---|---|
| **RV32M**, **RV32B**, **RV32A** | Match the ISA string the software is compiled for. When a field is 0 its instructions are illegal. Only the value 1 is verified. |
| **DualIssue** | Keep at 1. 0 makes the core single-issue; that build is not verified. |
| **CJALRErrEn** | Keep at 1: CJALR target-check errors are raised as exceptions, as the CHERIoT architecture requires. |

### Debug

| Field | How to set it |
|---|---|
| **DbgTriggerEn** | 1 to provide hardware breakpoints to the debugger. With 0 the trigger CSRs are illegal. |
| **BrkptNum** | Number of hardware breakpoints. At least 1, even when DbgTriggerEn = 0, because it sizes ports. All predefined configurations use 2. |

### Front-end fields

The remaining fields define the front-end pipeline and the branch
predictor. They depend on each other, so take them as a set from KuduCfg1,
KuduCfg2 or KuduCfg3 rather than changing them one by one.

| Field | KuduCfg1 | KuduCfg2 | KuduCfg3 | Constraint |
|---|---|---|---|---|
| **IfRdataBypass** | 0 | 1 | 0 | 1 puts instr_rdata_i on a combinational path into the aligner; see [Timing paths](interfaces/index.md#timing-paths-at-the-boundary). |
| **IrStageBypass** | 2'b01 | 2'b10 | 2'b00 | 2'b11 is not used. |
| **IfCompDecEn** | 0 | 1 | 0 | Set exactly one of IfCompDecEn and IrCompDecEn: with neither, compressed instructions are not expanded. |
| **IrCompDecEn** | 1 | 0 | 1 | |
| **PrefetchDepth** | 3 | 2 | 3 | Fetch FIFO depth, which is also the maximum number of outstanding fetch requests. Only 2 and 3 are used. |
| **IrS0Depth** | 4 | 2 | 4 | Power of 2, at least 2. |
| **PredictUseBtb** | 0 | 1 | 0 | |
| **PredictBhtSize** | 32 | 16 | 32 | Power of 2. |
| **PredictRA** | 1 | 0 | 1 | Not supported in the KuduCfg2 front end (PredictUseBtb = 1). |
| **AltEnable** | 1 | 0 | 1 | Not supported together with UnalignedFetch = 1. |
| **UnalignedFetch** | 0 | 0 | 0 | Keep at 0: not used by any configuration, and its fetch-error handling is incomplete. |

PredictRA, AltEnable and DCacheEn only add a feature, and each has a
cpu_ctrl bit (ra_pdt_en, alt_en, dcache_en) that switches it off at run time.
To measure their effect, clear the bit rather than rebuilding: the build
stays a verified one.

## Configuration checklist

- [ ] CHERIoTEn and the CHERIoT macro agree.
- [ ] CFG is passed explicitly, and is KuduCfg1 or derived from it with only
      SoC fields changed.
- [ ] HeapBase and TSMapSize match the heap and the map RAM.
- [ ] RALimitLo and RALimitHi cover the code.
- [ ] DmHaltAddr and DmExcAddr match the debug module.
- [ ] EarlyLoad and DCacheEn match the memory map.
- [ ] UseDWMult = 1 only if DesignWare is in both the simulation and the
      synthesis flows.
