# Files and build

## Source files

The RTL is the flat directory **rtl/**, one module per file. Compile the
files in this order (the same order as **sim/run/kudu.vcs.f**):

1. Packages: **cheri_pkg.sv**, **csr_pkg.sv**, **super_pkg.sv**,
   **kudu_cfg_pkg.sv**.
2. The RTL modules, ending with **kudu_top.sv**:

    ```
    dual_fifo.sv          stage_fifo.sv        wt_fifo.sv
    waw_tracking_fifo.sv  regfile.sv           ir_decoder.sv
    ir_stage.sv           issuer.sv            fetch_fifo64.sv
    prefetch_buffer64.sv  compressed_decoder.sv if_stage.sv
    alu_decoder.sv        rv32_alu.sv          cheri_alu.sv
    alu_pipeline.sv       load_store_unit.sv   lsu_if.sv
    dcache.sv             cheri_trvk_stage.sv  ls_pipeline.sv
    multdiv32.sv          mult_pipeline.sv     committer.sv
    branch_unit.sv        branch_predict.sv    ibex_counter.sv
    ibex_csr.sv           cs_registers.sv      cmplx_unit.sv
    kudu_top.sv
    ```

3. Simulation only, and only with the RVFI define: **tracer_pkg.sv**,
   **tracer_dpi.cpp** and **tracer.sv**.

Put **rtl/** on the include path: cs_registers.sv includes
**ibex_pmp_reset_default.svh** from there. The **prim/** directory and the
testbench files are not needed in an SoC build.

When adding an RTL file to the core, add it to **sim/run/kudu.vcs.f**,
**sim/run/kudu_dw.vcs.f**, **sim/verilator/kudu.verilator.f** and
**syn/kudu_read_design.tcl**. These lists are maintained by hand.

## Defines

| Define | Use |
|---|---|
| **CHERIoT** | Required for a CHERIoT build (CHERIoTEn = 1); sets the 65-bit data bus. Leave undefined for an RV32 build. See [Top-level parameters](config.md#top-level-parameters). |
| **SYNTHESIS** | Define for synthesis and equivalence checking. Removes simulation-only debug and statistics signals, and the tracer hook. |
| **KUDU_CUSTOM_ADDR_DECODE** | Replace the early-load and dcache address decoders with **kudu_custom_addr_decode.sv** from the include path. See [Customising the decoders](memory-map.md#customising-the-decoders). |
| **RVFI** | Simulation only: instantiate the instruction tracer. Requires the tracer files. |
| **DII_SIM** | Testbench only: makes mcycle reads return a pseudo-random sequence for DII runs. Never define it in an SoC build. |
| **FORMAL**, **KUDU_FORMAL_RTL** | Formal flows only. |
| **FPGA_XILINX** | Optional: maps the performance counters onto Xilinx DSP blocks. |

The SoC build therefore needs CHERIoT (for a CHERIoT core), SYNTHESIS for
synthesis, and optionally KUDU_CUSTOM_ADDR_DECODE.

## Simulation

The repository's simulation flows are a reference for compile options:

| Flow | File list | Notes |
|---|---|---|
| VCS | **sim/run/kudu.vcs.f** | Run **./vcscomp** from **sim/run**; it builds both a CHERIoT and an RV32 model. See [Building and running with VCS](https://microsoft.github.io/cheriot-kudu/sim/run/vcs/) in the simulation guide. |
| VCS with DesignWare | **sim/run/kudu_dw.vcs.f** | Adds KUDU_DW_MULT and the DW02_mult and DW_mult_pipe models from **$dwRoot**. Use with UseDWMult = 1. |
| Verilator | **sim/verilator/kudu.verilator.f** | Same sources, with lint warnings suppressed. No coverage. |

When simulating the core inside an SoC, define RVFI and add the tracer files
to get **trace_kudu_core.log**, the instruction trace that the DV flow compares
against the reference models. It is the quickest way to debug software bring-up.

## Synthesis

**syn/kudu_read_design.tcl** reads the design into Design Compiler or Fusion
Compiler. It shows the synthesis file list (the RTL without the tracer), the
defines (SYNTHESIS, plus CHERIoT when the Tcl variable CHERIoT exists) and the
DesignWare library setup.

!!! warning "Use your own elaboration parameters"
    The fallback value of **SUPER_PARAM** in kudu_read_design.tcl names
    parameters that kudu_top no longer has. Always set SUPER_PARAM before
    sourcing the script, or elaborate a wrapper module that instantiates
    kudu_top with the parameters as shown in
    [Customising a configuration](config.md#customising-a-configuration).

Timing constraints to keep:

- **boot_addr_i**, **cheri_pmode_i** and **hart_id_i** are static and can be
  false paths (**syn/kudu_false_path.sdc**), provided they change only in
  reset ([Static inputs](clock-reset.md#static-inputs)). If software
  switches cheri_pmode_i at run time, remove its false path
  ([Switching cheri_pmode_i at run time](clock-reset.md#pmode-switch)).
- **rst_ni** is an asynchronous reset with synchronous release
  ([Reset](clock-reset.md#reset)).
- Budget the bus inputs and outputs as described in
  [Timing paths at the boundary](interfaces/index.md#timing-paths-at-the-boundary).
  **syn/kudu_syn_topo.tcl** shows the I/O delays used in the synthesis
  experiments.

**syn/experiments.md** records area and timing results for KuduCfg1 and
KuduCfg2 on one technology. They are exploratory, not sign-off results.
