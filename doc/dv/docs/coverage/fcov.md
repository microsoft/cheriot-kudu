# Functional coverage model

The model is documented in
[sim/fcov/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/fcov/README.md);
the history of its corrections is in
[COVERAGE_CHANGES.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/fcov/COVERAGE_CHANGES.md).

## Covergroups

| Group | Layer | Covergroup(s) | Bind target(s) |
|---|---|---|---|
| FC_ISA_INSTR | 1 | cg_isa_instr | tracer (retire trace) |
| FC_ISA_OPERANDS | 1 | cg_isa_operands | tracer |
| FC_ISA_CSR | 1 | cg_isa_csr | cs_registers |
| FC_MA_IF | 2 | cg_ma_if | if_stage |
| FC_MA_ID | 2 | cg_ma_id, cg_ir_decoder × 2 | ir_stage, ir_decoder |
| FC_MA_ISSUE | 2 | cg_ma_issue | issuer |
| FC_MA_EX | 2 | cg_ma_alu × 2, cg_ma_mult, cg_ma_cmplx, cg_ma_branch × 2 | ALU pipelines, branch unit, mult pipeline, complex unit |
| FC_MA_LSU | 2 | cg_ma_lsu, cg_ma_dcache, cg_ma_trvk | ls_pipeline, dcache, cheri_trvk_stage |
| FC_MA_CMT | 2 | cg_ma_cmt | committer |
| FC_MA_TOP | 2 | cg_ma_top | kudu_top |
| FC_MA_CONTEXT | 2 | cg_frontend, cg_execution × 6 | kudu_top (instruction-context crosses) |

Layer 1 is architectural (instructions, operands, CSRs); layer 2 is
micro-architectural.

## Design rules

- All binds are in kudu_fcov_bind.sv, which is compiled last. Binds use .*
  so that a misspelt signal is an elaboration error instead of a silent
  1-bit implicit net.
- Every illegal_bins has an equivalent SVA in the same file.
- The FC_ISA_INSTR tap mirrors the tracer's retire loop; changing either
  without the other silently desynchronises the coverage.
- KUDU_FCOV_OFF disables both the covergroups and the assertions.

## Checking the model

| Check | Tool | Needs a simulator |
|---|---|---|
| check_syntax.py (--matrix for all build variants), check_binds.py, count_cov.py, check_isa_encoding_sets.py | pyslang | No |
| run_fcov_accuracy.py and the semantic/temporal regressions (run_ex_semantics.py, run_lsu_semantics.py, run_frontend_temporal.py, run_issue_sampling.py, …) | VCS, standalone fixtures | Yes |
| fv_kudu_fcov.tcl | JasperGold: proves every SVA of the model | Formal |

## Bug-driven coverage

Every RTL bug in the bug logs was cross-checked against the model in
[fcov_bug_crosscheck.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/fcov_bug_crosscheck.md),
which lists, per bug, whether the model would have shown the bug's scenario
and which coverage points were added. The additions are listed in the
"Bug-driven coverage" section of the fcov README.
