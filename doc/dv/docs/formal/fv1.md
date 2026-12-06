# fv1 property flows

Documented in
[fv1/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv1/README.md).
All runs are formal property verification (FPV) with JasperGold 2024.03.

| Flow | Script | Properties | File list |
|---|---|---|---|
| Design-assertion groups | fv_kudu.tcl | module_fv_ext.sv, one KUDU_FORMAL_G* group per run | kudu.jp.f |
| Coverage-model SVAs | fv_kudu_fcov.tcl | Every SVA of sim/fcov plus FV-only helper lemmas (KUDU_FV_HELPERS) | kudu_fcov.jp.f |
| Block level | fv_ir_dual_fifo.tcl and the other FIFO scripts | FORMAL-guarded properties inside dual_fifo, stage_fifo and wt_fifo | inline |

The fcov flow proves the assertions in an order given by fcov_order_p0.txt
and fcov_order_p1.txt, one clean session per pmode.

## Results

- The first run (2026-11-14) found RTL bugs KUDU-075 (odd mepc/dpc after an
  RA-predicted return) and KUDU-076 (stale bus error on a failing CSR
  access), plus three checker bugs in the coverage model.
- After the KUDU-075 fix the same assertion found KUDU-077 (odd DEPCC in
  debug mode).
- With those fixed, all 52 assertions of that time were proven. The SVA set
  has since grown to about 690 asserts per pmode, plus helper lemmas.
- The only expected CEX is AssertEarlyLoadSplitInRegion, waived as
  integration issue INT-3.

## Limits

- Only KuduCfg1 with CHERIoTEn = 1 (both pmodes for the fcov flow, pmode 1
  for fv_kudu.tcl). Cfg1x/2/3, the DesignWare multiplier and CHERIoTEn = 0
  hardware are not checked by fv1.
- Bus assumptions bound the grant latency and fix the response timing.
- Proven assertions are safety properties; fv1 has no liveness proof.
- An undetermined property is not a proof: check each run summary for
  FINAL_OPEN lines.
- These are assertion proofs, not trace equivalence; that is
  [fv2](fv2.md).
