# Multiplier lemma proofs

These are the block-level proofs behind Env_MulLemma (fv2/METHOD.md §3.2,
"Multiply lemma"). They compose (K), "the Kudu multiplier computes a*b",
and (S), "the spec's MUL product equals a 66-bit product".

| Job (`run_mult.sh <job>`) | Tool | What it proves | Expected result |
|---|---|---|---|
| `lec` | Conformal LEC (`lec -xl`) | K, combinational part: four variants, below | `Equivalent 66 66` in each of V1..V4 |
| `lecmut` | Conformal LEC | sanity check: V2 with a broken 3:2 compressor (the `x & y` majority term dropped) | `Equivalent 2`, `Non-equivalent 64` |
| `mulpipe` | JasperGold | K, pipeline part: with plStageNum=5, the product one cycle after an enable equals the plStageNum=0 product (P_Pipe), which is `$past(a*b)` (P_MulProd); the product holds while en_i is low (P_Hold) | res.txt: `proven P_Pipe`, `proven P_MulProd`, `proven P_Hold`, `DONE` (seconds, 0.4 GB) |
| `mulnarrow` | JasperGold | S: `{unsigned'(256'(signed'(x))) * unsigned'(256'(signed'(y)))}[127:0]` == `128'(66'(signed'(x[32:0])) * 66'(signed'(y[32:0])))` for x and y sign-extended from 33 bits (P_eq; P_eq64 is the low 64 bits) | `RES proven ~70 P_eq` (engine AM), `RES proven 0.0 P_eq64` |

The LEC variants (golden `-root mulwrap`, all `module mulwrap(a[32:0], b[32:0], product[65:0])`, signed):

| Variant | Golden | Revised | Pin constraint |
|---|---|---|---|
| V1 | gold.sv (`a*b`) | ppsum.sv (the RTL partial products, multdiv32.sv lines 64-90 verbatim, added up, including the b[32] sign row) | none |
| V2 | gold.sv | wallace.sv + rev.sv (`signed_mult_33x33_wallace #(.plStageNum(0))`) | b[32] = 0 |
| V3 | gold.sv | wallace.sv + rev.sv | b[32] = 1 |
| V4 | gold32.sv (`a * {0, b[31:0]}`) | ppsum32.sv (the 32 unsigned partial products only) | none |

V2 and V3 together cover all inputs. Every variant runs
`analyze datapath -merge -wordlevel -addertree -effort high`.

## Files

| File | Contents |
|---|---|
| run_mult.sh | Driver: `run_mult.sh <lec\|lecmut\|mulpipe\|mulnarrow> [rundir]` |
| gold.sv, gold32.sv, ppsum.sv, ppsum32.sv, rev.sv | LEC golden and revised wrappers |
| mulpipe.sv, mulpipe.tcl | pipeline proof: instances u5 (plStageNum=5) and u0 (plStageNum=0), A_Comb ties u0 to `a*b` |
| mulnarrow.sv, mulnarrow.tcl | spec narrowing proof (self-contained: it does not read the spec) |
| spec_mul_check.sh | ties mulnarrow to a spec build, see below |

wallace.sv is not stored here. run_mult.sh extracts it into the run
directory from rtl/multdiv32.sv: the module `signed_mult_33x33_wallace`,
from its `module` line to the first `endmodule` (lines 21-455 when this
directory was created). The file used in the original runs,
kudu_e2e/mullec2_20261124_164706 and mulpipe_20261124_164256, is
byte-identical to that extract. `lecmut` makes wallace_mut.sv from it with
a one-line sed (compress_3to2: `result.carry = ((x & z) | (y & z)) << 1`).

## Running

```
export E2E_TOOLS=<tools dir>          # default run dirs: $E2E_TOOLS/kudu_e2e/<job>_<timestamp>
fv2/mult/run_mult.sh lec              # or: run_mult.sh lec <rundir>
fv2/mult/run_mult.sh mulpipe
```

`lec` and `jg` come from PATH, or from `$LEC` and `$JG`. The jobs are
submitted with `${E2E_SUBMIT-"submit -i -q interactive -m 16 -t <min>"}`;
set `E2E_SUBMIT=""` to run locally. `E2E_NORUN=1` only writes the run
directory (the .do files, all.sh, go.sh) and prints the go.sh path. LEC
results are in `<rundir>/V*.log` and res.txt; Jasper results in
`<rundir>/res.txt` and jg.out.

## The spec side (spec_mul_check.sh)

mulnarrow.sv restates the generated spec's product expression. It does
not read the spec, so no special spec build is needed.
`spec_mul_check.sh <spec_out_dir>` checks that the generated
ibexspec.sv holds exactly one 256-bit product, and that it has the form
mulnarrow.sv proves, e.g.

```
OK line 94339: zz411397 = {unsigned'(256'(signed'({zz411391}))) * unsigned'(256'(signed'({zz411392})))}[127:0];
```

It passes for out, out_ierr and out_derr. That the operands are sign- or
zero-extended 33-bit values (assumptions A_x/A_y) is by inspection of
execute_MUL (fv2/METHOD.md §3.2).

`spec_mul_check.sh <spec_out_dir> <new_dir>` also writes a "narrowed"
spec. It copies ibexspec.sv with that one line replaced by the 66-bit
form and symlinks the other files. This is how
upstream_spec/out_mulnarrow was made, from the 2026-11-24 spec build
(byte-identical when rerun on upstream_spec/out_bak_preAB_20261126_111317).
Only the abandoned s2mulnar experiment used it (narrowed spec + Ext_K +
stopat, which timed out). The final proof uses Env_MulLemma with the
unmodified spec.
