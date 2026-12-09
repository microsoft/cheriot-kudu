# Kudu fv2: running the flow

How to run the fv2 proof stages: run directories, templates, job sizes and
queueing. Building the tools and the spec is in [SPEC.md](SPEC.md) §7; the
method behind each stage is in [README.md](README.md) §5 and [METHOD.md](METHOD.md) §4-§6.

Contents:

- §1 Prerequisites
- §2 Run directories
- §3 Stage 1 (bounded, from reset)
- §4 Stage 2 (induction)
- §5 Stage 3 (liveness)
- §6 Keeping fv2/ in step

## 1. Prerequisites

- All commands run from a login shell on the LSF cluster.
- The tools directory and spec must exist ([SPEC.md](SPEC.md) §7).
- Jasper licences are scarce. Keep the number of live Jasper jobs (running,
  queued and suspended) within the site licence limit. queue8.sh and similar
  launchers take that limit as MAX.
- Memory: most stage-1 and stage-2 jobs need about 64-110 GB (r10 l0s0
  peaked at 107 GB). Stage 3 needs far more (§5).

## 2. Run directories

flow/mkrun.sh instantiates a template into a fresh run directory and writes
its go.sh.

- It needs E2E_TOOLS and jg on PATH (or JG=<path>).
- go.sh sources spec_build/env.sh and launches Jasper through E2E_SUBMIT.
- E2E_SUBMIT defaults to "submit -i -q interactive -m <mem> -t <timeout>
  --resource=CORES/6". Set E2E_SUBMIT="" to run Jasper directly or on
  another scheduler.

```
fv2/flow/mkrun.sh <template.tcl> <rundir> [mem_GB=80] [timeout_min=1200]
<rundir>/go.sh          # blocks until the job ends; run it in the background
```

Outputs of each run:

- <rundir>/jg.out.
- res.txt: one line per property (status, bound, name), written after the
  prove finishes.
- A VCD per cex or cover.
- While a job runs, the IPF055 lines of jg.out name each cex as it is found.
- flow/vcdq.py <vcd> '<regex>' prints the value changes of matching signals.

### 2.1 Selecting a build variant

Variants are selected by environment variables set when mkrun.sh runs; go.sh
exports them. Full description: [VARIANTS.md](VARIANTS.md).

| Variable | Effect on the templates | check_pyslang.py |
|---|---|---|
| E2E_IERR=1 | spec $E2E_TOOLS/upstream_spec/out_ierr (build_spec.sh ierr), +define+E2E_IERR; without it the default spec (out) and Env_NoInstrErr | -DE2E_IERR |
| E2E_DERR=1 | spec out_derr (build_spec.sh derr, a superset of out_ierr), +define+E2E_IERR and +define+E2E_DERR, replacing Env_NoDataErr | -DE2E_DERR |
| E2E_REVOKE=1 | +define+E2E_REVOKE (any spec build), replacing Env_NoRevoke; may be combined with E2E_DERR | -DE2E_REVOKE |
| E2E_RV32=1 | CHERIoTEn = 0 against the RV32 spec (out_rv32) | -DE2E_RV32 |
| E2E_PMODE0=1 | CHERIoTEn = 1 with cheri_pmode_i = 0 against the RV32 spec; implies the E2E_RV32 harness | -DE2E_PMODE0 |
| E2E_CFG2=1 / E2E_CFG3=1 | KuduCfg2 / KuduCfg3 | -DE2E_CFG2 / -DE2E_CFG3 |
| E2E_IGNT_MAX, E2E_DGNT_MAX, E2E_IRSP_MAX, E2E_DRSP_MAX | passed as +define+NAME=value by every flow template | -DE2E_IRSP_MAX=2 etc. (it checks the fv2 tree it lives in) |

Deep hunts (mutation batch 4, METHOD.md §5.1):

- fv2/mut/tcl/derr_from.tcl and rvk_from.tcl (baseline:
  E2E_MUT_ACT_FROM=<mutant> on batch4/orig).
- They cover the activation or hazard property, then run
  `prove -property <props> -from <cover>` on the mutant and on the
  unmutated RTL.

## 3. Stage 1 (bounded, from reset)

| Template | Content | Typical job |
|---|---|---|
| flow/stage1_bmc_cover.tcl | all Cov_* covers (non-vacuity, README §5 criterion a) | -m 80 -t 110 |
| flow/stage1_bmc_assert.tcl | every non-Inv assert, BMC to depth 16 under an 80 min limit (criterion b) | -m 80 -t 110 |

- For deeper runs, edit set_max_trace_length, set_prove_time_limit and the
  engine list in the generated run.tcl.
- In res.txt, "undetermined N" means no cex to depth N. Record the bounds in
  [RESULTS.md](RESULTS.md).
- Stage 1 is closed when every cover is covered and no assert has a cex.

Covers deeper than the template cap:

- The cover template stops at depth 16 (set_max_trace_length 16).
- On KuduCfg3, which has the extra IR stage, Cov_Irq needs 17, so it reports
  "undetermined 16" there. That is a depth limit, not a hole.
- Rerun the missing covers alone with a deeper cap. For example, select
  `regexp {\.Cov_Irq$}`, set set_max_trace_length 24 and give a 600 min
  limit (KuduCfg3 runs c3_s1irq2 and c3i_s1irq: covered at 17).

## 4. Stage 2 (induction)

Method: [METHOD.md](METHOD.md) §4. Templates:

- flow/stage2_step.tcl: the step-mode base (free initial state, rst_ni high,
  trace length 3).
- flow/mkfinal8.py rewrites it for one level of the step-ordered induction.
- flow/stage2_fetch_base.tcl: the from-reset base case of the fetch checks.

### 4.1 A full run (5 jobs)

```
R=$E2E_TOOLS/kudu_e2e/r9_$(date +%Y%m%d_%H%M%S); FL=fv2/flow
for j in l0s0 l0s1 l1 l2; do $FL/mkrun.sh $FL/stage2_step.tcl ${R}$j; done
python3 $FL/mkfinal8.py ${R}l0s0 ${R}l0s0 0 0 2
python3 $FL/mkfinal8.py ${R}l0s1 ${R}l0s1 0 1 2
python3 $FL/mkfinal8.py ${R}l1 ${R}l1 1
python3 $FL/mkfinal8.py ${R}l2 ${R}l2 2
$FL/mkrun.sh $FL/stage2_fetch_base.tcl ${R}base 80 240
nohup bash $FL/queue8.sh ${R}{l0s0,l0s1,l1,l2,base}/go.sh > ${R}_queue.log 2>&1 &
```

queue8.sh:

- Runs the jobs in order, at most MAX at a time (default 4; set MAX=<n> to
  the licences you may use; about 12-16 h in total with 2).
- If other Jasper jobs are already running, list their PIDs in EXT_PIDS
  (for example EXT_PIDS="1234 5678" nohup bash ...) so they count toward the
  limit.

### 4.2 Reading res.txt (trace length 3)

| Status | Meaning |
|---|---|
| undetermined 4 | a passing step |
| cex 3 | a step failure (a VCD is saved) |
| undetermined 3 | a time-out |
| proven | an unbounded proof |

- Stage 2 is closed when every L0/L1/L2 property passes its step and the
  base job (and the stage-1 assert BMC as the base case of the other
  properties) shows no cex.
- Record each failure and its fix in CEX_TRIAGE.md.

### 4.3 Time-outs and known-slow entries

- Rerun each time-out at 120 min (round ck tx*, KuduCfg2 c2_tx_*):
  instantiate stage2_step.tcl again, set `set mine {}` and
  `set myslow [lsearch -all -inline -regexp $all {<names>}]` after the shard
  selection, and raise every set_prove_time_limit to 120m.
- The known-slow entries (Inv_F_LsqTrap/LsqCause, Mem_GoReq/GoTrap,
  Inv_H_AluIss_X[11]) pass in 2500-4200 s at about 100 GB.
- Better: run them at 120 min from the start. In each generated run.tcl,
  split `foreach p [concat $retry $myslow]` so that $myslow runs after a
  `set_prove_time_limit 120m`. At the 45 min retry limit they time out on
  every configuration so far.

### 4.4 Larger configurations: 8 L0 shards

- KuduCfg2, KuduCfg3, or more properties are too slow with 2 L0 shards:
  c2_s2 reached 86 of 815 in 90 min.
- Split L0 into 8 shards. Each shard needs about 100 GB; run it with
  -m 100 -t 600. L1 and L2 need about 70 GB.
- The RV32-spec builds (E2E_RV32, E2E_PMODE0) are much lighter: about 30 GB
  per L0 shard and 12 GB for L1/L2, and each shard takes about 0.5 h instead
  of 4-9 h.

```
for k in 0 1 2 3 4 5 6 7; do $FL/mkrun.sh $FL/stage2_step.tcl ${R}l0s$k 100 600
  python3 $FL/mkfinal8.py ${R}l0s$k ${R}l0s$k 0 $k 8; done
```

### 4.5 Fetch base depth

- stage2_fetch_base.tcl caps the from-reset BMC at depth 5, which covers the
  asserts (the induction needs only depth 3).
- Its C_Fetch* covers need depth 6-7 on KuduCfg3, and 8-9 for C_FetchErr*
  with E2E_IERR. At the cap they report "undetermined 5".
- Confirm them with a covers-only copy at cap 12 (KuduCfg3 runs c3_fcov,
  c3i_fcov).

## 5. Stage 3 (liveness)

Method: [METHOD.md](METHOD.md) §6. All four templates source flow/stage3_setup.tcl, which
builds the harness with +define+E2E_LIVE (check/live.sv); stages 1 and 2
are unaffected.

| Template | Content | Typical job |
|---|---|---|
| flow/stage3_live_bmc.tcl | 3a: from-reset BMC of Live_* and Cov_Live_*, depth 24 | -m 80 -t 180 |
| flow/stage3_live_prove.tcl | 3b: unbounded proof from reset, lemma by lemma (proven lemmas assumed for the next); helperRe selects the assumed invariants (default all Inv_/Mem_) | -m 110 -t 1200 (KuduCfg1); see §5.1 |
| flow/stage3_live_step.tcl | 3b: 2-induction step (free state, all asserts assumed for 2 cycles) of Live_R_TrsvTs, R_TrsvSp and R_IssTr; run once per build next to stage3_live_prove.tcl, which assumes the stepLemmas on their base case | -m 110 -t 600 |
| flow/stage3_live_mut.tcl | 3c: deadlock mutants, re-elaborated per mutant, with E2E_LIVE_NATIVE; res.txt says KILLED or SURVIVED per mutant (BMC to depth 80, 240 min each), VCDs in mut_<name>/ | -m 250 -t 1440; see §5.1 |

```
R=$E2E_TOOLS/kudu_e2e/s3bmc_$(date +%Y%m%d_%H%M%S)
fv2/flow/mkrun.sh fv2/flow/stage3_live_bmc.tcl $R 80 180
nohup $R/go.sh > $R/go.log 2>&1 &
```

- Override the bounds with +define+LV_B_PROG=<n> / LV_B_IRQ=<n> /
  LV_B_STEP=<n> on the harness analyze line of stage3_setup.tcl.
- The licence-free check of the stage-3 build is
  flow/check_pyslang.py -DE2E_LIVE -DE2E_LIVE_NATIVE (extra -D arguments are
  passed to slang).
- Stage 3 is closed when the README §5 criteria (a)-(c) hold.

### 5.1 Stage-3 job sizes

- 3b: the RV32-spec builds peaked at about 190-200 GB.
- 3b, Live_D_HdMul: needed 324 GB on KuduCfg2 and 414 GB on KuduCfg3
  (c3_s3b). Run it alone in a resume run (proven lemmas assumed) with
  -m 330 -t 1440.
- 3c before the stop-on-cex change (2026-12-08): runs peaked at 264 GB
  (KuduCfg1) to 398 GB (KuduCfg2/3) and took about 13 h for the 4 mutants.
- 3c with it: p0_s3c2 (KuduCfg1, E2E_PMODE0) took about 1.5 h at 137 GB, and
  the KuduCfg3 TrvkStuck mutant used 201 GB.

## 6. Keeping fv2/ in step

- The run templates in flow/ are copies of the run.tcl of the latest
  stage-1/stage-2 runs, with the run directory and fv2 path replaced by
  @RUNDIR@ and @FV2@. Update them whenever a run script changes.
- When the spec changes:
  - push the new fork commits to the kunyanliu kudu-fv branches;
  - bump versions.sh;
  - regenerate patches/*.diff and BASE.txt (git diff commands are recorded
    in BASE.txt);
  - rebuild with E2E_SPEC_UPDATE=1 so spec_sha256.txt is committed with the
    change ([SPEC.md](SPEC.md) §7.3).
