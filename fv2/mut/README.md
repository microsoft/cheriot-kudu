# fv2/mut: RTL mutation batches

These are the inputs of the mutation experiments in fv2/METHOD.md §5 (results: fv2/RESULTS.md §15)
(batches 1 and 2, the fetch mutant) and in the reversed-bug batches (3 and 4).
Each mutant injects one bug into a copy of `rtl/`. The experiment then checks
that the harness catches the bug, or explains why it does not.
The original runs were made in scratch directories under
`$E2E_TOOLS/kudu_e2e/`. Their names appear in the "provenance" lines below.

## Layout

| Path | Contents |
|---|---|
| `run_mutant.sh` | Driver: `run_mutant.sh <mutdir> [rundir\|-] [template]` |
| `common.tcl` | Shared set-up that every template sources. It provides spec/RTL file lists, `load`, `rec`, `step_setup` and `mutsrc`. |
| `tcl/<template>.tcl` | One Jasper recipe per kind of run (table below). |
| `<batch>/<mutant>/mut.diff` | The mutation as a unified diff against `rtl/`, with paths `a/rtl/<f>` and `b/rtl/<f>`. |
| `<batch>/<mutant>/mut.tcl` | Per-mutant settings: `act` (activation condition), `pre` (the asserts to step), and `cfg(<tag>,...)`. |
| `batch4/orig/` | Baseline: no `mut.diff` (unmutated RTL). Its `act` depends on the template's mode. |

Every `mut.diff` applies to the current `rtl/` without fuzz, as `run_mutant.sh`
requires (`--fuzz=0`). As of 2026-12-08, batch1/m6_mret and
batch3/k001_mtvecrmw apply with an offset of 5 lines, because
rtl/cs_registers.sv has changed since. The other diffs apply exactly.
Recheck with:

    patch --dry-run -p1 < fv2/mut/<batch>/<mutant>/mut.diff     # from the repo root

## Running

    export E2E_TOOLS=...                 # SPEC.md §7 (spec builds, sail lib)
    fv2/mut/run_mutant.sh fv2/mut/batch1/m1_blt -           # default template
    fv2/mut/run_mutant.sh fv2/mut/batch1/m3_mulhsu - step12
    E2E_MUT_TAG=step3 fv2/mut/run_mutant.sh fv2/mut/batch1/m3_mulhsu - step12

`run_mutant.sh` runs the following steps:

1. Copies `rtl/` to `<rundir>/rtl` and applies `mut.diff` there with `patch -p1 --fuzz=0`.
2. Writes `common.tcl` and `run.tcl` into the run directory, with `@FV2@`, `@RUNDIR@` and `@MUT@` substituted. It also writes `empty.init` and `go.sh`.
3. Runs `go.sh`.

The `rundir` must be new or empty, and must lie outside the repository. If you give `-`, the run directory is
`$E2E_TOOLS/kudu_e2e/mut_<mutant>_<template>_<timestamp>`. Use one run directory per template run.

Results go to `<rundir>/<template-specific>.txt`, with the Jasper log in `jg.out` and one `.vcd` per cex or covered property.

The script reads these environment variables:

| Variable | Use |
|---|---|
| `JG` | `jg` binary (default: `jg` from `PATH`). |
| `E2E_SUBMIT` | Launcher prefix. The default is `submit -i -q interactive -m ${E2E_MUT_MEM:-80} -t <LSF-MINUTES of the template, or $E2E_MUT_TMO> --resource=CORES/6`. Set `E2E_SUBMIT=""` to run locally. |
| `E2E_NORUN=1` | Prepare the run directory only. |
| `E2E_IERR=1` | Use spec `out_ierr` and `+define+E2E_IERR` (instruction-bus errors). |
| `E2E_SPEC_BLD` | Override the spec build directory. |
| `E2E_MUT_TAG` | Selects `cfg(<tag>,...)` in `step12` (default `step`) and in `deep` (default `deep`). |
| `E2E_MUT_PROPS` | Ad-hoc override of the property regex for `step12`. |
| `E2E_MUT_STOPAT` | Ad-hoc override of the stopat signal for `step12`. |
| `E2E_MUT_DORM_FIRST=1` | `actdorm`: stop pass 2 as soon as `Dorm_<m>` is step-proven. |
| `E2E_MUT_ACT_FROM=<mutant>` | `derr_from`: use another mutant's `act`/`pre`. This is how the baseline is run on `orig`. |

The default template is `bmc12` for batch1 and batch2, `fetch_bmc` for fetch, and `actdorm` for batch3 and batch4.
`orig` has no default template.

## Templates (`tcl/`)

| Template | Was | What it does | Output |
|---|---|---|---|
| `bmc12` | `mut_*/mutrun.tcl` | From-reset BMC of every non-Inv assert. Length 12, 20 min. | `res.txt` |
| `step12` | `mut_*/steprun{,3,4}.tcl` | Stage-2 induction step (fv2/METHOD.md §4.7, L0 form) on `cfg(<tag>,re)`. Optional `cfg(<tag>,stopat)`. | `<tag>.txt` |
| `fetch_bmc` | `fchmut1_*/run.tcl` | BMC of `check/fetch.sv` plus the `C_Fetch*` covers. Length 20. | `res.txt` |
| `actdorm` | `mut3_*/tmpl_mut3.tcl`, `mut4_*/tmpl_mut4.tcl` | Pass 1: BMC with cover `Act_<m>`, length 20. Pass 2: step on `Dorm_<m>` = `!act` and on `pre`. | `bmc.txt`, `step.txt` |
| `bmc2` | `tmpl_k015b.tcl`, `tmpl_k034c.tcl` | Focused BMC of `Act` plus `cfg(bmc2,re)` asserts. | `bmc2.txt` |
| `deep` | `tmpl_k034b.tcl` (a), `tmpl_k034deep.tcl` | k = 8 induction on `cfg(<tag>,re)`. | `<tag>.txt` |
| `derr_bmc` | `mut4_*/tmpl_derr.tcl` | Same as pass 1 of `actdorm`, under `E2E_DERR`, plus the `Cov_Derr*` covers. Length 20. | `derr_bmc.txt` |
| `derr_focus` | `mut4_*/runD2` | `E2E_DERR` BMC of `Act` plus the `pre` and `Special_State_Mcause` asserts. Length 24. | `derr_focus.txt` |
| `derr_from` | `mut4_*/runD3`, `runD4` | `E2E_DERR` BMC "`-from Act_<a>`", length 30. | `derr_from[_<a>].txt` |
| `rvk_bmc` | `mut4_*/tmpl_rvk.tcl` | Same as pass 1 of `actdorm`, under `E2E_REVOKE`, plus `Cov_Rvk*`. | `rvk_bmc.txt` |
| `rvk_from` | `mut4_*/runR2` | `E2E_REVOKE` BMC "`-from Hz_k051`", length 30. | `rvk_from.txt` |

The templates keep the original recipes. This includes `+define+E2E_NO_MULPROD` on the
`bmc12`, `step12` and BMC passes, which the current `check/` no longer uses. The
original runs used the harness of their date: NPROPS was 95 for batch 1 and 108 for
batches 3 and 4. The current harness gives larger counts, and run times will differ.
Which properties fail, and why, should not change.

## Expected results

The cex lengths below are the Jasper `min_length` values from the original runs.

### batch1: plain-RV32 and CHERIoT bugs (fv2/METHOD.md §5)

Provenance: `mut_20261124_221849`. BMC is `bmc12`. Step runs are
`step12` with `E2E_MUT_TAG` = step, step3 or step4.

| Mutant | Mutation (rtl file) | bmc12 | Step |
|---|---|---|---|
| m1_blt | BLT compares unsigned (branch_unit) | PC_Cont0 cex 7, PC_Cont1 cex 6 | – |
| m2_sra | SRA made logical (rv32_alu) | Reg_Cont0/1_Rs1/Rs2, Cmt_Wr[0/1] cex 7 | – |
| m3_mulhsu | MULHSU computed signed×signed (mult_pipeline) | NCEX 0 (escapes) | step: g_inv_miss[3].Inv_H_MulIss_C (230 s), Inv_H_MulEx2Data (633 s). step3 (product stopat, Env_MulLemma): MulIss_C[3] (249 s). |
| m4_lbext | LB zero-extends (load_store_unit) | Cmt_Wr[0] cex 7 | – |
| m5_ldperm | load-permission fault removed (cheri_pkg) | NCEX 0 (escapes) | step: 10 cex at length 3. These are Cmt_Trap[0/1], Mem_GoTrap, Inv_F_LsqTrap[0/1], Inv_F_CurTrap, Inv_F_RespTrap, Inv_F_LsqCause[0/1] and Inv_F_CurCause. |
| m6_mret | MRET sets mie = 1 instead of mpie (cs_registers) | NCEX 0 (escapes) | step and step3: 0 cex, because CSR_Post_* only check CSR instructions. step4: Special_Post_Mstatus (234 s). |
| m7_fwd | forwarding match of read port 1 forced off (issuer) | Reg_Cont* cex 6 | – |
| m8_candperm | CAndPerm keeps cs1 perms (cheri_alu) | Reg_Cont*, Cmt_Wr cex 7 | – |

### batch2: CHERIoT and interrupt bugs

Provenance: `mut2_20261125_090631`. The step runs (`step12`, tag step) were run only for the BMC escapees.

| Mutant | Mutation | bmc12 | step |
|---|---|---|---|
| n1_basebound | base check `<=` instead of `<` (cheri_pkg) | escapes | Cmt_Trap[0/1], Inv_F_LsqTrap[0], Inv_F_CurTrap, Inv_F_RespTrap |
| n2_csealse | CSeal ignores SE permission (cheri_alu) | escapes | g_inv_aisx0/1[4].Inv_H_AluIss_X |
| n3_cunsealgl | CUnseal GL from cs1 only (cheri_alu) | Reg_Cont*, Cmt_Wr cex 7 | – |
| n4_jalsentry | JAL sentry IE/ID swapped (cheri_alu) | Reg_Cont cex 7, Cmt_Wr cex 6 | – |
| n5_csrai | C.SRAI expands as SRLI (compressed_decoder) | Reg_Cont*, Cmt_Wr cex 7 | – |
| n6_shbe | SH at offset 2 uses byte-enable 0011 (load_store_unit) | escapes | Mem_StoreBe, Mem_StoreData |
| n7_irqmie | IRQ ignores mstatus.MIE (issuer) | escapes | Special_TrapIrq, Exc_HandlerPC |
| n8_irqprio | external IRQ loses priority to software (issuer) | escapes | Special_Post_Mcause |

### fetch: fetch_fifo64 lane bug

Provenance: `fchmut1_20261125_190513`.
Mutation: `fetch_fifo64.sv:295`, slot 1, `instr_addr16 == 1`. A 32-bit instruction takes
`rdata128[95:64]` instead of `[79:48]`.
Result of `fetch_bmc`: NPROPS 8, NCOV 5. The covers are hit at depth 5–6. The cex are Fetch_Iss0 at 8, Fetch_Iss1 at 7 and
Inv_G_FS0D[*] at 7.

### batch3: reversed KUDU fixes

Provenance: `mut3_20261129_153555`, plus `ierr_20261129_180457/k013` for the `E2E_IERR` rerun.

| Mutant | Reverses | Templates | Expected |
|---|---|---|---|
| k001_mtvecrmw | KUDU-001 (mtvec/mepc set/clear uses raw operand; cs_registers) | actdorm | **Dormant**: BMC NCEX 0, Act_ not covered. Step: Dorm_ proven, 0 cex. mtvec CSR accesses are outside the CSR whitelist (fv2/METHOD.md §1.3, fv2/SPEC.md §4), so this is a scope limit. |
| k013_fetcherr | KUDU-013 (fetch error flags lost; fetch_fifo64 and issuer) | actdorm; `E2E_IERR=1` actdorm | Default: **dormant** under Env_NoInstrErr: Act_ is uncovered to depth 21 and Dorm_ step-passes. With E2E_IERR=1: Act covered at 2, BMC Fetch_Iss1 cex 6, step Dorm_ cex and Special_Post_Mtval cex. |
| k015_capmtval | KUDU-015 (cap/AMO fault mtval = addr_last_q; load_store_unit) | actdorm, bmc2 | actdorm: BMC Act covered at 7, NCEX 0. Step: Dorm_ cex and Inv_F_LsuCause cex (mcause 4, mtval 0x52). bmc2: Act 7, while Mtval/Mcause/Cmt_Trap are undetermined at depth 10–12 (120 min). Caught by the step only. |
| k034_umodepriv | KUDU-034 (MRET/WFI outside M-mode do not trap; issuer) | actdorm, deep, bmc2 (`E2E_MUT_TAG=deep1` deep: inconclusive) | actdorm: BMC 0, step only Dorm_ cex. deep: Special_Post_Mcause cex at k=8 (950 s; mcause 0x1c vs 0x2). bmc2: Act 10, Special_TrapSysctl 12, Special_Post_Mcause 13. deep1: undetermined, killed. |
| k039_jalrodd | KUDU-039 (JALR target bit 0 kept; branch_unit) | actdorm | Act 7. Step: Dorm_ cex, plus Inv_G_NxtPc, Inv_G_PcNoneFt and Inv_G_EvenNxt cex. |

### batch4: reversed KUDU fixes needing bus-error or revocation models

Provenance: `mut4_20261130_093636`. The runs map to templates as follows:

- runA: actdorm
- runA2: actdorm with `E2E_MUT_DORM_FIRST=1`
- runD0/D1: derr_bmc
- runD2: derr_focus
- runD3: derr_from
- runD4: derr_from on orig with `E2E_MUT_ACT_FROM`
- runR: rvk_bmc
- runR2: rvk_from

| Mutant | Reverses | Expected |
|---|---|---|
| k002_storecause | KUDU-002: store bus error reported as load fault (load_store_unit) | actdorm: Act unreachable (no bus errors), step 0 cex. derr_bmc: Act 9, Cov_Derr* covered, NCEX 0. derr_focus: NCEX 0. **derr_from: Special_Post_Mcause cex (12 cycles from reset), Special_State_Mcause (16).** |
| k008_amocause | KUDU-008: AMO read bus error gets the load cause | Same pattern as k002. **derr_from: Special_Post_Mcause (13), Special_State_Mcause (17).** |
| k051_lrschz | KUDU-051: AMO dropped from rs_cheri (ir_decoder) | actdorm: BMC Act 5, NCEX 0. Step with E2E_MUT_DORM_FIRST=1: Dorm_ cex plus 15 cex (Cmt_Wr[0/1], Mem_*). rvk_bmc: Act 5, Cov_RvkClr 10, NCEX 0. **rvk_from: Hz_k051 covered at 9, then Reg_Cont0/1_Rs1/Rs2 cex (17 cycles).** |
| k052_mismtval | KUDU-052 analogue: misaligned second half latches the first word's address (load_store_unit) | actdorm: BMC Act 7, NCEX 0. Step: Dorm_ cex, other properties undetermined (timeout). **derr_from: Special_Post_Mtval and Special_State_Mtval cex (11 cycles).** |
| orig | none (baseline) | derr_bmc: Act_orig 7, NCEX 0. rvk_bmc: NCEX 0. derr_from with `E2E_MUT_ACT_FROM` = k002_storecause, k008_amocause or k052_mismtval: NCEX 0. rvk_from: NCEX 0. |

Commands for batch 4 (rundir `-`):

    R=fv2/mut/run_mutant.sh; B=fv2/mut/batch4
    $R $B/k002_storecause - ; $R $B/k002_storecause - derr_bmc
    $R $B/k002_storecause - derr_focus ; $R $B/k002_storecause - derr_from
    E2E_MUT_ACT_FROM=k002_storecause $R $B/orig - derr_from
    E2E_MUT_DORM_FIRST=1 $R $B/k051_lrschz -
    $R $B/k051_lrschz - rvk_bmc ; $R $B/k051_lrschz - rvk_from ; $R $B/orig - rvk_from
    $R $B/orig - derr_bmc ; $R $B/orig - rvk_bmc

Commands for batch 3:

    E2E_IERR=1 fv2/mut/run_mutant.sh fv2/mut/batch3/k013_fetcherr -
    fv2/mut/run_mutant.sh fv2/mut/batch3/k034_umodepriv - deep
    fv2/mut/run_mutant.sh fv2/mut/batch3/k034_umodepriv - bmc2
    fv2/mut/run_mutant.sh fv2/mut/batch3/k015_capmtval - bmc2
