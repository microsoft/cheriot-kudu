# CHERIoT-Kudu TestRIG random tests

[TestRIG][testrig] generates random instruction sequences with the
QuickCheck VEngine (QCVEngine), executes them on the Sail reference model and
replays the resulting ELFs on Kudu in DII mode. The Kudu and Sail RVFI streams
are then compared packet by packet. This file lists the QCVEngine templates
used for Kudu, how to run them with coverage and, mostly, what each template
cannot reach. Flow internals (phase 1/phase 2, ELF construction, conflict-free
ELF selection, RVFI comparison) are described in **SIMULATION_FLOW.md** in the
TestRIG root and are not repeated here.

## 1. Running the tests

All commands run from the TestRIG root. Tools (QCVEngine generator, Sail
models, compilers) come from **$CHERIOT_TOOLS** (default
**~/riscdev/cheriot_tools**); **--docker** uses the TestRIG containers instead.
VCS runs need a licence, so prefix them with **submit -i** (see the top-level
[README](README.md#23-comparison-reproducibility-and-data-protection)).

```
./run_sim.sh 100 --test ctxmix --case_cnt 30 --phase1_instr_count 10000
./run_sim.sh 100 -rv32 --test rv32ctxmix --case_cnt 20 --phase1_instr_count 10000
./run_sim.sh 1 --vcs --cov --cov-dir <fresh>.vdb --test capjump --case_cnt 30 --phase1_instr_count 10000
utils/scripts/run_cheriot_kudu_rvfi.py --vcs --cov --cov-dir <fresh>.vdb \
    --sail-mode rv32 --test rv32ctxmix --case_cnt 20 --phase1_instr_count 10000
```

**run_sim.sh N** repeats the harness N times (outer runs); each run
generates **--case_cnt** cases of **--phase1_instr_count** instructions.
**-rv32** (run_sim.sh) or **--sail-mode rv32** (harness) selects the standard
RV32 sail-riscv model and adds **+PMODE=0**; the default is the CHERIoT Sail
model with **+PMODE=1**. Both modes replay on the same CHERIoT-capable DII
**simv**, so their coverage databases merge. **TestRIG/test_list.txt** holds
the reference invocations of the campaign templates.

**Generator version.** The local flow runs the **qcvengine-gen** installed in
**$CHERIOT_TOOLS/haskell/bin**, not the QCVEngine source tree, and **--docker**
runs the copy built into the image. After adding or changing a template,
rebuild and reinstall the local binary, or rebuild the image (TestRIG README,
"What's in the generated streams"); an outdated binary stops with
**Unknown template label**. The binary installed on 2026-11-25 in
**~/riscdev/cheriot_tools** predates rv32ctxmix; the 2026-11-27 runs and the
2026-12 campaigns used a newer build placed ahead of it on **PATH**.

| Option | Meaning |
|---|---|
| **--test NAME** | QCVEngine template (section 2). Default caprandom. |
| **--case_cnt N** | Cases per harness run. |
| **--phase1_instr_count N** | Generated instructions per case. |
| **--phase2_instr_count N** | Sail instruction limit and Kudu **+RVFI_MAX**; default phase-1 count. |
| **--phase1_no_sail** | Build the ELFs directly from the strrandom trace (strrandom only). |
| **--vcs** / **--remote_vcs HOST** | VCS in **sim/run_dii** instead of Verilator. |
| **--cov**, **--cov-dir DIR** | Accumulate VCS coverage into DIR (default **run_dii/cov_testrig.vdb**). Use a fresh DIR per campaign and merge with urg afterwards. |
| **--no-relaxed_compare** | Disable the relaxed-compare rules (section 3.2). |

A case passes when the Kudu RVFI stream matches Sail; the harness prints
**PASS: N test case(s) fully matched**. Bus-delay plusargs are randomised
per invocation. Interrupt, debug and bus-error plusargs are never set
(section 3.1).

## 2. Templates

Counts are those of the 2026-11-26 coverage campaign (each run ×100 outer
runs), which produced the merged database the coverage figures in section 5
start from.

| Template | Sail | Content | Campaign cases × instructions |
|---|---|---|---|
| **caprandom** | CHERIoT | Random CHERIoT ALU, capability, load/store and jump instructions on randomised capability registers; the first 150 instructions have no jumps. | 100 × 1000 |
| **caparith** | CHERIoT | Capability arithmetic (bounds, exponents, permissions, otypes) on operands seeded from the additional-data region. | 10 × 20000 |
| **caprevoke** | CHERIoT | Capability loads with a randomised revocation-bitmap neighbourhood. | 10 × 10000 |
| **rv32mem** | RV32 | RV32IM/A arithmetic and memory with a test-wide base address. | 10 × 10000 |
| **strrandom** | CHERIoT, no phase-1 Sail | Structured program: 3–10 subroutines with stack frames, calls and returns. | 10 × 3000 (10000 RVFI) |
| **capauth** | CHERIoT | Loads/stores through capabilities with random tag, bounds, permissions, otype and address. | 10 × 10000 |
| **capjump** | CHERIoT | Capability jumps through auipcc-derived targets with varied permissions, bounds and sentry types. | 30 × 10000 |
| **ctxmix** | CHERIoT | Dense windows of 0–3 operations, a jump, then 1–3 operations, mixing CSR/SCR, load/store, mul/div, faulting, SYS and illegal instructions, for the pipeline-context crosses. | 30 × 10000 |
| **rv32ctxmix** | RV32 | RV32IMAC counterpart of ctxmix that adds AMOs and jump pairs (section 4). | 20 × 10000 |

**random** and **compressed** (generic RV32 templates) were not used in the
2026-11-26 campaign: their addresses are unconstrained, so stores wrap around
into the program and the reserved areas or land near 0xffffffff, where the
RV32 Sail ELF dump fails. The per-mode campaigns (section 5.1) run them under
**PMODE=0** at 30 × 1000; Phase 1 drops the failing cases (about a quarter).

**Per-mode campaigns.** Since the 2026-12 per-mode coverage split
(**sim/fcov/README.md**), each template runs 25 invocations per mode, each mode
into its own database: CHERIoT-Sail templates at **PMODE=1**, RV32-Sail
templates (rv32mem, rv32ctxmix, random, compressed) at **PMODE=0**, and rv32mem
and rv32ctxmix again on **simv32**. Case counts are as in the table, except
rv32ctxmix at 10 cases.

Reserved addresses shared by every template: reset vector 0x8000_0080, trap
handler 0x807F_0000 (resumes at mepc + 4 and uses x15), shadow (revocation)
map 0x8300_0000, structured-test stack 0x808F_0000.

## 3. Limitations

### 3.1 Flow limitations (all templates)

- **No interrupts, debug requests or bus errors.** Sail has no model of the
  testbench interrupt lines, debug requests or bus-error injection, so the
  harness never sets **+INTR_RATE**, **+DBG_REQ_RATE**, **+INSTR_ERR_RATE** or
  **+DATA_ERR_RATE**. Every coverage bin that needs an asynchronous event, a
  debug-mode entry or a bus error (for example the irq/debug columns of
  **x_ir_special_ex**) is unreachable from TestRIG. Those come from the
  self-checking stress_rand programs (section 4.2) and the directed tests
  ([direct_tests.md](direct_tests.md)).
- **No A extension in CHERIoT Sail.** The CHERIoT Sail model has no AMO or
  LR/SC. CHERIoT templates therefore generate no AMOs, and an AMO that does
  appear ends the comparison (next item). AMO coverage under **PMODE=1**
  comes only from stress_rand and directed tests; rv32mem and rv32ctxmix
  cover AMOs under **PMODE=0**.
- **Single machine-mode trap handler.** Every trap resumes at mepc + 4, so a
  test cannot depend on the faulting result, and x15 is reserved.
- **Prefix comparison.** Phase 2 limits Sail and Kudu to the same packet count
  (**+RVFI_MAX**); a case proves only that this prefix matched.

### 3.2 Relaxed comparison

With the default **--relaxed_compare**, the comparator accepts a mismatch when
it matches one of these rules, then **stops comparing that case**: nothing
after the first ignored mismatch is checked.

| Mode | Rule |
|---|---|
| both | Same instruction, CSR address outside the supported CSR ranges. |
| CHERIoT | Same instruction is an AMO (opcode 0x2F). |
| RV32 | Instruction mismatch with both pc_rdata 0 (Sail and Kudu disagree on the fetch from address 0). |
| RV32 | Same untrapped load/store accessing address 0 with a nonzero mask. |

A template that hits a rule early loses checking for the rest of the case,
although the DUT still runs and coverage is still collected. Templates are
written to avoid these cases (CHERIoT templates emit no AMOs; rv32ctxmix keeps
every load/store off address 0).

### 3.3 Per-template limitations

| Template | Limitation |
|---|---|
| **caprandom** | Short cases (1000 instructions); data-dependent jumps often trap. |
| **caparith**, **caprevoke**, **capauth** | No jumps, so no jump crosses. |
| **rv32mem** | No jumps; every AMO directly follows the **addi** that forms its address, so AMOs never pair with jumps, SYS or other LSU operations in the s0/s1 issue slots. |
| **strrandom** | See below. |
| **capjump** | Jumps are surrounded by capability setup, not by LSU, mul/div or SYS operations. |
| **ctxmix** | No AMOs (CHERIoT Sail), so the AMO rows of the context crosses stay empty. |
| **rv32ctxmix** | PMODE 0 only; no LR/SC; AMOs are always naturally aligned (misaligned AMO faults come from directed tests). |

**strrandom cannot hit the x_s0_s1 holes.** The x_s0_s1 cross pairs the
instruction classes of the two issue slots. Its remaining holes are
AMO-in-s0 pairs (919), jump-in-s0 pairs (132) and jump-in-IR pairs (20).
strrandom cannot produce them, for four reasons:

1. It runs only on the CHERIoT Sail model, so it contains no AMOs at all.
2. Its control flow is structural. A subroutine ends in a JAL to the next
   subroutine or a JALR return, and the return always comes after the
   **cincoffset**/**clc** pair that restores the stack frame. A jump therefore
   always sits next to the same few instructions, never next to another jump,
   a SYS, an illegal instruction, mul/div or a CSR access. Pairs such as
   (JAL, X) or (JALR, JALR) never appear.
3. It generates no SYS (ecall, ebreak, mret) or illegal instructions, because
   a trap would break the structured stack discipline.
4. The campaign ran it only 10 × 10 cases, much less than the other templates.

Raising its weights or run count would not help, because the instruction
pairs that a jump can meet are fixed by the program structure. ctxmix,
rv32ctxmix and stress_rand ctxwin were written for these crosses instead.

## 4. Context-cross tests

The **x_s0_s1** and **x_ir_special_ex** crosses in **sim/fcov** record which
instruction classes share the two issue slots and the IR/EX stages. After the
2026-11-26 campaign their remaining holes were:

| Cross | Holes | Main causes |
|---|---|---|
| x_s0_s1 | 1071 | AMO in s0 (919), jump in s0 (132), jump in IR (20) |
| x_ir_special_ex | 1571 | irq/debug in EX (762), JALR in IR (335), AMO in LSU (181), JAL in IR (150), IR error (81), commit error (53), other (9) |

Two tests target them. Both use only the existing testbench and coverage
model, so their databases merge with the campaign database.

### 4.1 rv32ctxmix (QCVEngine, RV32 Sail)

Template **randomRv32CtxMixTest** in
**vengines/QuickCheckVEngine/src/QuickCheckVEngine/Templates/RandomTest.hs**,
registered as **rv32ctxmix** in **Main.hs**. It needs
xlen 32, M, A and C, and no CHERI.

- Register x31 holds a test-wide data base (0x0800_0100 + 4·rand). AMOs, loads
  and stores use it directly with in-range offsets, so an AMO needs no
  address-setup instruction and can sit right next to a jump, SYS or another
  LSU operation. No access goes to address 0.
- Windows of operations around a single jump (JAL, JALR, C.JR, C.JALR), or
  around two back-to-back jumps (JAL/JALR pairs). JALR targets are formed by
  **auipc**/**addi** ahead of the pre-jump operations, so the operation right
  before the jump is random. Every jump and branch lands on the next
  instruction, so control flow never depends on data. Results never target
  the jump-target registers, and x15 never holds a jump target.
- Mix: all nine AMO.W forms, loads/stores of every width, mul/div, CSR
  accesses to mstatus/mie/mscratch, ecall, ebreak, fence.i, an illegal custom-0
  instruction and ALU/auipc/branch fillers. The trap handler adds an mret
  after every trap.

```
./run_sim.sh 100 -rv32 --test rv32ctxmix --case_cnt 20 --phase1_instr_count 10000
```

### 4.2 stress_rand ctxwin (self-checking, irq/debug/bus errors)

**sim/tests/stress_rand/gen_stress.py** (CHERIoT) and **gen_stress_rv32.py**
(RV32) generate self-checking programs that print a checksum
(**STRESS_CHK**) which must not depend on interrupts, debug requests,
bus-delay or bus-error injection. The opt-in **ctxwin** category emits short
windows of 3–8 operations: AMOs, loads/stores, mul/div, CSR (and, in CHERIoT,
SCR and capability loads/stores), SYS, illegal and branch/jump operations, with
jumps and branches to labels 0–2 operations ahead. The AMO address register and
two jump targets are set up at the start of the window, not right before each
use. It has weight 0 unless enabled, so existing seeds regenerate byte-identical.

```
cd sim/tests/stress_rand
GEN_OPTS="--weight ctxwin=60" ./build_stress.sh <outdir> 9100 9101 ...
GEN=rv32 GEN_OPTS="--weight ctxwin=60" ./build_stress.sh <outdir> 9200 9201 ...
cd <run dir> && submit -i <simv> +TEST=stress_9100 +DBGROM=stress_dbgrom +PMODE=1 \
    +INTR_RATE=4 +DBG_REQ_RATE=3 +INSTR_ERR_RATE=4 +DATA_ERR_RATE=4
```

A run passes when it exits 0, does not time out, and prints the same
**STRESS_CHK** as a quiet run (no plusargs) of the same program. These
programs supply the irq/debug/bus-error rows that TestRIG cannot reach. They
check only the checksum, not every instruction against a reference model.

The trap handlers skip a faulting instruction by adding 4 to mepc(c), so any
instruction that can fault must be 4 bytes. In CHERIoT, **cjalr c0, cra** is
cret, which faults unless cra holds a return sentry. The ctxwin jump targets are
built by auipcc, so they are unsealed. The first ctxwin version could still emit
cjalr c0, c1, compressed to c.jr cra. The handler then resumed mid-instruction
and ran garbage, and with irq/debug injection most runs livelocked until
+TIMEOUT. A quiet run could survive by luck, so a matching checksum is not
enough to show a run executed correctly. The generator now links into cra
(cjalr cra, cra) when the target is c1. A run whose cycle count is far above
its quiet run's warrants a closer look.

## 5. Coverage results

Runs of 2026-11-27/28, KuduCfg1. Work area
**/home/scratch/fortress/kunyanliu/rv32ctx_20261127/**:

- **rv32ctxmix**: 20 invocations × 20 cases (400 cases) on the campaign DII
  build. All pass ("fully matched").
- **ctxwin stress**: 40 CHERIoT programs (seeds 9101–9140, +PMODE=1) and
  40 RV32 programs (seeds 9201–9240, +PMODE=0), built with
  GEN_OPTS="--weight ctxwin=60". Each program ran twice, with two different
  irq/debug/bus-delay/bus-error mixes (160 runs) on the stock build. All runs
  exit 0, none times out, and both runs of every program print the same
  STRESS_CHK.

Merged with the campaign and the misc directed tests:

| Database | Score | Line | Cond | Toggle | FSM | Branch | Assert | Group |
|---|---|---|---|---|---|---|---|---|
| Baseline (raw_v4_repro) | 92.10 | 97.00 | 90.46 | 79.92 | 84.62 | 93.86 | 99.78 | 99.03 |
| + rv32ctxmix + ctxwin (raw_plus_ctx) | 92.14 | 97.00 | 90.55 | 79.92 | 84.62 | 93.88 | 99.78 | 99.23 |

Context-cross holes:

| Cross | Before | After | Remaining |
|---|---|---|---|
| x_s0_s1 | 680 | 76 | jump in the s0 slot 69, AMO in the s0 slot 7 |
| x_ir_special_ex | 1499 | 987 | irq/debug 397, JALR in IR 189, AMO resident in LSU 181, JAL in IR 116, IR error 51, commit_error 50, other 3 |

No bin covered in the baseline is lost. rv32ctxmix closes most of the
x_s0_s1 AMO-in-s0 holes (554 → 7). The ctxwin stress runs close about half of
the x_ir_special_ex irq/debug holes.

**Merging.** Both databases are merged from the raw inputs: every design
**simv.vdb** first, then every per-batch simulation vdb (script
**merge_raw.sh**, input list **raw_inputs.txt**). Merging DII-build vdbs on top
of an already merged database appends a second copy of some module shapes,
which lowers line from 97.00 to 96.08. An intermediate raw merge (adding
rv32ctxmix only) dropped 57 covered x_ir_special_ex bins, although the final
raw merge dropped none. After any merge, compare the per-bin hole list with
the previous database before using the new numbers.

### 5.1 Per-mode campaigns (2026-12)

After the per-mode coverage split, the TestRIG templates run as part of
per-configuration campaigns that also include the stress and directed tests.
Each campaign keeps three databases (p1: CHERIoT **simv**, **PMODE=1**;
p0: **simv**, **PMODE=0**; rv32: **simv32**). Work areas (campaign scripts,
logs, merged databases and averaged urg reports under **final/**):

| Configuration | Work area under /home/scratch/fortress/kunyanliu/ |
|---|---|
| KuduCfg1 | **kudu_cov_cfg1_20261208** |
| KuduCfg2 | **kudu_cov_cfg2_20261209** |
| KuduCfg3 | **kudu_cov_cfg3_20261209** |

**The stock runner cannot produce the rv32 database.**
**run_cheriot_kudu_rvfi.py --vcs** always runs **build_<id>/simv** (adding
**+PMODE=0** for RV32 Sail) and seeds a new coverage database from
**simv.vdb**. The campaigns use a copy of the runner, in their **source/**
snapshot, in which the environment variable **KUDU_DII_SIMV=simv32** selects
**simv32** and its design database. Without that change, RV32-Sail templates
contribute only to the p0 database.

#### Results (2026-12-10)

All three campaigns are complete. Each ran the same program set: 552 runs in
p1, 396 in p0 and 347 in rv32. **Group** is the mean of the covergroup
scores (urg **-group** report under **final/*_avg_report**). The code metrics
are from the merged database (**final/*_report/dashboard.txt**).

| Config | Mode | Group | Line | Cond | Toggle | FSM | Branch | Assert |
|---|---|---|---|---|---|---|---|---|
| KuduCfg1 | p1 | 99.04 | 95.73 | 82.56 | 78.78 | 84.62 | 91.43 | 99.56 |
| KuduCfg1 | p0 | 98.54 | 91.63 | 82.73 | 60.09 | 84.62 | 87.91 | 88.67 |
| KuduCfg1 | rv32 | 98.46 | 92.90 | 85.77 | 69.82 | 84.62 | 89.41 | 95.18 |
| KuduCfg2 | p1 | 97.12 | 95.14 | 80.91 | 75.26 | 84.62 | 90.14 | 98.86 |
| KuduCfg2 | p0 | 96.50 | 91.05 | 80.52 | 59.27 | 84.62 | 86.53 | 87.70 |
| KuduCfg2 | rv32 | 96.44 | 92.29 | 83.65 | 66.82 | 84.62 | 88.04 | 94.44 |
| KuduCfg3 | p1 | 99.00 | 95.69 | 82.41 | 78.79 | 84.62 | 91.34 | 99.56 |
| KuduCfg3 | p0 | 98.57 | 91.48 | 81.54 | 59.89 | 84.62 | 87.58 | 88.67 |
| KuduCfg3 | rv32 | 98.49 | 92.05 | 84.17 | 69.65 | 84.62 | 88.46 | 95.18 |

Results files: **kudu_cov_cfg1_20261208/results_20261209_052429.json**,
**kudu_cov_cfg2_20261209/results_20261210_012313.json** and
**kudu_cov_cfg3_20261209/results_20261210_161745.json**.

**Verdicts** (identical across configurations unless noted):

* Directed and bug tests: all PASS, except the expected XFAIL (KUDU-019,
  KUDU-042) and DEFER (KUDU-043, KUDU-062, KUDU-063, SAIL-ZBKB,
  SAIL-TRIGGER) runs.
* TestRIG: every p1 and rv32 run PASS. p0 has 2 FAIL in each
  configuration. In cfg3 they are **testrig_10_random_012** and
  **testrig_11_compressed_017**; in every case the comparison ends on a
  load from address 0xffffffff after the generated address wraps (see the
  random/compressed note in §2). p0 also has 1 to 5 CONDITIONAL passes,
  which matched an RVFI ignore rule.
* Stress: the 602 stress checksums (STRESS_CHK) of cfg3 equal those of cfg1,
  except **s1301_d6i**, which timed out at 1.5M cycles on cfg3. A rerun with
  +TIMEOUT=3000000 passes with the cfg1 checksum (39bb950c) at 1,545,062
  cycles, so the program is just slower on cfg3 (cfg1 needs about 1.42M
  cycles).
  Of the 34 p1 stress FAILs in cfg3, 14 are the stale ctxwin programs
  **stress_stress_91xx_m*** (from **rv32ctx_20261127/stress/bin**, before the
  2026-11-28 generator fix). Their fixed versions, **stress_s2_stress_91xx_m***,
  pass. The other 20 FAILs (16 in p1, 2 in p0, 2 in rv32) are long runs that
  time out or never print STRESS_CHK, identically in every configuration.
  These runs contribute coverage but no verdict. The cfg1 summary reports
  286 p1 stress FAILs. This is a false positive: the summariser's
  **FCOV|illegal** pattern matched a VCS warning, and it was fixed before
  cfg2.
* **stress_stress_9109_m1** (a stale program) trips about 10^6 fcov SVA
  failures (AssertS0S1TransferCount, AssertFifoConsumesIrAccepted,
  AssertIr0PcTracksNxtPc and AssertTrapPcIsNxtPc) on cfg1 and cfg3. These
  are the only assertion failures in the merged p1 databases. The cause is
  the stale program: its trap handler returns (mret) into unloaded memory,
  the memory model returns X, and the X fetches trip the checkers. This is
  not an RTL bug.

**Remaining functional-coverage loss** (points of group score, from
**/home/scratch/fortress/kunyanliu/campaign_gap_1210**):

| Category | cfg3 p1 | cfg3 p0 | cfg3 rv32 | cfg2 p1 |
|---|---|---|---|---|
| x_ir_special_ex (6 stage instances) | 0.43 | 0.73 | 0.77 | 0.48 |
| cg_isa_operands crosses | 0.40 | 0.37 | 0.41 | 0.42 |
| Testbench knobs (boot address, bus delay, cpuctrl off) | – | 0.20 | 0.17 | 0.08 |
| Other single holes | 0.20 | 0.12 | 0.15 | 1.93 |
| x_s0_s1 | 0.01 | 0.01 | 0.01 | – |
| Total | 1.04 | 1.43 | 1.51 | 2.90 |

* **KuduCfg2** loses about 1.9 points on alternate-path (AltEnable=0) and
  RA-prediction (PredictRA=0) items: cg_ma_if, cg_ma_id, cg_ma_branch
  cp_jalr_prediction, cg_isa_csr cp_cpuctrl_alt_en/ra_pdt_en and
  cg_ma_issue cp_ra_update_jalr. These are unreachable in that configuration.
  The model weights them with **CFG.X ? 1 : 0**, but the urg type score
  still counts them. KuduCfg1 and KuduCfg3 enable both features and score
  alike.
* **x_ir_special_ex** has 1503 (p1), 1571 (p0) and 1663 (rv32) uncovered
  bins across the 6 stage instances. The missing combinations are:
  * p1: debug, irq and instruction-fetch errors against rare EX residents
    (CHERI_INSPECT, JALR, AUIPCC, SCR, CSR, AMO, CHERI_MODIFY, LOAD_CAP).
  * p0/rv32: commit_error and fetch errors against AUIPC, CSR, AMO, JALR,
    JAL, LOAD_INT, DIV and MUL.

  Some combinations may be structurally impossible (for example, irq while
  an AMO is resident, or commit_error with a non-faulting resident).
* **cg_isa_operands**: the largest are x_control_rs1/rs2_immediate
  (35–40%), x_bitmanip_rs1/rs2/source_data, the x_memory_cs1_* cexp/size
  crosses (p1), and x_atomic_rs1 and x_system_rs1 (p0/rv32).
* **Single holes** (cfg3):
  * cg_ma_dcache cp_unaligned_two_matches (load_half_off3, store_word_off3);
  * cg_ma_if cp_bht_slot1_dropped same_entry;
  * cg_ma_mult x_mulh_operands (int_min × minus_one) and
    x_ex2_busy_us_op;
  * cg_ma_issue cp_dbg_req_hold three and
    x_prediction_resolution_recovery corners;
  * cg_isa_csr cp_dbg_cause;
  * cg_ma_id cp_b_near_miss0 orcb_imm;
  * rv32 only: cp_cause/cp_mcause irq_timer;
  * p0/rv32 only: cg_ma_top cp_boot_addr other and cp_dbus_gnt_delay d8up,
    and cg_ma_if cp_alt_en/cp_ra_pdt_en off (the knob test
    **rtl_cov_knobs_p1** runs only in p1).

**Code coverage:**

* **FSM**: 33 of 39 everywhere. The 6 missing arcs are the same in every
  database:
  * multdiv32 MD_ABS_A, MD_CHANGE_SIGN and MD_LAST to MD_IDLE (a flush in
    a one-cycle divide state);
  * cmplx_unit AMO_WRITE to IDLE (a flush during the AMO write);
  * load_store_unit WAIT_GNT_MIS to IDLE;
  * tracer AMO_T_WAIT1 to AMO_T_WAIT0 (verification code).
* **Assertions**:
  * **AssertSvaCmplxWrHold** is uncovered in every mode. Its antecedent, an
    AMO write held by lspl_rdy_i low, never occurs; that is the same
    condition the missing AMO_WRITE arc needs.
  * p1 also misses **AssertRfNoTagPmode0**, a PMODE=0 check.
  * The 52 (p0) and 20 (rv32) other uncovered assertions are CHERI-only
    checks, vacuous in RV32 operation.
* **Toggle and condition**: low in p0 (60%) because the CHERIoT datapath is
  idle in that mode. Per-mode toggle is not a meaningful sign-off measure for
  hardware that is exercised in both modes.

Prioritised next steps are in the DV documentation, "Known gaps and next
steps" (**doc/dv/docs/status/next-steps.md**).

## 6. Changelog

| Date | Change |
|---|---|
| 2026-11-27 | Created. Added the rv32ctxmix template and the stress_rand ctxwin category for the x_s0_s1 / x_ir_special_ex holes. |
| 2026-11-28 | ctxwin: never emit cjalr c0, c1 (cret on an unsealed cra); reran the stress programs. |
| 2026-12-10 | Documented the generator-version requirement, random/compressed in PMODE=0 campaigns, per-mode campaign counts and the simv32 runner limitation; rv32ctxmix added to test_list.txt. |
| 2026-12-10 | Added the KuduCfg1/2/3 per-mode campaign results, verdict analysis and remaining-gap breakdown (§5.1). |

[testrig]: https://github.com/CHERIoT-Platform/TestRIG/tree/dii-read-from-file
