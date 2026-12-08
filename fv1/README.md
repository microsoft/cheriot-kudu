# Formal verification of cheriot-kudu

All Kudu formal work is formal property verification (FPV) with Cadence
JasperGold 2024.03. The scripts, file lists and FV-only SystemVerilog are in
**fv1/**. This document describes the flows; the per-bug results are in
**sim/testplan/bug_logs_3.md** and **sim/testplan/fcov_bug_crosscheck.md**.

| Flow | Script | Properties | File list |
|---|---|---|---|
| Design-assertion groups | **fv1/fv_kudu.tcl** | **fv1/module_fv_ext.sv**, one **KUDU_FORMAL_G*** group per run | **fv1/kudu.jp.f** |
| Coverage-model SVAs | **fv1/fv_kudu_fcov.tcl** | every SVA of the functional coverage model (**sim/fcov**), plus its FV helper lemmas | **fv1/kudu_fcov.jp.f** |
| Coverage-hole reachability | **fv1/fv_hr_holes.tcl** | covers and asserts for code-coverage holes that simulation cannot hit, plus the G0_Long helper lemmas | **fv1/kudu.jp.f** |
| Block level | **fv1/fv_*_fifo.tcl** | the **FORMAL**-guarded properties inside single RTL modules | inline **analyze** |

The top-level flows here prove on **kudu_top** with **KuduCfg1** and
**CHERIoTEn = 1** only. None of them is an end-to-end Sail equivalence
proof. That proof is in **fv2/** (**fv2/README.md**). It checks Kudu
against the CHERIoT Sail model for KuduCfg1, KuduCfg2 and KuduCfg3
(KuduCfg3 still in progress), and checks the CHERIoTEn = 0 build against the
RV32 Sail model. See "End-to-end formal verification (fv2)" below. KuduCfg1x,
the dcache inside the core and the DesignWare multiplier are not checked by
either flow (fv2 has separate block-level dcache and multiplier proofs).

## Running JasperGold

JasperGold needs a licence, which is only reachable from the LSF farm, so
every run goes through **submit -i**. Interactive (GUI), from **fv1/**:

```
cd fv1
./run_jg                  # submit -ig jg -fpv -allow_unsupported_OS
source fv_kudu.tcl        # or fv_kudu_fcov.tcl
```

Batch, with the project directory on the scratch disk so that
**fv1/jgproject** is not touched:

```
cd fv1
submit -i -m 32 -t <minutes> /home/cad/tools/cadence/jasper/jasper_2024.03/bin/jg \
    -batch -fpv -allow_unsupported_OS -proj <scratch>/jgproj <scratch>/w.tcl > <scratch>/jg.out 2>&1
```

**w.tcl** sources one of the scripts, calls a run procedure and ends with
**exit**. The scripts use paths relative to **fv1/** (**../rtl**, **../sim**),
so always launch from there. The clean coverage-model run takes several hours
per pmode; run pmode 0 and 1 as two concurrent jobs.

## How the helper lemmas work

Many properties are true but not inductive: a k-induction or IC3 engine
finds unreachable start states that break them and never converges. A
**helper lemma** is an extra assert that states an invariant about such
internal state, for example that a counter equals the number of valid FIFO
entries. Each helper is small enough to prove on its own. Once proven it is
converted into an assumption (**assume -from_assert -remove_original**),
which removes those unreachable states for every later proof. Chains of
helpers let the hard targets close in seconds instead of staying
undetermined for hours.

The soundness rules both flows follow:

- A property is assumed only after it was proven **in the same session**.
  Nothing is assumed from an earlier run, so a stale or circular lemma cannot
  hide a bug.
- A CEX is never assumed.
- **prove -all** does not reliably reuse properties proven earlier in the same
  call, so the flows prove one property at a time, in dependency order.
- Assumptions are global: an **assume** in any bound module constrains every
  property of the design. Environment assumptions therefore live in their own
  files or ifdef groups, never next to coverage or design assertions.

## Flow 1: design-assertion groups (fv_kudu.tcl)

**fv1/module_fv_ext.sv** binds one **<module>_fv_ext** extension into each
major RTL module (issuer, committer, prefetch_buffer64, ls_pipeline,
mult_pipeline, alu_pipeline, dcache, kudu_top). Its asserts are split into
groups, each enabled by a define, so every group is a separate, small proof
session:

| Define | Module | Scope |
|---|---|---|
| **KUDU_FORMAL_G0_0** | kudu_top_fv_ext | register-file read data at the IR stage (AltEnable forced to 0) |
| **KUDU_FORMAL_G0_1** | kudu_top_fv_ext | top-level bus assumptions only (AltEnable forced to 0) |
| **KUDU_FORMAL_G0_Long** | kudu_top_fv_ext + fv_long_help_* | forwarding, PCC and complex-unit targets that need helper lemmas |
| **KUDU_FORMAL_G1_0** | issuer_fv_ext | issue validity and dequeue |
| **KUDU_FORMAL_G1_1** | issuer_fv_ext | interrupt issue |
| **KUDU_FORMAL_G2** | committer_fv_ext | commit cases and dequeue |
| **KUDU_FORMAL_G3** | prefetch_fv_ext | fetched instruction PCs and data |
| **KUDU_FORMAL_G4_0** | ls_pipeline_fv_ext | LSU request/response sequencing |
| **KUDU_FORMAL_G4_1** | ls_pipeline_fv_ext | trap-pending behaviour (AssertTrapPendingAll is split into provable parts) |
| **KUDU_FORMAL_G5** | mult_pipeline_fv_ext | progress, sequencing and forwarding |
| **KUDU_FORMAL_G6** | alu_pipeline_fv_ext | forwarding and capability tags |
| **KUDU_FORMAL_G7** | dcache_fv_ext | update legality |

Procedures:

- **run_fv <defines>** analyzes **kudu.jp.f** with the given defines and runs
  **prove -all**.
- **run_fv_long** runs G0_Long. It proves the helper lemmas of the
  **fv_long_help_cmplx**, **fv_long_help_fwdact** and **fv_long_help_pcc**
  modules (end of **module_fv_ext.sv**) one by one in the listed dependency
  order, assumes each proven one, then runs **prove -all** on the targets.
  All 68 helpers and the 5 targets prove in about 6 minutes.
- **run_all** runs G0_0, G1_0 to G7 and G0_Long in sequence into
  **jp_out.log**.

Environment: **kudu.jp.f** defines **CHERIoT**, **SYNTHESIS** and
**KUDU_FORMAL_RTL**. Each group adds its own assumptions. Some assumptions
are outside any group and therefore apply to every group:

- **ls_pipeline_fv_ext**: **AssumeDataGnt0/1** and **AssumeDataValid** (data
  grant in the request cycle or the next, response the cycle after the grant).
- **kudu_top_fv_ext**: **AssumeKTopCfgCheriMode** (**cheri_pmode_i = 1**) and
  **AssumeKTopCfgBootAddr** (0x8000_0000).

## Flow 2: coverage-model SVAs (fv_kudu_fcov.tcl)

JasperGold reads the fcov files unchanged and proves their SVAs (the
illegal-bin companions and the standalone invariants in the kudu_sva_*
modules) on **kudu_top**, KuduCfg1, CHERIoT enabled, with the configuration's
ALT fetch logic (no AltEnable override). Covergroups are skipped (VERI-9060).

| File | Purpose |
|---|---|
| **fv1/fv_kudu_fcov.tcl** | **fcov_setup**, **run_fcov_clean**, **run_fcov**, **run_fcov_all**, **fcov_cex_vcd**, and the expected-CEX list **fcov_expected_cex**, which maps open or waived bugs to their assertions |
| **fv1/kudu_fcov.jp.f** | RTL without **SYNTHESIS** (the binds use simulation-only RTL signals), tracer, **module_fv_ext_fcov.sv** (empty; used instead of **module_fv_ext.sv**), **fv_fcov_env.sv**, then the fcov files with **kudu_fcov_bind.sv** last. **kudu_fcov_isa.sv** is left out (no SVAs; it binds into the RVFI tracer) |
| **fv1/fv_fcov_env.sv** | the only environment assumptions (below) |
| **fv1/fcov_order_p0.txt**, **fv1/fcov_order_p1.txt** | proof order for **run_fcov_clean** |

### Environment (fv_fcov_env.sv)

- Boot address 0x8000_0000.
- Bus protocol: grant only with a request; instruction grant within 4 cycles
  and data grant within 2 cycles of the request (counting the request cycle);
  exactly one response, the cycle after the grant.
- Bus errors only with rvalid.
- Interrupt lines and debug_req held until taken (the KUDU-072/073 integration
  requirement), unless **FCOV_FV_FREE_REQ** is defined.
- **AssumeFcovPmode**, added by **fcov_setup**: **cheri_pmode_i** equals the
  pmode argument (1 CHERIoT, 0 RV32 compatibility). Run both pmodes.

**fcov_setup** elaborates with **-bbox_a 4096 -bbox_mul 256** by default, so
JasperGold does not black-box the multiplier partial-product array and the
SVA reference multiply operators; black-boxed, they give spurious CEXs on the
multiplier data checks. **run_fcov_clean** also passes **-bbox_div 64
-bbox_mod 64** for the divider checks.

### FV helper lemmas (KUDU_FV_HELPERS)

Most fcov asserts prove directly. The rest, mostly scoreboard, forwarding,
reservation, PC and CSR-capability invariants, only prove with helper
lemmas. The helpers are part of the coverage model, but are compiled only
with **+define+KUDU_FV_HELPERS**, which only **run_fcov_clean** sets:
simulation never sees them. Each fcov file ends with its helper module,
after the coverage and assertion modules; the binds are in a
**KUDU_FV_HELPERS** block at the end of **kudu_fcov_bind.sv**.

| Module (instance) | File | Supports |
|---|---|---|
| **kudu_fvh_csr** (u_fvh_csr) | kudu_fcov_csr.sv | MEPCC/DEPCC/PCC tag legality, special-case CSR state |
| **kudu_fvh_front_pc** (u_fvh_front_pc) | kudu_fcov_if.sv | IF/IR stage PC chain and the IR stage-0 FIFO contents |
| **kudu_fvh_issue_fwd** (u_fvh_issue_fwd) | kudu_fcov_issue.sv | operand forwarding, complex-unit and AMO sequencing |
| **kudu_fvh_wrsv** (u_fvh_wrsv) | kudu_fcov_issue.sv | register-write and load-filter reservations against in-flight writers |
| **kudu_fvh_issue_ctrl** (u_fvh_issue_ctrl, in issuer) | kudu_fcov_issue.sv | issuer FSM, special cases, trap/return targets, debug step, interrupts |
| **kudu_fvh_ex_lsu** (u_fvh_ex_lsu) | kudu_fcov_ex.sv | branch-prediction target, mult scoreboard, LSU fault/alignment/tag checks |
| **kudu_fvh_backend** (u_fvh_backend) | kudu_fcov_cmt.sv | program order between scoreboard entries and the EX pipelines |
| AssertHelpWt* (in kudu_sva_wt_fifo) | kudu_fcov_top.sv | wt_fifo against its reference model; inside kudu_sva_wt_fifo because they need its own **u_ref** |

Helpers bound in **kudu_top** reach the design and other fcov instances with
hierarchical references (for example
**kudu_top.mult_pipeline_i.u_fcov_sva_mult.sb_q**). A rename of a referenced
RTL signal or fcov instance breaks elaboration of the helper flow only, so
run **check_syntax.py --matrix --fv-helpers** (see **sim/fcov/README.md**)
after such changes. The helper modules and their binds are also guarded by
**CHERIoT** and **KUDU_FCOV_OFF**, like the binds they depend on; they were
only proven with CHERIoTEn = 1.

### Procedures

- **run_fcov_clean** {log pmode short long order maxpass}: the full clean run.
  All fcov asserts and all helpers are proved in one session, with nothing
  assumed except **fv_fcov_env.sv** and the pmode. Properties are proved one
  at a time in the order of **fcov_order_p<pmode>.txt** (names relative to
  kudu_top; properties missing from the file go last). Each proven property is
  assumed for the rest of the session. Passes over the undecided ones repeat
  with the **short** limit (2 m) while they make progress, then once with the
  **long** limit (15 m). The log (default **jp_fcov_clean_p<pmode>.log**) is
  written as the run progresses: one **RES** line per attempt (pass, status,
  trace length, seconds, name), then **FINAL_CEX**/**FINAL_OPEN** lines and a
  summary ending in **FCOV FV PASS** when every CEX is listed in
  **fcov_expected_cex**.
- **run_fcov** {Vdef limit pattern pmode}: proves the matching fcov asserts
  with **prove -property** and a per-property time limit, without helpers.
  Quick checks of one instance; hard asserts stay undetermined.
- **run_fcov_all** {log limit pmode}: **run_fcov** on every fcov assert.
- **fcov_cex_vcd** {property file}: saves a CEX trace as VCD.

Batch wrapper for one pmode:

```
source ./fv_kudu_fcov.tcl
run_fcov_clean <scratch>/fcov_clean_p1.log 1
exit
```

The order file is the order in which properties were proven by the last
complete clean run. Regenerate it from a new run log after adding asserts
or helpers (proven properties in **RES** order). A new property that needs
a helper has to come after it; an unordered property is still proved, only
later.

### Adding or changing a helper

1. Add the assert to the **kudu_fvh_*** module of the area, or a new
   **kudu_fvh_<area>** module at the end of the relevant fcov file, with its
   bind in the **KUDU_FV_HELPERS** block of **kudu_fcov_bind.sv**.
2. A helper must be an invariant of the design under **fv_fcov_env.sv** only.
   Never add an **assume** to a helper module.
3. Prove it with **run_fcov_clean**.
4. Update the order file.

### Results history

The first run (2026-11-14) found two RTL bugs, KUDU-075 (**AssertTrapPcEven**,
odd mepc/dpc after an RA-predicted return) and KUDU-076
(**AssertCsrNoAsrOutcome**, stale bus error on a failing CSR access), and
three checker bugs, fixed in the model:

- **AssertCjalrPredictOneHot** (**kudu_fcov_id.sv**) used **s0_rd_valid**; the
  RTL blocks slot 1 behind a slot-0 CJALR through **s1_wr_valid**, which the
  checker now uses.
- **AssertExCategory** for ALU pipelines 0/1 (**kudu_fcov_ex.sv**): in debug
  mode a trigger match leaves **is_brkpt** set but the instruction executes
  normally, so the category is computed with **is_brkpt** cleared.

With the fixed model all 52 assertions of that time were decided in about
10 minutes: 50 proven and 2 expected CEXs. After the KUDU-075 fix
(2026-11-15), **AssertTrapPcEven** still failed through a different path,
KUDU-077 (an odd DEPCC written in debug mode, not legalized in CHERIoT mode).
After the KUDU-077 and KUDU-076 fixes all 52 assertions were proven.

The SVA set has since grown to about 690 asserts per pmode, plus the helper
lemmas. The current expected CEX is **AssertEarlyLoadSplitInRegion**
(waived, INT-3, **sim/testplan/integration_issues.md**).

## Block-level flows

**fv1/fv_ir_dual_fifo.tcl**, **fv_sbd_dual_fifo.tcl**, **fv_stage_fifo.tcl** and
**fv_wt_fifo.tcl** prove the **FORMAL**-guarded properties inside
**dual_fifo.sv**, **stage_fifo.sv** and **wt_fifo.sv** in the configurations
used by the IR stage and the scoreboard, with an 8-bit data width to keep the
runs short. **lsu_if.sv** has no FORMAL properties, so there is no lsu_if
block-level flow. (The fv_lsu_if.tcl of the original fv/ tree elaborated
**-top lus_if** and never worked; it was not carried over.)

## Coverage-hole reachability (fv_hr_holes.tcl)

**run_hr_holes [<summary file>]** checks code-coverage holes that the
simulation campaign never hit. It uses the same setup as G0_Long: it
analyzes **kudu.jp.f** with **KUDU_FORMAL_G0_Long**, proves the 68 helper
lemmas one by one and assumes the proven ones. It then adds, for each hole:

- a cover, which must be unreachable;
- the same condition as an assert, which must be proven;
- sanity covers on the neighbouring states, which must be covered, so that a
  vacuous environment cannot pass.

Each property prints a **HRRES <property> <status> <trace length>** line.

| Hole | Cover / assert | Result (2026-11-28) |
|---|---|---|
| **issuer.sv** 596, CSM_WAIT_CMPLX and **cmt_err_i** | **hr_cmplx_cmt_err** / **hr_a_cmplx_cmt_err** | unreachable / proven |
| **lsu_if.sv** 112, DLY1 and **flush_i** | **hr_dly1_flush** / **hr_a_dly1_flush** | unreachable / proven |

The sanity covers (CSM_WAIT_CMPLX, DLY1, CSM_WAIT_FINAL with
**cmt_err_i**) are covered in 5-8 cycles. A batch run of this script on
2026-11-29 reproduced every result (all 68 helpers proven, about 10 minutes
of wall time once licences are available). The results hold only under the
global assumptions listed in Flow 1: PMODE = 1 and the 1-cycle data bus.
The holes are listed in **sim/testplan/README.md** (Unreachable coverage
holes).

## Limits of the current evidence

These limits apply to the fv1 flows. The end-to-end flow (fv2) has its own
list in **fv2/README.md** §6.1.

- Only KuduCfg1 with CHERIoTEn = 1 is proven here (both pmodes for the fcov
  flow, pmode 1 only for **fv_kudu.tcl**).
- The bus assumptions bound the grant latency and fix the response timing;
  longer stalls are covered only by simulation.
- An undetermined property is not a proof. Check each run summary for
  **FINAL_OPEN** lines.
- Proven asserts are safety properties; these flows have no liveness proof.
  fv2 stage 3 proves bounded-response liveness (**fv2/README.md** §5.3).

## End-to-end formal verification (fv2)

The end-to-end proof is in **fv2/**, described in **fv2/README.md**. It
checks architectural equivalence between Kudu and the CHERIoT Sail model,
compiled to SystemVerilog, with JasperGold. RTL cycles with no architectural
event are allowed. The method follows the CHERIoT-Ibex formal flow
([CHERIoT-Ibex formal documentation][ibex-formal]). Unlike that flow, the
Kudu harness and spec build are in this repository, and it has a liveness
stage. The proof has three stages:

1. bounded checking from reset;
2. step-ordered induction, which gives an unbounded safety proof;
3. bounded-response liveness.

Status is kept in **doc/dv/docs/formal/fv2.md**; assumptions and open limits
are in **fv2/README.md** (§4.4, §6.1). Counterexamples are tracked in **fv2/CEX_TRIAGE.md**.
External reviews and their action items are in **fv2/fv_review_*.md**.

When this plan was written, the end-to-end work was assigned to **SCI
Semiconductors** (project-provided status). The fv2 flow is the in-repository
implementation. The table maps the obligations of the original plan to where
fv2 addresses them:

| Obligation | Kudu-specific concern | fv2 |
|---|---|---|
| Initial-state correspondence | Reset, integer/capability registers, PCC, CSRs, memory and tags | PC_Boot only. The first pre-state is copied from Kudu, so reset values are not compared with Sail (§6.1 "Reset values") |
| Architectural step correspondence | Correctly order both issue/retirement slots and variable-latency results; distinguish stuttering from missing or duplicated events | follower and per-slot commit checks (§4.1-4.3) |
| Instruction semantics | Enabled RV32 and CHERIoT operations, compressed aliases, capability bounds, permissions and sealing | RV32IMC, A, B (Zba/Zbb/Zbc/Zbs), Zicsr and CHERIoT; the CSR scope is restricted (§6.1 "CSR scope") |
| Memory correspondence | Loads/stores, tags, LR/SC, AMO multi-step implementation, revocation and memory errors | load data is free and tied to the spec's read, with no memory model; LR/SC/AMO are in scope; data-bus errors and revocation get bounded checking only (E2E_DERR, E2E_REVOKE) |
| Control-flow correspondence | Branch/JAL/CJALR, prediction recovery, faults, traps, debug and interrupts within the supported model | in scope, except debug; instruction-bus errors under E2E_IERR |
| Precise side effects | Killed instructions must not update architectural state; exceptions must identify the correct instruction | memory directly; register/CSR writes from trap-shadow entries only indirectly (§6.1 "Shadow writes") |
| Progress | State environmental fairness assumptions and distinguish safety proofs from liveness/progress proofs | stage 3, bounded-response form under Env_IrqHeld and bounded bus delays (§5.3) |
| Configuration coverage | Record exactly which parameter sets, ISA features and modes each proof covers | KuduCfg1, KuduCfg2 and the CHERIoTEn = 0 build are closed; KuduCfg3 is in progress; KuduCfg1x, the in-core dcache, the DesignWare multiplier and pmode 0 on a CHERIoTEn = 1 core are not covered (§6.1) |

The audit rules of the original plan still apply. The harness must constrain
only legitimate environmental behaviour. Reset assumptions, memory
abstractions, black boxes, cut points and unreachable-state claims must be
audited. Covers must show that properties are not vacuous. A bounded result,
a timeout or an unproven partition is not an unbounded proof. The fv1 flows
above give complementary assertion evidence; they are not Sail-to-Kudu trace
equivalence.

[ibex-formal]: https://github.com/microsoft/cheriot-ibex/blob/main/dv/formal/README.md
