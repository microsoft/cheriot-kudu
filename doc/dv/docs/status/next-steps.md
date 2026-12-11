# Known gaps and next steps

Open work as of **2026-12-10** (simulation and coverage; formal as of 2026-12-04). See [Current status](index.md) for the
results these items build on.

## Simulation and coverage

The per-mode campaigns on KuduCfg1/2/3 (see
[TestRIG.md §5.1](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/TestRIG.md))
leave about 1.0 (p1) to 1.5 (rv32) points of group score on KuduCfg1/3. The
points quoted below are the approximate gain in the mode's group score.
Items are listed in priority order. Priority 1 fixes the quality of the
evidence and is cheap. Priority 2 closes most of the remaining functional
coverage. Priority 3 is code coverage. Priority 4 is sign-off reporting.

### Priority 1: evidence hygiene

1. **Make configuration-dependent items drop out of the score.** Items
   weighted with **CFG.X ? 1 : 0** still count in the urg type score. On
   KuduCfg2 that costs about 1.9 points on alternate-path (AltEnable=0) and
   RA-prediction (PredictRA=0) items. Replace the conditional weight with
   type_option.weight 0 plus an ignore when the feature is disabled, as was
   done for the cheri_only/rv32_only tags. Then record these items as
   configuration exclusions, not holes. Expected result: KuduCfg2 close to
   KuduCfg1/3.
2. **Remove the 20 stale ctxwin stress runs** (**stress_stress_91xx_m***,
   built before the 2026-11-28 generator fix) from the campaign program
   list. Their fixed versions (**stress_s2_***) already run. This removes 14
   false FAILs and the stress_9109_m1 SVA storm, and saves about 26
   farm-hours per p1 campaign.
3. **Make every stress run produce a verdict.** 20 runs (16 p1, 2 p0, 2
   rv32) time out or never print STRESS_CHK in every configuration. Raise
   their +TIMEOUT, or shorten the programs, so that they end with a checksum.
   Raise s1301_d6i's limit as well: on KuduCfg3 it needs 1.545M cycles, more
   than its 1.5M limit, and passes with the cfg1 checksum when given 3M.
4. **Clear the p0 TestRIG failures.** The 2 FAILs per configuration
   (random/compressed templates, loads at 0xffffffff after address
   wrap-around) are a generator artefact. Either constrain the RV32
   random/compressed address range, or add a reviewed RVFI masking rule, so
   that the p0 suite is clean.
5. **Make the rv32 database reproducible from the repository.** Upstream
   the KUDU_DII_SIMV=simv32 selection (now only in the campaign source
   snapshot) to TestRIG's **run_cheriot_kudu_rvfi.py**, and keep the
   campaign script under version control.

### Priority 2: functional coverage

6. **x_ir_special_ex** (0.43 p1, 0.73 p0, 0.77 rv32 points; about 1500 to
   1660 bins). First separate unreachable bins from unstimulated ones:
   write JasperGold cover properties for one representative bin per
   (event, resident) class, and add reviewed ignore bins for the classes
   that prove unreachable (for example, irq while an AMO is resident, or
   commit_error with a non-faulting resident). Then target the rest:
   * p1: a directed or stress_rand recipe that places irq, debug and fetch
     errors (+INSTR_ERR_ADDR) on CHERI_INSPECT, JALR, AUIPCC, SCR, CSR,
     AMO and LOAD_CAP;
   * p0/rv32: extend the ctxwin stress category to PMODE=0/simv32, with
     +DATA_ERR_RATE (commit_error) and +INSTR_ERR_RATE against AUIPC, CSR,
     AMO, JAL/JALR, LOAD, DIV and MUL.
7. **cg_isa_operands crosses** (about 0.4 points in every mode). First
   review the plan: decide whether full register × immediate-class crosses
   (x_control_rs1/rs2_immediate at 35–40%, x_bitmanip_*, the x_memory_cs1_*
   cexp/size crosses) are required goals, or whether operand-class goals
   suffice. Then either reduce the crosses or add a TestRIG/stress recipe
   that rotates destination and source registers through each instruction
   class.
8. **Testbench knobs in p0/rv32** (about 0.2 points). Port
   **rtl_cov_knobs_p1** to PMODE=0 and simv32, covering +BOOT_ADDR (other),
   cpuctrl alt_en/ra_pdt_en off and a JAL with pdt off. Add
   +DATA_GNT_WMAX of 8 or more to one campaign mix (cp_dbus_gnt_delay d8up).
9. **Single holes** (0.1 to 0.2 points). Extend **rtl_cov_misc_holes**:
   * dcache cp_unaligned_two_matches (load_half_off3, store_word_off3);
   * BHT slot-1 drop on the same entry;
   * MULH/MULHSU/MULHU with int_min × minus_one and int_min × one;
   * cp_dbg_req_hold three and x_dbg_src_cause combinations;
   * x_prediction_resolution_recovery JAL/JALR corners;
   * cp_b_near_miss0 orcb_imm;
   * a timer interrupt in rv32 (cp_cause irq_timer).

### Priority 3: code coverage

10. **FSM (33/39 in every database).** Use JasperGold covers to decide the
    reachability of the 6 missing arcs:
    * multdiv32 MD_ABS_A, MD_CHANGE_SIGN and MD_LAST to MD_IDLE on a flush;
    * cmplx_unit AMO_WRITE to IDLE;
    * load_store_unit WAIT_GNT_MIS to IDLE.

    Exclude the arcs proven unreachable, with a review record. The tracer
    arc is verification code: exclude it from code coverage.
    **AssertSvaCmplxWrHold** is uncovered for the same reason as the
    AMO_WRITE arc: its antecedent, an AMO write with lspl_rdy_i low, never
    occurs. If formal
    shows that condition is unreachable, record both together.
11. **Toggle and condition.** Per-mode toggle (p1 79%, p0 60%, rv32 70%)
    understates coverage of the CHERIoT build, which is exercised in both
    modes. Report code coverage for that build from a code-only merge of p0
    and p1 (functional coverage stays per mode). Then review the
    remaining toggle holes for tied-off configuration bits, unused bus bits
    and the RV32E registers x16 to x31, which are unused in p1, and exclude
    them with a rationale.
12. **Assertion activity.** Tag the CHERI-only SVAs (52 uncovered in p0, 20
    in rv32) and the PMODE=0-only AssertRfNoTagPmode0 (uncovered in p1) as
    not applicable in those modes, so that "uncovered" lists only real
    activation gaps.

### Priority 4: scope and reporting

13. **Campaigns not yet run:** the DesignWare multiplier build, the p2
    (+PMODE=2 mode-switch) database, and regression tests for +PMODE=2
    and +BOOT_ADDR.
14. **Sign-off reporting.** For each configuration and mode, report raw
    and adjusted scores together, with an exclusions file giving the
    rationale, evidence and reviewer for each exclusion (test plan §3.3).
    After the model changes in items 1 and 12, start fresh databases rather
    than merging into the current ones.

## Formal

- Finish round c3 (stage 3 with E2E_IERR; rerun of stages 2 and 3).
- Extend the invariants to the data-bus-error and revocation models, so
  they are proven by induction rather than bounded checking.
- Open harness gaps from the two reviews: an end-to-end memory model,
  longer bus delays, reset-value comparison, out-of-scope CSRs and debug
  mode.
- CSR permission checks: the end-to-end proof, like the cheriot-ibex formal
  flow, excludes the counter CSRs (and other CSRs outside a whitelist)
  entirely, so not even their trap outcome is compared with Sail.
  [cheriot-ibex #109](https://github.com/microsoft/cheriot-ibex/issues/109),
  an ASR bypass on counter CSRs, went undetected for this reason; Kudu is
  not affected (KUDU-078). To improve: bring every Zicsr encoding into scope
  and compare the trap outcome and mcause with Sail ext_check_CSR, with the
  counter read data either taken from Kudu or left unchecked; replace
  Inv_F_CsrErr's copy of Kudu's allow-list with Sail's. See fv2 README §6.1.
- Other configurations, the dcache in the end-to-end harness, and
  CHERIoT-capable hardware run in RV32 mode.

## System

- FPGA/emulation campaigns on CHERIoT-SAFE (planned, test plan §1.3).

## Scope

- PMP is not implemented, and the load/store pipeline does not apply
  privilege (MPRV) to data accesses; see the design document's
  [Unsupported features](https://microsoft.github.io/cheriot-kudu/design/architecture/unsupported/).
