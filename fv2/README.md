# Kudu end-to-end formal verification (fv2)

Goal: prove that kudu_top (KuduCfg1, CHERIoTEn=1, cheri_pmode_i=1; KuduCfg2, KuduCfg3 and RV32 variants in §4.4) is
observationally (trace) equivalent to the serial machine defined by
cheriot-sail. The method follows CHERIoT-Ibex (Ploix, Armstrong, Melham et al.,
arXiv 2502.04738; flow in cheriot-ibex/dv/formal), adapted to Kudu's dual-issue,
scoreboarded pipeline.

Status: the current status of every stage, configuration and build is kept in one place, doc/dv/docs/formal/fv2.md (DV docs site, Formal > fv2 end-to-end proof). This README records the results behind it (§4.4, §5, §6.1) and the scope limits (§6.1). Every result holds only under the assumptions and limitations listed in §4.4 and §6.1. Nothing here is part of the regression
or of fv1/ (the per-module and fcov FV flows, see fv1/README.md).

## 1. Toolchain

Built outside the repo in a tools directory $E2E_TOOLS (also exported as
$T) by spec_build/setup_tools.sh, at the versions pinned in spec_build/
(§8.1). Run export E2E_TOOLS=<dir>; source fv2/spec_build/env.sh first.

| Tool | Version | Use |
|---|---|---|
| Sail: rems-project/sail 59304f91 + patches/sail/sail-upstream.diff (identical to lowRISC's lowrisc branch 3f317060 plus a -sv_unroll_loops option) | 0.17.1, OCaml 4.14.2, $E2E_TOOLS/opam | Sail -> combinational SV (-sv-fun2wires etc.) |
| cheriot-sail (kudu-fv branch, see below) | ab61987, $E2E_TOOLS/upstream_spec/cheriot-sail | the spec |
| z3 (z3-solver wheel) | 4.13.0, $E2E_TOOLS/pyenv | Sail constant folding |
| pyslang | 11.0.0, $E2E_TOOLS/pyenv | licence-free elaboration check (flow/check_pyslang.py) |
| JasperGold | jasper_2024.03, via submit -i -q interactive (§8) | proofs |
| Conformal LEC | 21.20-a104 | multiplier equivalence (multiply lemma, §4.4) |

Loop unrolling (found 2026-11-26, when B came into scope): the SV backend
unrolls every Sail loop a fixed number of times (sail_plugin_sv.ml,
unroll_loops = Some 4, i.e. 5 iterations) and ends the unrolled copy in a
match failure, so a loop that runs longer sets sail_reached_unreachable.
Spec_NoIntErr catches this (it failed on CLMUL and CLZ, whose loops run 32
times), so no earlier result is affected: every earlier in-scope loop ran
at most 5 times. Fix: a -sv_unroll_loops <n> option added to Sail
(default 4; part of patches/sail/sail-upstream.diff), and the spec build
passes -sv-unroll-loops 32 (spec_build/Makefile);
the longest in-scope loop runs 32 times. Spec_NoIntErr stays the guard.

Rotates (found 2026-11-26, Cmt_Wr / Reg_Cont cex on ROR x5, x15, x13 with
x13 = 16): prelude.sail rotate_bits_right/left compute the complementary
amount as to_bits(length(n), length(v)) - n, which the SV backend emits as an
unmasked 128-bit subtraction on the dynamic sail_bits struct (0 - 16 wraps
to 2^128 - 16). The native stubs sail_shift_bits_left/right (spec/stub.sv,
copied from cheriot-ibex) shifted by the raw 128-bit y.bits, so the second
half of the rotate was 0 and ROR/RORI/ROL returned v >> n (v << n). Fix in
stub.sv: mask the shift amount to y.size and the result to x.size, matching
Sail's shift by uint(y) on size(x) bits. This is a translation fix, not a
deviation. The rotates are the only unmasked sail_bits arithmetic in
ibexspec.sv and both feed these stubs; the earlier callers (SLL/SRL/SRA,
Zba, Zbs) pass canonical operands, so no earlier result is affected.

The golden model is CHERIoT-Platform cheriot-sail (dii-read-from-file branch)
with lowRISC's FV-enabling changes ported onto it: branch kudu-fv of
https://github.com/kunyanliu/cheriot-sail (cloned into
$E2E_TOOLS/upstream_spec/cheriot-sail), sail-riscv submodule branch kudu-fv of
https://github.com/kunyanliu/sail-riscv. Rebuild with
spec_build/build_spec.sh (§8.1); the outputs go to $E2E_TOOLS/upstream_spec/out
(ibexspec.sv, module sail_ibexspec, about 3.8 MB), and verify.tcl reads them
from there unless $E2E_SPEC_BLD is set. spec_build/PORT_REPORT.md
documents the port in full. The model has RV32 + C + M + A (LR.W/SC.W/AMO*.W,
added 2026-11-26) + B (Zba/Zbb/Zbc/Zbs) + Zicsr + CHERIoT.

### 1.1 Deliberate deviations from upstream cheriot-sail

Changes where the spec is made to follow Kudu rather than upstream. Each
one is a decision about the reference behaviour, not a harness workaround.

| Item | Upstream | Spec used here | Reason | Where |
|---|---|---|---|---|
| sfence.vma (0x12000073 with any rs1/rs2) | retires as a NOP in M-mode, illegal in U-mode | not decoded, so it is an illegal-instruction trap in every mode | Kudu's ir_decoder.sv traps it (only ecall/ebreak/mret/dret/wfi are legal SYSTEM funct3=0 encodings); CHERIoT has no S-mode or address translation. lowRISC 2e3ab10 removed it for Ibex too. Found as the Special_TrapExec CEX. | sail-riscv 4520628, cheriot-sail 84ab893 |
| mcause CSR write (0x342) | stores all 32 bits | keeps the Interrupt bit (31) and Cause[4:0]; bits 30:5 read as 0 | mcause is WLRL in the privileged spec. Kudu (cs_registers.sv mcause_q[5:0]) and cheriot-ibex legalize writes this way, so this is spec-compliant, not a Kudu bug. Found as the CSR_Post_Mcause and Special_State_Mcause CEXs. | sail-riscv 740ba28, cheriot-sail d7f76c4 |
| mie CSR write (0x304) | writes MEIE/MTIE/MSIE and SEIE/STIE/SSIE; bits 30:16 read as 0 | writes MEIE/MTIE/MSIE and the fast-interrupt enables 30:16; SEIE/STIE/SSIE read as 0 | CHERIoT has no S-mode, so the privileged spec makes the S bits read-only zero (an upstream Sail bug). Kudu (irqs_t mie_q) and cheriot-ibex implement the fast-interrupt enables at 30:16. Sail stored them but did not dispatch fast interrupts (now dispatched: see the fast-interrupt row). Found as the CSR_Post_Mie CEX. | sail-riscv 9d7bd77, cheriot-sail e6554e3 |
| mstatus.MPP write with an unsupported value (0b01, 0b10) | lowest supported privilege, U | Machine (0b11) | MPP is WARL, so both are legal. Kudu (cs_registers.sv) and cheriot-ibex map it to M. Found as the CSR_Post_Mstatus CEX. | sail-riscv 9d7bd77, cheriot-sail e6554e3 |
| Store MSHWM update | ext_check_phys_mem_write lowers MSHWM on stores to [MSHWMB, MSHWM) | same (restored) | Not a deviation: the FV port b0589c3 rewrote checked_mem_write and dropped the hook call, so the spec lost the store update. Kudu was correct. Found as the CSR_Post_Mshwm CEX. | sail-riscv 9d7bd77, cheriot-sail e6554e3 |
| RV32E register check (x16-x31) | Error_not_rv32e_register when rX/wX/rC/wC touch the register, at execute, after earlier side effects or faults | checked at decode: an instruction with a register field (as used by Kudu's ir_decoder.sv rf_ren_a/rf_ren_b/rf_we) naming x16-x31 decodes as ILLEGAL (C_ILLEGAL for RVC) | A Sail bug fix: the RV32E check must take priority (Kudu, cheriot-ibex and lowRISC's encdec_r all trap at decode). CSR immediates, the CSpecialRW SCR field and the reserved FENCE fields are not register uses. Compressed hints are not register uses either: Kudu zeroes their register fields (c.mv/c.add with rd=x0, c.addi/c.slli with immediate 0). Found as cause A (Special_Post_Mcause and 13 other CEXs). | cheriot-sail dd34eaa, 3e3a02c (src/cheri_decode_ext.sail rv32e_illegal) |
| M-level interrupt in U-mode with mstatus.MIE=0 | dispatchInterrupt uses its M-only path for any system without S and N: assert(priv == Machine), then no interrupt unless mstatus.MIE=1 | taken whenever it is enabled in mie and pending in mip, if priv != Machine or mstatus.MIE=1 | A Sail bug fix: the privileged spec (§3.1.6.1) always enables interrupts for a higher privilege level; Kudu and cheriot-ibex take them. Upstream would fail the assert in any U-mode step (it is a no-op in the SV build). Found as cause H (Special_TrapIrq, Spec_NoIntErr0, Exc_HandlerPC). | sail-riscv 67633f5, cheriot-sail 1663dfc (model/riscv_sys_control.sail dispatchInterrupt) |
| wfi in U-mode | illegal-instruction trap unconditionally (execute WFI, riscv_insts_base.sail:570) | illegal only when mstatus.TW=1; otherwise executes (waits) | A Sail bug fix: the privileged spec requires a U-mode WFI to trap regardless of TW only when S-mode is implemented, and CHERIoT has none. Kudu (issuer.sv ir0_mode_err: wfi & TW & priv != M) and Ibex behave this way. Found as cause F (Special_TrapSysctl, Special_Post_Priv, Special_Post_Mstatus, Special_Post_Mcause). | sail-riscv 74efd9f, cheriot-sail ba93b28 (model/riscv_insts_base.sail execute WFI) |
| Interrupt taken with PC outside PCC's representable range | handle_trap_extension: MEPCC = setCapAddr(PCC, pc) and assert(representable or untagged); reachable, since jump/branch targets are only bounds-checked at fetch and interrupts are dispatched before fetch | MEPCC = clearTagIf(setCapAddr(PCC, pc), not(representable)) | A Sail bug fix: the assert only holds after a fetch bounds fault (which clears the PCC tag first); the SV build drops asserts, so the spec kept a tagged malformed MEPCC. Kudu (cheri_pkg.sv pcc2fullcap, set_address) clears the tag. Found as the B_CsrWF and Special_Post_Mepc CEXes (round 4). | cheriot-sail 5ca398e (src/cheri_sys_exceptions.sail) |
| Platform fast interrupts (mip/mie 30:16) | not dispatched: findPendingInterrupt considers only MEI/MSI/MTI (and S/U bits), so a pending enabled fast interrupt is ignored and a lower standard one is taken | dispatched first, lowest index highest, mcause 0x10 + index (I_Fast) | Kudu (irq_fast_i, cs_registers irqs) and cheriot-ibex take them with this priority; cheriot-ibex's own sail-riscv fork has the same findPendingInterrupt. Found as the Inv_E_Cur_mcause CEX (fast 27 and MEI both pending). | sail-riscv fba1588, cheriot-sail 5adb53a |
| Zbkb/Zbkx (pack, packh, brev8, zip, unzip, xperm4, xperm8) | legal (haveZbkb/haveZbkx = true) | illegal (both false); rev8 and the rotates, shared with Zbb, stay legal | Kudu implements Zba/Zbb/Zbc/Zbs only (ir_decoder.sv). Not a bug in either: Zbk* is an optional extension Kudu does not claim. | sail-riscv 9b8c527 (model/riscv_sys_regs.sail) |
| A extension (LR.W, SC.W, AMO*.W) | absent (CHERIoT's sail-riscv has no A) | ported from sail-riscv riscv_insts_aext.sail onto the FV memory interface. The address is cs1's address, checked by ext_data_get_addr (tag, seal, permissions Load for LR, Store for SC, Load+Store for AMOs, bounds); misaligned is E_Load_Addr_Align for LR and E_SAMO_Addr_Align otherwise. The SC outcome is the match_reservation port (fun2wires), driven by the harness from Kudu's data_sc_fail_i; a failing SC writes rd = 1 and no memory; an AMO is a read plus a write in one step | Kudu implements A for integer words (cmplx_unit for AMOs, the LS pipeline for LR/SC, the reservation held by the memory). The cs1 checks follow cheri_pkg.sv check_ls_err and the CHERIoT load/store rules. | sail-riscv 9b8c527, cheriot-sail b14d7ea (RV32E decode check for LR/SC/AMO) |
| Untagged PCC/MEPCC with E > 24 (raw bounds fields) | keeps raw B/T/E of any untagged cap in PCC | unchanged; the harness relaxes the comparison | Kudu's PCC (pcc_cap_t) holds decoded base32/top33 only, so an untagged cap with E>24 (CSetHigh can build one; it reaches PCC via a trap to MTCC) loses its raw B/T. Accepted as a Kudu divergence: Special_State/Post_Pcc compare only the tag of an untagged PCC (the address is checked as the PC), and the Mepc checks compare only the address of an untagged MEPCC with E>24, since a trap builds MEPCC from the same PCC. Found as the Special_State_Pcc CEX (cause G). | fv2/spec/cheri.sv pcc_eq_noaddr, xepc_eq |

Upstream behaviour that Kudu does not match, which is still kept in the spec
and therefore excluded from scope in check/top.sv (insn_in_scope):
mtvec/mepc CSR accesses (upstream raises internal_error on a write with ASR).

### 1.2 Known Sail model issues (fix pending)

CEXs where Kudu is correct and the Sail model is wrong. The model is to be
fixed but has not been changed yet, so these properties are expected to keep
failing until it is. The per-CEX status of every run is tracked in
CEX_TRIAGE.md.

None at present. The U-mode WFI trap that was listed here is fixed (§1.1, sail-riscv 74efd9f).

### 1.3 Spec change log

Every change made to the reference relative to upstream CHERIoT-Platform
cheriot-sail (dii-read-from-file, base 1765879) and its sail-riscv submodule
(base 122bcb8). The Sail repos are the kudu-fv branches of
github.com/kunyanliu/cheriot-sail (top) and github.com/kunyanliu/sail-riscv
(submodule), cloned in $E2E_TOOLS/upstream_spec/cheriot-sail; the build
inputs are fv2/spec_build/ (Makefile, Sources.mk, spec/).
spec_build/PORT_REPORT.md has the per-step detail of the FV port. §1.1 and §1.2 are the
behaviour-level views of the same changes.

**a. FV port (makes the model provable; intended to keep upstream behaviour)**

| Commit | Change |
|---|---|
| cheriot-sail 2e72030 | Port of lowRISC 4ee9a6c "Prepare for FV": removes the effective-address/VM paths and the revocation memory model (mem_read_cap_revoked becomes a port), turns the CHERI compressed instructions into decompress clauses, StoreCapImm uses the lowRISC version, and drops the DII-only rvfi_read65/rvfi_write65. x16-x31 stay; rC and wC_bits keep upstream's RV32E check (Error_not_rv32e_register), hoisted out of wC because wC becomes SV wires. |
| cheriot-sail ca0079c | Port of lowRISC cd5f3d3 "Never throw an exception": check_mtcc_for_fetch_exception no longer calls not_implemented when MTCC itself fails the fetch checks; it sets spec_mtcc_unrecoverable and takes the CHERI fetch exception. The harness does not count the flag as a spec error (int_err_o): a tagged, executable MTCC with an out-of-bounds address is reachable by software. |
| cheriot-sail 87ba739 | Points the sail-riscv submodule at the local kudu-fv branch. |
| cheriot-sail ab61987 | Points the sail-riscv submodule at github.com/kunyanliu/sail-riscv kudu-fv (2026-12-03, no spec change). |
| sail-riscv b0589c3 | Squash of kudu-fv-steps: lowRISC sail-riscv 5fca3f9 (all FV-enabling changes: aligned-word memory with byte enables, split-access mtval, decompress+execute, C_ILLEGAL to ILLEGAL, CSR rs1 read only on write, no strings/VEXT/MMIO, PMP unreachable) with the 15 Ibex-behaviour commits reverted, and the CHERIoT semantics re-applied: MIE-gated dispatchInterrupt, MPP and mtvec reset values, RV32E check in rX/wX_bits, read_mcycle_value, misa, no mconfigptr, no A extension. Also restores Zba/Zbb/Zbc/Zbs/Zbkb/Zbkx, FENCE_TSO and SRET (illegal); keeps the __ReadRAM_Meta/__WriteRAM_Meta calls (FV tag ports); removes RV64-only compressed instructions and satp; adds register spec_trap (set by trap_handler). |

**b. Behaviour changes to the Sail source (see §1.1)**

| Commit | Change | Kind |
|---|---|---|
| sail-riscv 4520628, cheriot-sail 84ab893 | SFENCE_VMA removed: decodes as ILLEGAL in every mode | deviation (Kudu-aligned) |
| sail-riscv 740ba28, cheriot-sail d7f76c4 | mcause write keeps bit 31 and bits 4:0 (WLRL) | deviation (Kudu-aligned) |
| sail-riscv 9d7bd77, cheriot-sail e6554e3 | legalize_mie: SEIE/STIE/SSIE read 0, fast-interrupt enables 30:16 kept | Sail bug fix (no S-mode) |
| sail-riscv 9d7bd77, cheriot-sail e6554e3 | legalize_mstatus: an unsupported MPP (0b01, 0b10) becomes Machine | deviation (Kudu-aligned, WARL) |
| sail-riscv 9d7bd77, cheriot-sail e6554e3 | checked_mem_write calls ext_check_phys_mem_write again (CHERIoT MSHWM store update) | port bug fix (b0589c3 had dropped the call) |
| cheriot-sail dd34eaa | ext_decode/ext_decode_compressed: rv32e_illegal(ast) turns any instruction using x16-x31 into ILLEGAL/C_ILLEGAL at decode; the execute-time Error_not_rv32e_register path stays but is no longer reached | Sail bug fix (RV32E priority) |
| cheriot-sail 3e3a02c | rv32e_illegal: dropped the C_ADDI_HINT, C_MV_HINT, C_ADD_HINT and C_SLLI_HINT cases; Kudu zeroes their register fields, so they never trap (dd34eaa wrongly made c.mv x0,x17 illegal: g_cmt[0].Cmt_Trap) | fix of dd34eaa |
| sail-riscv 67633f5, cheriot-sail 1663dfc | dispatchInterrupt: M interrupts are enabled when priv != Machine or mstatus.MIE=1; the assert(priv == Machine) is dropped | Sail bug fix (U-mode interrupt enable) |
| sail-riscv 74efd9f, cheriot-sail ba93b28 | execute WFI: in User mode, illegal only when mstatus.TW=1 | Sail bug fix (no S-mode) |
| cheriot-sail 5ca398e | handle_trap_extension: MEPCC tag cleared when setCapAddr(PCC, pc) is not representable (interrupt at an out-of-range PC), replacing the assert | Sail bug fix (interrupt before fetch check) |
| sail-riscv 9b8c527, cheriot-sail b14d7ea | A extension (riscv_insts_aext.sail, CHERIoT cs1 checks, match_reservation as an input port); haveZbkb/haveZbkx false; RV32E decode check for LR/SC/AMO | scope extension; deviation (Kudu-aligned, Zbk*) |
| sail-riscv fba1588, cheriot-sail 5adb53a | Minterrupts.fastI (30:16), InterruptType I_Fast with FastInterruptId; findPendingInterrupt takes the lowest pending fast interrupt first; dispatchInterrupt/handle_interrupt carry the id (spec/main.sail and riscv_step.sail updated) | deviation (Kudu/cheriot-ibex-aligned platform interrupts) |

Not yet changed in the Sail source (§1.2): none.

**c. Spec build inputs (fv2/spec_build)**

A copy of cheriot-ibex dv/formal's Makefile, Sources.mk and spec/*.py.

- Makefile/Sources.mk: CHERI = ../../src (relative to the model directory);
  the hints and Zb* instruction files are added; riscv_insts_aext.sail stays
  out; SAIL_EXTRACTED adds the <_u operator (needed by
  encCapabilityToCapability since upstream 087d07f).
- spec/main.sail: dispatchInterrupt/handle_interrupt in the (intr, priv) form
  (no fast IRQs); try_execute maps Error_not_rv32e_register to
  handle_illegal(), as upstream riscv_step; main wraps main_inner in try/catch
  and reports Error_internal_error / Error_not_implemented on the
  spec_internal_error / spec_not_implemented outputs; main clears the four
  spec_* flags (including spec_trap and spec_mtcc_unrecoverable) at the start
  of each step.
- spec/variants/: ierr_main.patch (spec/main.sail with the instruction
  fetch error as the free fun2wires input fetch_bus_err; the ierr and derr
  builds) and derr_riscv_mem.patch (sail-riscv riscv_mem.sail with the
  data_rd_err/data_wr_err inputs; derr only). The Makefile applies them for
  VARIANT=ierr/derr.
- The post-processing scripts (fix_pmp_bug.py, unreachable_loc_info.py,
  extract_funcs.py, cull_funcs.py) are unchanged from cheriot-ibex.

**d. Harness-side spec interface fixes (fv2/spec, fv2/check)**

These change how Kudu state is mapped onto, or compared with, the spec;
they do not change the Sail model.

| File | Change | Found by |
|---|---|---|
| fv2/spec/cheri.sv regcap2sail | Overrides T with Kudu's top9 (as well as E). With cE=0 the Sail decoder derived T[8] as a denormal, so the root PCC/MTCC decoded with the wrong top. | Spec_NoIntErr0/1 |
| fv2/spec/spec_api.sv mem_read_cap_o | A capability load requires a width-8 __ReadRAM_Meta call; upstream checked_mem_read calls it on every load, so c.lwsp was flagged as a cap load. | Mem_IsCap |
| fv2/spec/cheri.sv pcc2sail | Uses pcc2fullcap_lite: pcc2fullcap's set_address clears the tag when the PC is outside the representable range, but Sail's PCC keeps its tag (the fetch fault is reported separately). | Special_State_Pcc |
| fv2/spec/cheri.sv cap_well_formed, fv2/check/checks.sv Mem_RdataCapWF | Environment assumption: tagged caps returned by memory are well formed (E <= 24, 0 <= base <= top <= 2^32); see §4.4. | CSR_Post_Mscratchc, CSR_Post_Mtdc, Special_State_Pcc |
| fv2/spec/cheri.sv pcc_eq_noaddr, xepc_eq | Untagged PCC compared on tag only; untagged MEPCC with E > 24 compared on address only (Kudu divergence G, §1.1). | Special_State_Pcc |

## 2. Spec interface (sail_ibexspec)

- One combinational step per call: inputs are the pre-state
  (x1..x31 as t_Capability, PCC, nextPC, CSRs), insn_bits and mode
  (IDEX, IFERR, IRQ); outputs are the post-state and main_result.
- Side effects are exposed as fun2wires ports: wX/wC (register write),
  read_ram/write_ram (2 granules each, addr/data/be), __ReadRAM_Meta /
  __WriteRAM_Meta (tag), mem_read_cap_revoked (revocation bit lookup).
- misa.E selects RV32E at run time. Kudu reports E=1 when cheri_pmode=1
  (cs_registers.sv:132-146), matching the Ibex harness.
- Ibex-only state (nmi, nmi_mode, mstack*) is tied off: Kudu has no NMI.

## 3. Kudu micro-architecture facts the harness relies on

All paths relative to kudu_top.

| Topic | Fact | Source |
|---|---|---|
| Program order | ir0 = ira_is0 ? ira : irb; ir1 the other | issuer.sv:285 |
| Issue | ir0_normal_issued / ir1_issued, only in CSM_DECODE | issuer.sv:305-342, 749 |
| Slot-1 restrictions | never sysctl, cmplx (AMO), error, brkpt, or after a CJALR (pmode) | issuer.sv:753-758 |
| Same-pair RAW | allowed; slot 1 gets slot 0's result by forwarding | issuer.sv:410-417 |
| Same-pair WAW | serialised (wr_req_conflict) | issuer.sv:422 |
| Serialised ops | sysctl (wfi/ecall/ebreak/mret/dret/fence.i, CSR writes to mstatus/mie), AMO, IRQ, debug, issue-time errors wait in CSM_WAIT_CMT0 until the scoreboard is empty | issuer.sv:505-540, 760-775 |
| Other CSR ops | executed in order inside ls_pipeline (csr_* ports), with loads/stores | kudu_top.sv:508-525 |
| Commit | sbd_fifo (8 entries, 2 wide) in order; committer dequeues via sbdfifo_rd_rdy | committer.sv:89-114 |
| GPR writes | 3 ports; rf_we2 = LSU (early/late load); priority 2 > 1 > 0 | committer.sv:113-179 |
| Exceptions | committer cmt_err -> issuer CSM_CMT_FLUSH -> cmt_flush to all pipes, pc_set to handler | issuer.sv:494-505 |
| Memory | data_req_o is driven by the LSU state machine, before commit; misaligned non-cap accesses split | load_store_unit.sv:344-441 |
| dcache | loads to cacheable addresses can hit without a bus access; enabled by cpuctrl.dcache_en (reset = CFG.DCacheEn) | dcache.sv, cs_registers.sv:1560 |
| Revocation | load filter (trvk) clears tags of loaded caps late; CLC destinations reserved until trvk | issuer.sv:450-490, ls_pipeline.sv |

## 4. Proof architecture

### 4.1 Where the spec is evaluated

At issue (CSM_DECODE, ir0/ir1 issued), or at CSM_ISSUE_SPECIAL for
serialised instructions/IRQs. At that point the instruction bits, PC and the
operand values actually used (forwarded) are known, which is the Ibex "ID/EX"
point.

Two chained spec instances, spec0 and spec1:
- spec0 pre-state = architectural state after every older instruction;
- spec1 pre-state = spec0 post-state (same pair).
A single issued instruction uses spec0 only.

### 4.2 Architectural pre-state (abstraction function)

Kudu's register file and CSRs lag behind issue (older instructions may be
in flight). The pre-state is therefore not read from the RF/CSRs directly.
Instead it is built as:

- GPRs: the operands Kudu itself supplies (ira/irb_full_data2_fwd), for the
  registers the instruction reads. Unread registers are left free (Ibex
  "reg_driven" trick).
- Continuity: a shadow architectural state (spec_past_*) is updated from each
  spec step's post-state. Properties then require each later pre-state to
  equal spec_past_*. This chains the instruction stream and catches wrong
  forwarding, a wrong RF write or a lost CSR update.
- CSRs: serialised instructions see committed CSR state (cs_registers_i.*_q).
  Ordinary instructions do not read or write CSRs other than through
  ls_pipeline, whose in-order execution makes cs_registers state correct
  when the CSR op executes. The spec step for a CSR op therefore takes its
  CSR inputs from spec_past_*, and the check compares the CSR effect when
  ls_pipeline performs it.
- PCC: ex1_pcc_cap / ir_pcc_cap plus the instruction PC from ir*_dec.pc.

### 4.3 Follower and checks

Each issued instruction gets a follower entry, keyed by its scoreboard slot,
holding the spec outputs (wX/wC, next PC/PCC, memory ops, CSR post-state,
main_result/exception). The entry advances with Kudu's own sbd_fifo
pointers and is cleared by cmt_flush, so it needs no separate pipeline
model.

Checks, one SVA group per instruction class:

| Check | When | Compared |
|---|---|---|
| Next PC | next issued instruction (or pc_set target) | spec nextPC / nextPCC |
| GPR write | committer rf_we* for this entry | wX/wC (address, data, capability) |
| Memory | LSU data_req_o for this entry (alt-LSU lemma) | read_ram/write_ram/meta: addr, be, wdata, is_cap |
| Load data | committer write of a load | spec result given the bus rdata |
| Exceptions | cmt_err / CSM_CMT_FLUSH and handler entry | main_result, mcause, mtval, mepc(c), handler PC |
| CSR | cs_registers write enables | spec CSR post-state |
| IRQ | CSM_ISSUE_SPECIAL with IRQ | mode=IRQ step |

### 4.4 Environment assumptions (stage 1)

Decision (2026-11-18): these restrictions — debug off, dcache off, no
mtvec/mepc CSR accesses — are kept for the rest of the e2e proof (stages 2
and 3 as well), not only for stage 1. The A and B extensions were brought
into scope on 2026-11-26; stages 1 and 2 were re-closed with them on
2026-11-27.

- cheri_pmode_i = 1 (Env_Pmode; free under E2E_RV32, see "RV32 variant"
  below), constant boot_addr_i (Env_BootAddr) and
  hart_id_i (Env_HartId, free but stable after the first cycle),
  debug_req_i = 0 (Env_NoDebugReq), no breakpoint triggers. All in
  check/top.sv.
- Instruction scope. Since review 1 (2026-11-25, fv_review_1.md gap 3) the
  scope is decided on the raw bits Sail decodes, not on Kudu's decode:
  Env_InsnScope (check/top.sv, insn_in_scope) restricts only 32-bit
  instructions, whose bits are the memory word (Fetch_Iss*); every 16-bit
  parcel is in scope, so a mis-expansion reaches the spec. Since 2026-11-26
  the only exclusions are SYSTEM CSR accesses outside the whitelist and to
  mtvec/mepc; OP, OP-IMM (all of B, including illegal encodings) and the AMO
  opcode 0x2f (LR/SC/AMO, including illegal ones) are fully in scope. The
  whitelist is mstatus (0x300), misa (0x301), mie (0x304), mscratch
  (0x340), mcause (0x342), mtval (0x343), mvendorid/marchid/mimpid/mhartid
  (0xf11-0xf14) and mshwm/mshwmb (0xbc1/0xbc2). Excluded: mtvec (0x305) and
  mepc (0x341) (a Kudu/Sail divergence, §1.1), mip, mstatush, the counters
  (mcycle, minstret, mhpm*, mcountinhibit), trigger, debug and PMP CSRs,
  cpuctrl, and the illegal-instruction trap for an unimplemented CSR number.
  The spec is fed mcycle = 0 and mcounteren = 0. The
  former Env_NoBrkpt assume is an assert (Scope_NoBrkpt: triggers cannot be
  armed), and Scope_IsComp checks Kudu's length decode against the raw low
  bits.
- Atomics. An AMO is one spec step (st_special, special case CMPLX, harness
  signal s0_cmplx) but two cmplx_unit scoreboard entries and two bus
  requests (amo_flag 0100 read, 1000 write); the follower records both
  (amo_rec_*, amo_wr_ent_q) so the usual Cmt_* and Mem_* checks apply to
  each, and Mem_AmoFlag checks data_amo_flag_o for every request (LR 0001,
  SC 0010). The SC outcome is free but tied: the spec's match_reservation
  input (spec*_sc_ok_i) must equal !data_sc_fail_i on the SC response
  (Mem_ScFail), i.e. the reservation lives in the memory, as in Kudu. A
  failing SC still issues a write request; its data and byte enables are
  unchecked, since the memory drops it.
- Revocation: by default none (Env_NoRevoke, tsmap_rdata_i = 0). Hence tag
  comparisons are exact (review 1 gap 4). With E2E_REVOKE=1 (2026-11-30,
  bounded checking only) one symbolic heap granule is revoked: free inputs
  rvk_on_i/rvk_ptr_i, rigid for the whole trace (Env_RvkRigid). The spec
  clears the tag of a CLC whose loaded capability's base lies in that
  granule (spec_instance.sv f_rvk, from the spec's mem_revoke_granule
  output), and Env_Tsmap returns the same bit for Kudu's tsmap read
  (cheri_trvk_stage); the other bits of the tsmap word are free. Kudu
  clears the tag a few cycles after the CLC write, so Cmt_Wr compares the
  committed value with the revoked tag applied (follower fol_rvk,
  revoke()), and operand checks ignore the tag for instructions that read
  their sources as integers only (checks.sv rc_op: opcodes OP, OP-IMM,
  BRANCH, SYSTEM, MISC-MEM); every other use, including LR/SC/AMO, is
  compared exactly. Covers Cov_RvkClr (reached at 10 cycles) and
  Cov_RvkAmo show the clear path is reached.
- dcache off: the harness builds kudu_top with a local copy of KuduCfg1
  with DCacheEn = 0 (cpuctrl.dcache_en then reads 0). This is a harness
  config, not an RTL change. It stays off for the whole e2e proof.
  Decision (2026-12-02): the dcache stays outside the e2e proof and is
  verified separately by the block-level proofs in dcache/ (dcache/README.md):
  dcfv (forwarded load data equal memory), lspfv/lspeq (with the cache on,
  ls_pipeline issues the same bus requests and commits the same results;
  forwarding is never stale; OBI stability). Bringing it into e2e was
  estimated at 1-2 weeks, mostly new stage-2 register-correspondence helpers
  for LS forwarding (Group H assumes none), plus a tie between the forwarded
  value and the later bus response, and an expected 1.5-2x L0 run time.
  What this split leaves unverified:
  - the consumer side of LS forwarding: the issuer's RAW bypass from
    fwd_act/fwd_info and the operand selection in alu_pipeline and
    mult_pipeline (never exercised with DCacheEn = 0);
  - the block proofs' Env_* assumptions are not discharged against the core,
    in particular Env_FlushErr (flush only after a committed LS error), the
    AMO/complex issue rules and the one-outstanding-request protocol;
  - cpuctrl.dcache_en writes (cpuctrl is out of scope, see §6.1).
- Memory responses (check/top.sv, as fv1/fv_fcov_env.sv): a grant only
  answers a pending request (Env_InstrGntReq, Env_DataGntReq); a fetch
  request is granted within 0-3 cycles (Env_InstrGntWithin) and a data
  request within 0-1 (Env_DataGntWithin); each grant gets exactly one
  response, in order, in the cycle after it (Env_InstrRsp, Env_DataRsp,
  Env_*RspBy). The bounds are defines (2026-12-01): E2E_IGNT_MAX (3),
  E2E_DGNT_MAX (1), E2E_IRSP_MAX (1), E2E_DRSP_MAX (1); a response comes
  1..*_RSP_MAX cycles after its grant. Granted requests are tracked by a
  ghost queue per bus (iq_cnt/iq_addr/iq_age for fetch, data_rsp_due/dq_age
  for data); instr_rsp_due/data_rsp_due mean "a response is outstanding",
  fch_rsp_addr is the queue head and the fetch invariants (Inv_G_FOut,
  Inv_G_FBusA per entry, Inv_G_FDiscP/FDiscH/FHeldRm) are stated over the
  outstanding count. Bus_DataOne / Bus_InstrRoom check the queues cannot
  overflow; Inv_Q_* bound the ages when *_RSP_MAX > 1. The defaults give
  exactly the old timing (stage-1 A/B: same depths, same runtime). Stage-2
  L1 (fetch group) step-passes at IRSP=DRSP=1, 2 and 3 with no runtime
  increase. The full stage 2 (with E2E_IERR) is closed at IRSP=DRSP=2 and
  re-confirmed at 1 (2026-12-02, rounds ck2/ck1 plus 120 min reruns of
  the slow Inv_F_LsqTrap/LsqCause entries); L0 runs 15-50% slower at 2.
  It is also closed at DGNT_MAX=2 (data grant within 0-2, IRSP=DRSP=1,
  with E2E_IERR; 2026-12-03, round dg2): L0 867, L1 46 and L2 6
  properties step-pass, base and s1a give no cex, and the slowest L0
  entry takes 2678 s against 2770 s at DGNT_MAX=1 (no slowdown).
  A 2-cycle response needs these helpers (check/inv.sv), because the
  step's free state otherwise holds unreachable values: Inv_D_RspCur
  (while a data response is due, lsq_rsp_ent_q equals lsq_cur_q),
  Inv_D_RspIdx / Inv_D_RspIdxMis (its split index), Inv_F_LsqNoBerr /
  Inv_F_NoBerr (without E2E_DERR no follower entry holds a bus error)
  and Inv_F_NoRvk (without E2E_REVOKE fol_rvk is 0). The
  Live_* bounds (§5.3) are not yet derived from the defines. The optional +define+E2E_ZERO_WAIT variant grants
  every request at once (Env_InstrGntNow, Env_DataGntNow), for deeper BMC.
- Data-bus errors: by default none (Env_NoDataErr, data_err_i = 0), so
  load/store access faults from the bus (mcause 5/7) are not exercised.
  CHERI and misalignment faults, which Kudu raises itself, are in scope.
  With E2E_DERR=1 (2026-11-30, bounded checking only; implies E2E_IERR) the
  spec is built with build_spec.sh derr (out_derr), where every
  data word access first asks the new functions data_rd_err/data_wr_err
  (fun2wires, slot 0 = first word, slot 1 = second word; an AMO reads with
  rd slot 0 and writes with wr slot 0) and raises a load or store/AMO
  access fault on an error. Those answers are free inputs per step, so an
  error need not repeat on a later access to the same word.
  Harness_DerrRd/Wr check that each answer belongs to a word the spec
  really accesses, and Mem_RspErr makes each Kudu response carry exactly
  the error the spec was given for that word; responses to accesses the
  spec does not make (trap shadow, early CHERI traps, a failing SC's write)
  are error-free. An entry that traps only on a bus error still makes its
  bus requests, so it is checked like a non-trapping one (mem_chk, f_berr).
  A capability access is one 65-bit transaction but two spec words: only
  a first-word error is modelled (Env_DerrCapRd/Wr), since a second-word
  error would give the spec mtval = addr + 4. Covers Cov_Derr* show load,
  capability-load, SC and trap paths reached (7-9 cycles); store,
  capability-store, second-word, AMO and LR covers were still open at the
  BMC bound (8-11 cycles).
- Instruction-bus errors: by default excluded (Env_NoInstrErr,
  instr_err_i = 0). With E2E_IERR=1 in the environment of the flow scripts
  (stages 1 and 2 closed 2026-12-02; stage 3 closed 2026-12-06, round c3) the assumption is dropped: the spec is built
  with build_spec.sh ierr (out_ierr), whose altFetch asks the new
  function fetch_bus_err (fun2wires, slot 0 = PC, slot 1 = PC + 2) and
  returns E_Fetch_Access_Fault with mtval = the faulting parcel's address;
  the harness answers it from Kudu's issued fetch_err/ferr2w flags, and
  check/fetch.sv ties those flags to the bus (see Instruction fetch). An
  error is a fixed property of a 64-bit fetch word, like its data: a word
  that errs once errs on every fetch, so transient errors (one fetch fails,
  the refetch succeeds) are not modelled.
- Interrupts (Env_IrqHeld): an asserted irq_* line stays asserted until the
  core saves a trap cause (any trap, not necessarily that interrupt's).
  Lines that drop before they are taken are not explored (review 1 gap 6).
  The spec's mip is Kudu's own mip register (check/abs.sv), so the wiring
  from irq_*_i to mip is not checked (review 2 gap 7). Kudu has no NMI.
- Data memory: there is no memory model. Load data and tags are free; the
  Mem_Rdata* assumes (check/checks.sv) only tie each bus response to the
  value the spec read for that load, after the request address, size and
  byte enables have been checked. Store-to-load data flow is therefore not
  checked end to end (Kudu has no store-to-load forwarding, and the dcache
  is off, so a load always reads the bus). The SC outcome is tied in the
  same way (Mem_ScFail, see Atomics).
- Instruction fetch (gap found and fixed 2026-11-25, check/fetch.sv).
  Until then this section said fetch data was "free, compared against the
  spec insn_bits at issue". It was not: Sail decodes insn_bits_of(ir_dec)
  (abs.sv), i.e. the bits Kudu itself issues, and nothing tied those bits
  to the memory at the PC. A front-end bug that issued the wrong bits for a
  PC (wrong lane or word in fetch_fifo64, a misaddressed request, stale ALT
  data, a reordered s0 FIFO entry) passed every check, because Sail and
  Kudu then agreed on the same wrong instruction. The data side never had
  this gap (Mem_Rdata* tie load data to Sail's reads only after the request
  address/size checks). Fix: a frozen symbolic halfword address fch_a and
  value fch_h (free, never change; the divider-proof trick). Env_FetchMem
  assumes that every fetch response whose granted 8-byte word covers fch_a
  returns fch_h in that lane; all other fetch data stays free. Fetch_Iss0
  and Fetch_Iss1 assert, at every issue that Sail decodes (s0 at every
  non-interrupt step, IDEX or IFERR, since 2026-11-29, before only IDEX;
  s1), that the issued parcel at fch_a equals fch_h: the compressed parcel
  or low half when pc == fch_a, the high half of a 32-bit instruction when
  pc + 2 == fch_a. As fch_a/fch_h are arbitrary, this proves that every
  issued instruction is the memory content at its PC. Assumption: memory
  is constant while it is fetched; self-modifying code (stores to code,
  FENCE.I) and external writes to code are out of scope. Covers
  C_FetchIss* (compressed, 32-bit, high half, word-straddling, slot 1)
  show the check fires. Helper invariants Inv_G_F* are in §5.1.
  With E2E_IERR, the frozen word fch_a[31:3] also has a frozen error flag
  fch_e: Env_FetchMem makes every response for that word report
  instr_err_i == fch_e, with fch_h in the lane only when there is no
  error, and Fetch_Iss0/1 also check that the issued fetch_err/ferr2w
  flags equal the errors of the parcels at pc and pc + 2. Covers C_FetchErrLo/Hi/Mc show
  both error positions and the access-fault mcause are reached. The
  no-error invariants Inv_G_FErrIn/FErrQ/FErrAlt/FErrS0/FErrS1 are then
  dropped, and the IR-entry data invariants are guarded by "no older entry
  carries a fetch error" (the errored instruction traps at issue and
  flushes everything after it).
- Tagged capabilities loaded from memory are well formed (Mem_RdataCapWF in
  check/checks.sv, cap_well_formed in spec/cheri.sv): E <= 24 and decoded
  bounds 0 <= base <= top <= 2^32, using Sail getCapBoundsBits arithmetic.
  Software cannot derive other encodings from the root capabilities, and
  Kudu and Sail handle them differently (Kudu's SCR write clears the tag of a
  cap whose base wraps; the PCC keeps only decoded bounds). Stage 2 should
  justify this with a memory invariant (every tagged cap in memory was stored
  from a register). Mem_SpecRdCapWF0/1 assume the same for the spec's load
  data at issue, and Mem_RdataCapWFAny for every tagged bus response
  (including loads in a trap shadow, whose data still enter the LS
  write-back FIFO).
- No PC wrap (Env_NoPcWrap in check/top.sv, added in stage 2): no issued
  instruction ends at 2^32. Sail's CJAL/CJALR assert that the link cap at
  nextPC is representable, and that fails when nextPC wraps to 0; sail_assert
  is a no-op in the SV build, so the spec writes a malformed cap (found by
  B_RegWF in s2ind40).
- No CSpecialRW read of a lossy MEPCC (Env_NoDivGRd0/1 in
  check/spec_instance.sv, added in stage 2 / s2ind67): no non-trapping
  CSpecialRW with rd != 0 and SCR MEPCC while the spec MEPCC is untagged with
  E > 24. Under Kudu divergence G (§1.1) that MEPCC came from a lossy PCC,
  and the read would expose Kudu's decoded bounds in rd (found as the
  LsWbData cex in s2ind67; user decision 2026-11-21). Extended in s2ind73
  (f_mepc_lossy) to an E = 24 MEPCC whose T[8] is not canonical for its B[8]:
  the spec's main_inner hack (cheriot-ibex issue #11) clears PCC.B[8] at
  E = 24, a trap copies that PCC into MEPCC, and wC's encode/decode then
  recomputes T[8] from the cleared B[8], changing the top bound. Kudu returns
  the raw T, whose bounds match unmodified Sail (s2tmo1 Cmt_Wr cex).
- Divide lemma (Env_DivLemma in check/spec_instance.sv, added in stage 2 /
  s2ind74): when multdiv32 reaches MD_FINISH with the operands, operator and
  signed mode latched from a recorded non-trapping DIV/DIVU/REM/REMU issue,
  imd_val_q[0] equals the recorded Sail wX result. It composes two lemmas
  justified outside the e2e harness: (K) multdiv32 at MD_FINISH computes the
  RISC-V M result of its latched inputs; (S) Sail execute_DIV/REM computes
  the same function. K: div/tb_divk.sv (Verilator, no licence) checks every
  MD_FINISH against a reference under random flushes, idle gaps, input
  changes while busy and data_ind_timing; 16 seeds x 1M divides passed
  (2026-11-23), and two RTL mutants are caught. K is also proven formally
  (2026-11-25) in two parts. (K1) div/divfv.sv + div/divfv.tcl (Jasper,
  every multdiv32 input free): at MD_FINISH, imd_val_q[0] equals f_rdiv of
  the latched operands, operator and mode, where f_rdiv is the RISC-V
  special cases around f_udiv, a restoring divider loop (Div_Result, under
  Env_DivLemma's DIV/REM, mode 00/11 premise). It is a joint 2-induction
  over per-state and per-counter helpers, with a from-reset base case and no
  counterexample. All 84 assertions are proven or step-pass in about 40 s.
  The reference is the loop unrolled into a wire chain (Ref_Chain proves it
  equal to the loop). The chain is fed from frozen symbolic operands
  fa/fb/fsm, and each property is guarded by "the latched operands are
  fa/fb/fsm". That is equivalent, by instantiating fa := op_a_q etc., but
  both induction time frames then share one reference circuit; without it
  the step times out. Covers reach MD_FINISH, including a second divide in
  one trace. Mutants d1 (zero-divisor sign fix-up removed) and d2
  (quotient bit shifted by div_counter_d) give from-reset counterexamples.
  (K2) div/udiv_z3.py (z3) proves f_udiv equals unsigned / and % for all
  32-bit inputs (loop invariant per step plus uniqueness of div/mod), and
  f_rdiv equals the RISC-V M DIV/DIVU/REM/REMU semantics, including a zero
  divisor and INT_MIN / -1. Rerun with div/divfv.tcl (and
  python3 div/udiv_z3.py, in $E2E_TOOLS/pyenv); the mutants are
  div/mut/d1_divzero.diff and d2_oneshift.diff (divfv.tcl header). S: by inspection of the generated spec: operands are
  sign/zero-extended to 128 bits; DIV gives -1 on a zero divisor, else the
  truncating quotient, clamped to xlen_min_signed when signed and above
  xlen_max_signed; REM gives the dividend on a zero divisor, else the
  truncating remainder (stub.sv: SV signed / and %, which truncate toward
  zero); wX takes the low 32 bits. The iterative divider is otherwise intractable inside the
  induction. Inv_H_DivFol/Busy/Wait/Done in check/inv.sv tie the divider
  state to the record; Cmt_DivData reports the divide write data, so
  Cmt_Wr stays assumption-free.
- Multiply lemma (Env_MulLemma in check/spec_instance.sv, added in stage 2,
  2026-11-24): same scheme as the divide lemma. When multdiv32's
  mult_en_i is high, the harness records the issuing step's Sail operands
  (X(rs1), X(rs2)), instruction and wX result, and mirrors the multiplier's
  op_a/op_b/operator/signed_mode. Until the next enable, mult_result_o equals
  the recorded wX when the mirrored inputs, operator and signed mode match
  the recorded ones. It composes (K) and (S), both proven formally:
  K: Conformal LEC proves the signed_mult_33x33_wallace tree equal to a*b
  for all inputs (fv2/mult: run_mult.sh lec, 66/66 Equivalent in each of four
  variants: b[32] = 0 and b[32] = 1 cover all inputs; a mutated compressor
  gives 64/66 Non-equivalent, run_mult.sh lecmut). Jasper proves the plStageNum = 5 pipeline gives
  product == $past(a*b) after an enable and holds it otherwise
  (fv2/mult: run_mult.sh mulpipe; P_Pipe, P_MulProd, P_Hold). mult_result_o selects
  [31:0] or [63:32] by the mult_op latched on enable.
  S: Jasper proves the 256-bit product in the generated execute_MUL equals
  the 66-bit signed product of the 33-bit sign/zero-extended operands
  (fv2/mult: run_mult.sh mulnarrow, P_eq; spec_mul_check.sh ties its narrowed spec to the build). By inspection, execute_MUL extends each
  operand by signed_rs1/rs2 and takes bits [31:0] or [63:32] for wX.
  Without the lemma, MulIss_C[1-4] timed out (40 min) even with K assumed
  (Ext_K_MulProd/Hold in check/inv.sv, now opt-in with E2E_MULPROD), with
  the multiplier output cut, or with a narrowed spec. The solver had to
  equate two different multipliers whose operands are equal only through
  the spec's register-file mux. With the lemma, MulIss_C[1-4] step-pass in
  about 70 s each (s2mull_20261124_200527, product cut by stopat).

**RV32 variant (E2E_RV32).** E2E_RV32=1 (environment variable at mkrun
time; +define+E2E_RV32) proves kudu_top built with CHERIoTEn = 0 (no
CHERIoT define, RegW = 32), KuduCfg1, against the plain RV32 spec
(spec_build VARIANT=rv32, Sources_rv32.mk: sail-riscv RV32IMCAB without the
CHERIoT extension, installed in $E2E_TOOLS/upstream_spec/out_rv32). It cannot
be combined with E2E_IERR, E2E_DERR or E2E_REVOKE. Same stages, flows and
Env_*/Scope_* assumptions as the CHERIoT proof, except:

- Env_Pmode is dropped: cheri_pmode_i is free. Every RTL consumer masks it
  with CHERIoTEn (alu_pipeline passes the masked value to alu_decoder), so
  the proof also shows the CHERIoTEn = 0 core ignores the pin.
- spec/rv32_types.sv replaces ext_bounds.sv. Every register, PC and CSR
  value is a data capability (cheri.sv dataCap: address only, all other
  fields 0) on both sides; cap_eq_noaddr is 1, so capability comparisons
  compare addresses. Inv_B_Rv32DCap states that every spec-side capability
  (spec_past_*, past_regs, follower and AMO-record writes) is a data
  capability, which the comparisons no longer imply.
- Kudu-side encodings follow KCheriEn (top.sv): mvendorid/marchid are the
  non-CHERI values (spec_instance.sv KMvendorId/KMarchId); mshwm/mshwmb are
  illegal CSRs (inv.sv f_csr_ill) and there is no ASR check; load/store
  checks use check_ls_err with pmode 0 (no tag/permission/bounds faults,
  align faults only for AMOs); an illegal-CSR trap's mtval is the
  instruction; 64-bit (funct3 = 3) loads/stores are illegal.
- With no sentries, mstatus.mie changes only at serialised steps, so the
  CSR chain links mie (e_st_eq), a trap's post MPIE equals its pre-state MIE
  (e_trap_mst), and an LSQ entry's issue-time kreq.mie equals its pre-state
  MIE (Inv_E_LsqKMie, Inv_E_CurKMie).
- Stage 3c: TrvkStuck holds trvk_outstanding (tied to 0, no gen_trvk) high
  in WAIT_TRVK.

RTL notes (CHERIoTEn = 0, benign): ir_decoder.sv decodes OPCODE_CHERI (0x5b)
as a CSR-like LS instruction even without CHERIoT, but marks it illegal, so it
traps at issue (inv.sv inv_csr_ok still accepts it at IR level);
alu_decoder.sv:115 reads the raw cheri_pmode, which its caller has already masked.

Results (2026-12-04, $E2E_TOOLS/kudu_e2e/rv32_h_*): stage 1 assertions
no cex (18 proven, the rest bounded at depth 7-17); stage 2 L0 (both
shards), L1 and L2 every property proven or step-passed at depth 4, fetch
base 221 proven, 0 cex. Stage-1 covers: 44 of 47 hit; Cov_LoadCap and
Cov_StoreCap are unreachable (no capability accesses without CHERIoT),
Cov_FetchExc undetermined at depth 17 (rv32_h_s1c). Stage 3: 3b all 56
Live_* lemmas proven for unbounded time from reset (longest 2424 s,
rv32_h_s3b); 3c all four mutants killed (TrvkStuck by D_Trvk @17,
CmplxNoDone by D_WCmplx @40, LsuNoResp by D_Lsu @18, NoWake by Wake @14,
rv32_h_s3c); 3a no cex (Live_* to depth 25, except R_LsqHd 22, R_IssRdy 14,
R_ShTl 13, R_IssWr 9, all proven in 3b), 8 Cov_Live_* hit, Cov_Live_D_TrvkO
unreachable (trvk_outstanding is tied to 0) (rv32_h_s3a).

**KuduCfg2 variant (E2E_CFG2).** E2E_CFG2=1 (environment variable at mkrun
time; +define+E2E_CFG2) builds kudu_top with KuduCfg2 instead of KuduCfg1
(check/top.sv kudu_e2e_cfg, still with DCacheEn = 0). It combines with
E2E_IERR. Spec, checks and Env_*/Scope_* assumptions are unchanged; only
invariants that name KuduCfg1-only front-end state are swapped:

- IR stage: StageBypass[1] (gen_no_stage1) removes the register-read stage,
  so Inv_A_IraRd*/IrbRd*/IraAddr/IrbAddr are dropped; the s0 buffer is the
  2-entry stage_fifo gen_stage0_direct (Inv_G_S0Full: full only with equal
  pointers), and the PC chain goes from IR0/IR1 straight to fetch_fifo64
  (Inv_G_PcS1Ft/PcNoneFt replace the s0 dual_fifo chain).
- IfCompDecEn = 1: IR entries hold IF-decompressed instructions; group
  g_inv_ire (Inv_A_IrErrs/IrComp/IrCdec) ties each occupied word to a
  reference compressed_decoder run on its raw parcel c_insn.
- IfRdataBypass = 1: no prefetch input register, so fch_in_addr is the
  bus response address and Inv_G_FInD/FInA are dropped (check/fetch.sv).
- AltEnable = 0 (no ALT table: Inv_G_FAlt*, FErrAlt and the s0 ALT
  invariants are dropped; Inv_G_AltIr) and PredictUseBtb = 1 with BTB/JTB
  targets that branch_unit re-checks (Inv_G_PtkIr/EvenIr/KindIr, Inv_G_EvenBtb,
  Inv_G_EvenJtb: predicted targets are even; they may be stale).

Results (2026-12-06..07, $E2E_TOOLS/kudu_e2e/cfg2_20261206): stage 1 no
cex and covers 48/48, default and E2E_IERR. Stage 2: default (880
properties) and E2E_IERR (876) L0 (8 shards), L1 and L2 have no cex, and
every property is proven or step-passes except the 7 known-slow L0
entries per build (Mem_GoReq or Mem_GoTrap, Inv_F_LsqTrap[0/1],
Inv_F_LsqCause[0/1], Inv_H_AluIss_X[11] in both slots), which time out at
45 min and pass (undetermined at 4) when rerun at 120 min (c2_tx_*,
c2i_tx_*, 1747-4121 s), as for KuduCfg1, so stage 2 is closed for both
builds (2026-12-07); fetch
base 0 cex to depth 6 (C_FetchIss* covered; with E2E_IERR C_FetchErrLo/Hi/Mc
covered at 6/7/6 by a cover-only run). Stage 3 (default build): the
stage3_live_step run passes, 3a has no cex (7 of 31 covers), 3b proves
56 of 58 lemmas (R_TrsvSp by the step run; Live_D_HdMul timed out at 180 min,
bound 78, and is proven in 4895 s when rerun alone with the other proven
lemmas assumed, c2_s3b2, peak 324 GB), so 3b is closed; 3c kills 4/4 mutants
(peak 398 GB). Stage 3 of the default build is closed (2026-12-07); stage 3
with E2E_IERR: step run passes, 3a no cex (7 covers), 3b proves all 58
lemmas (R_TrsvSp by the step run; Live_D_HdMul proved within the 180 min
limit), 3c kills 4/4 mutants (peak 372 GB). KuduCfg2 is closed for stages
1-3, default and E2E_IERR (2026-12-08).

**KuduCfg3 variant (E2E_CFG3).** E2E_CFG3=1 builds kudu_top with KuduCfg3
(6-stage). KuduCfg3 differs from KuduCfg1 only in IrStageBypass = 2'b00: the
IR s0 dual_fifo is instantiated with WrThrough = 0, so rd_valid is
fill_status_q alone (one more cycle from fetch to IR). No harness invariant
names the write-through path, so the KuduCfg1 model (inv.sv, fetch.sv) is
used unchanged; E2E_CFG2 and E2E_CFG3 cannot be combined. It combines with
E2E_IERR. Runs: $E2E_TOOLS/kudu_e2e/cfg3_20261207 (pyslang clean for the
default, E2E_IERR and liveness builds). Stage 1 (default and E2E_IERR): no
cex (bounds min 8, median 9) and covers 48/48; Cov_Irq needs depth 17, so it
is covered by a Cov_Irq-only run with set_max_trace_length 24 (c3_s1irq2,
c3i_s1irq), and the fetch-base C_FetchIss*/C_FetchErr* covers (depth 6-9,
beyond the base run's cap of 5) by cover-only runs to 12 (c3_fcov,
c3i_fcov). Stage 2 (default, 929 properties): base 0 cex to 6, L0/L1/L2 no
cex and every property proven or undetermined at 4; the 7 slow properties
were given 120 min in the first pass and all passed (closed 2026-12-08).
Stage 2 with E2E_IERR and stage 3 are running.

## 5. Stages

| Stage | Scope | Exit criterion |
|---|---|---|
| 0 | toolchain, spec generation, design (this doc) | done when the spec elaborates with kudu_top in JG |
| 1 | bounded per-instruction checks for ALU, branch, jump, CJALR, load/store, CSR, mult/div, single- and dual-issue | (a) every Cov_* cover covered (non-vacuity); (b) no CEX within the exhaustive bound reached by the bounded engines (B/B4/K, default and E2E_ZERO_WAIT environments), with the bound per property recorded; (c) no CEX from a depth-40 bug hunt (engines L/Ht); every CEX explained, real bugs reported. Exhaustive BMC to depth 20-30 is not feasible: the cost grows about 3.5x per cycle (depth 12 in 200 s, 13 in 970 s); deeper guarantees come from stage 2. **Done 2026-11-18** (CEX_TRIAGE.md §1.6): all Cov_* covered; 0 CEX in jobs 047761391/047761525/047761539/047761523; cex-free bound min 8 / median 12 (default env), min 7 / median 11 (zero-wait); 2 harness properties proven unbounded; the L hunt stalled at bound 9. |
| 2 | unbounded: invariants (follower/scoreboard consistency, DTI on RF/CSR caps, memory alt-LSU lemmas), continuity across both slots | all stage-1 properties proven unbounded. **Done 2026-11-24** (§5.1): step-ordered 3-induction plus from-reset base case, under the §4.4 assumptions (incl. Env_DivLemma, Env_MulLemma) |
| 3 | liveness: Kudu keeps making spec steps (no deadlock or livelock) unless asleep in WFI with no interrupt pending; a pending enabled interrupt is taken; WFI wakes (§5.3) | (a) every Live_* bounded-response property proven unbounded (Live_D_* dwell lemmas, Live_StepK, Live_Wake, Live_Irq from reset; Live_D_Shadow and Live_Progress with the stage-2 invariants); (b) every Cov_Live_* cover hit; (c) every deadlock mutant (flow/stage3_live_mut.tcl) killed; bounds recorded. Together with stage 2 this gives the top-level theorem: every Kudu run is an infinite sequence of spec steps (or a WFI wait). **Done 2026-11-28** (3a/3b/3c; open items in §5.3); re-closed 2026-12-06 on the current harness for the default and E2E_IERR builds (round c3) |

### 5.1 Stage 2 method (done 2026-11-24)

Invariants live in check/inv.sv (included by check/top.sv, followed only by
check/fetch.sv, which holds the fetch-data part of group G), grouped:

- A: local RTL state (priv/mpp legal, debug off, LSU/lsu_if FSM, LSU
  error/CSR flags, CSR scope of the LSU request).
- B: harness past_* state legal (past priv/mpp in {M, U}).
- C: follower/scoreboard consistency, and shadow ordering: a trapping or
  shadow sbd entry implies shadow_q, every younger entry is shadow, shadow_q
  comes from cmt_err_q or a non-shadow trapping entry, and ISSUE_SPECIAL
  never coincides with shadow_q.
- D: counts (sbd depth vs lsu_if/lsq; LS entries in the sbd == waw_fifo
  count == LSQ + outstanding response + wb_fifo; wb_fifo room and waw depth
  bounds).
- E: applied-CSR ghost e_cur_*: the spec CSR state Kudu has applied so far,
  updated in program order when Kudu applies a step (CSR instruction at
  csr_chk1_q from its LSQ entry's post-state; serialised non-LS step or trap
  at ISSUE_SPECIAL from s0_post; shadow trap at CMT_FLUSH from the frozen
  past_*). Inv_E_Cur_*: Kudu CSR == e_cur; Inv_E_Eq_*: e_cur == past_* when
  nothing is pending (no shadow, LSQ empty, no CSR op in flight). mshwm
  excluded. (A first single-snapshot "lag" version failed BMC: CSR
  instructions issue from DECODE in either slot, not only at ISSUE_SPECIAL.)
  A sentry CJALR sets/clears mstatus.mie at issue (EX1 is the issue cycle),
  so e_cur follows it immediately and a later non-mstatus CSR apply keeps
  it. Linking invariants: each LSQ entry also records the spec pre-state;
  outside the shadow the entries chain e_cur -> pre(head), post(k-1) =
  pre(k), post(youngest) = past_*, non-CSR entries leave the CSRs
  unchanged. mstatus.mie is left out of the chain except for mstatus/mie
  writes (sysctl.csrw), which are serialised and so the only entry pending.
  Not a bug: an LS trap takes MPIE/MEPCC from the error info captured at
  issue (has_pcc), so a CJALR in its shadow does not corrupt them.
- F: LS follower and LSU consistency: each LSQ entry, the current LSU
  request and the CSR check stages match their recorded spec step
  (Inv_F_Lsq*/Cur*/Chk*/Hold*/Lsif*/Lsu*: request, address, decode,
  privilege, trap and cause), the PCC (Inv_F_Pcc/PccBnd/PccSr) and the
  trap-shadow PC/PCC (Inv_F_ShPc/ShPcc/ShSrc).
- H: GPR refinement and datapath: register file plus in-flight writers
  against past_regs (Inv_H_RegRf/RegPend), the issue-time splits
  (Inv_H_AluIss_C/X, MulIss_C), the data lemmas (AluData0/1, MulEx2Data,
  MulData, LsWbData) and the divider record (Inv_H_DivFol/Busy/Wait/Done).
- Capability well-formedness (WF): inv_cap_ok (tagged caps survive the
  memory encode/decode round trip and are cap_well_formed) on the spec side
  (Inv_B_RegWF/PccWF/CsrWF) and on Kudu storage (Inv_A_RfWF/FwdWF/CsrWF, the
  ALU/mult write-back results and every LS write-back FIFO slot). The spec
  reads its operands from Kudu, so WF must hold on both. Write-back WF
  (AluWbWF0/1, MulWbWF, MulEx2WF) only covers rd != 0: the register file
  has no x0 flops, so a JAL/AUIPCC/CJALR result aimed at x0 is discarded and
  may be malformed. Inv_A_MulEx2WF covers the mult EX2 result (CJALR link or
  CSetBounds), Inv_A_LsuCs1WF the cs1 capability of an LSU CSR request (the
  SCR write data), and f_kreq_we_ok requires it for CSR LSQ entries.
  Inv_A_KPccWF (inv_kpcc_ok) covers Kudu's ex1_pcc_cap_q: E <= 24, perms ==
  expand_perms(cperms), base/top aligned to 2^E, base <= top <= 2^32,
  length <= 2^(E+9), and pcc2sail of it passes inv_cap_ok. ir_pcc_cap_q is
  excluded: it is only a fetch-check prediction and may be stale.
- PCC: the Sail PCC address is not the PC (CJALR keeps cs1's address, a trap
  installs MTCC, MRET MEPCC), so Inv_F_PccBnd decodes bounds at
  past_pcc.address, and Inv_F_ShPcc ties past_pcc to mtvec, address
  included, inside a trap shadow.
- G, fetch data (check/fetch.sv, for Fetch_Iss0/1): ghost fch_rsp_addr /
  fch_in_addr hold the granted address of the response on the bus and in
  the prefetch input register. fetch_fifo64 entry i holds word
  instr_addr_q[31:3] + i; the input register, the due response and the held
  or next request (stored_addr_q / fetch_addr_q) are the following words
  unless discarded by a branch (Inv_G_FInA/FBusA/FHeld/FNext), and the fifo
  has room for all of them (Inv_G_FRoom). Data invariants then carry
  "lane at fch_a == fch_h" through the input register, the fifo entries
  (Inv_G_FQD), the ALT table (a live entry holds the words just below
  nxt_addr, Inv_G_FAltD), the s0 FIFO (raw parcels, Inv_G_FS0D) and
  IR0/IR1 (Inv_G_FIr0D/FIr1D). An IR entry that owns an ALT entry falls
  through to its first word (Inv_G_FS0Alt/FIr0Alt/FIr1Alt), and each ALT
  id has at most one in-flight owner (Inv_G_FAltU), so a restored ALT
  entry lines up with the corrected PC.

Each invariant is first BMC-checked from reset (s2invbmc runs), then
2-induction-checked by a diagnostic sweep: free initial state
(-init_state empty, assume no reset, assume past_valid), every other
property assumed on all cycles, the target assumed only on the first 2
cycles (assume -from_assert p -bound 2) and proven at trace length 3.
"cex 3" means a genuine step failure relative to the others; "undetermined
4" means the step holds. The first sweep (pass 1) did not assume the target
on earlier cycles and so was not induction; its results are void.
Mutual same-cycle assumption is circular, so the sweep is diagnostic only;
the final proof is a monolithic/step-ordered prove with all invariants as
asserts.

Stage-2 status (2026-11-24): the induction step and base case hold for all
825 properties.
- Step-ordered (levelled) proof, round 7 (kudu_e2e/s2fin7[0-3]_20261124_054458,
  s2r7l1, s2r7l2), sound by induction on (time, level):
  - L0: 814 properties, each proven with every property assumed on the first
    2 cycles.
  - L1: AluData0/1 and MulEx2Data, with the issue-time splits AluIss_C/X and
    MulIss_C assumed on all cycles.
  - L2: Cmt_Wr[0/1] and Reg_Cont*, with the L0 helpers, L1, MulData and
    LsWbData assumed on all cycles.
  - Results: 0 cex. L0 properties that timed out at 15 min were rerun at
    40 min (retries A-D) and pass.
  - MulIss_C[1-4] pass only with Env_MulLemma (§4.4). Every other property
    was proven without that assumption, so its result also holds with it.
- Base case: from-reset BMC (s2bmc31/32/33).
  - Every helper lemma and issue split is cex-free to depth 7-16, above the
    induction depth of 3.
  - s2bmc33 adds covers for Env_MulLemma firing and for MULHSU/MULHU
    retiring, all reached at depth 7.
- Special_Post/State_Mshwm step-pass (group M), so the earlier mshwm
  deviation note is closed (CEX_TRIAGE §4.12).
- Mutation testing done (§5.2). Stage 3: §5.3.
- Fetch consistency (2026-11-25, §4.4): Fetch_Iss0/1 and the 38 group-G
  fetch invariants (incl. helpers Inv_G_FRoom, Inv_G_FAltU) step-pass in
  the same L0 form (runs fchstp1-3); from-reset BMC finds no cex to depth
  10-11 (fchbmc1/2); all C_FetchIss* covers hit at depth 5-6. Env_FetchMem
  only constrains instruction-fetch data, so earlier results stand.

### 5.2 Mutation testing (2026-11-25)

Eight one-line RTL mutants (fv2/mut/batch1/m*/mut.diff; rerun any mutant
with fv2/mut/run_mutant.sh, see fv2/mut/README.md) were run through
the harness unchanged. A mutant counts as caught when any property the
stage-2 proof relies on gets a counterexample.

- Pass 1, fv2/mut/tcl/bmc12.tcl: from-reset BMC of the 95 non-Inv asserts, trace length
  12, 20 min per mutant. In that time the BMC reaches only depth 8-9 (the
  first retirement needs depth 6-7), so it sees one or two instructions.
- Pass 2, fv2/mut/tcl/step12.tcl (E2E_MUT_TAG=step|step3|step4): the stage-2 induction step (§5.1, L0 form: free
  state, every property assumed for 2 cycles, checked at length 3) on the
  properties relevant to each BMC escapee. Every property that fails there
  step-passes on the real RTL in round 7, so the failure is due to the
  mutant.

| Mutant | Bug | Caught by |
|---|---|---|
| m1_blt | BLT compares unsigned | BMC: PC_Cont0/1 (depth 6-7) |
| m2_sra | SRA shifts logically | BMC: Reg_Cont0/1_Rs1/Rs2, Cmt_Wr |
| m3_mulhsu | MULHSU decoded signed x signed | Step: MulIss_C[3], MulEx2Data |
| m4_lbext | LB zero-extends | BMC: Cmt_Wr[0] (depth 7) |
| m5_ldperm | load-permission fault removed (pmode RV32 loads) | Step: Cmt_Trap[0/1], Mem_GoTrap, Inv_F_LsqTrap/Cause, Inv_F_CurTrap/Cause, Inv_F_RespTrap |
| m6_mret | MRET sets mie = 1 instead of mpie | Step: Special_Post_Mstatus |
| m7_fwd | forwarding match for operand 1 forced off | BMC: Reg_Cont0/1_Rs1/Rs2 (depth 6) |
| m8_candperm | CAndPerm keeps cs1 perms | BMC: Reg_Cont0/1_Rs1/Rs2 (depth 7) |

- m3 is caught both with the real multiplier and with the s2mull recipe
  (stopat on the product, Env_MulLemma). MUL, MULH and MULHU still
  step-pass. Env_MulLemma does not mask the mutant: its RTL half constrains
  the result by the latched signed mode, and the mutated mode no longer
  matches the instruction.
- Env_MulLemma/Env_DivLemma would mask a bug inside the multiplier or
  divider datapath itself. Those blocks are covered by the block-level
  LEC/Jasper proof (multiplier) and the divfv Jasper + z3 proof (divider)
  instead (§4.4).
- CSR_Post_* do not see m6: they check CSR instructions only. MRET's mstatus
  update is checked at the serialised point (Special_Post_*).

Batch 2 (CHERI checks, decoder, LSU byte enables, interrupts; fv2/mut/batch2), same method;
8 of 8 caught. Every step counterexample is on a property that step-passes on
the unmutated RTL (round 7).

| Mutant | Bug | Caught by |
|---|---|---|
| n1_basebound | cheri_pkg base violation uses <= instead of < | Step: Cmt_Trap[0/1], Inv_F_LsqTrap[0], Inv_F_CurTrap, Inv_F_RespTrap |
| n2_csealse | CSeal ignores cs2's SE permission | Step: AluIss_X[4] (CSeal), both pipes |
| n3_cunsealgl | CUnseal GL taken from cs1 only | BMC: Reg_Cont0/1_Rs1/Rs2, Cmt_Wr (depth 7) |
| n4_jalsentry | JAL link sentry IE/ID seal types swapped | BMC: Reg_Cont0/1_Rs1/Rs2, Cmt_Wr (depth 6-7) |
| n5_csrai | C.SRAI decoded as C.SRLI | BMC: Reg_Cont0/1_Rs1/Rs2, Cmt_Wr (depth 7) |
| n6_shbe | SH at offset 2 uses byte enables 0011 | Step: Mem_StoreBe, Mem_StoreData |
| n7_irqmie | interrupts taken regardless of mstatus.MIE | Step: Special_TrapIrq, Exc_HandlerPC |
| n8_irqprio | external interrupt loses priority to software | Step: Special_Post_Mcause |

Fetch mutant (2026-11-25, after the §4.4 fetch fix;
fv2/mut/fetch/f1_lane, template fetch_bmc). Before the fix this mutant could not
have been caught: Sail decoded whatever bits Kudu issued.

| Mutant | Bug | Caught by |
|---|---|---|
| f1_lane | fetch_fifo64 slot 1, pc[2:1] == 1, 32-bit insn takes rdata128[95:64] instead of [79:48] | BMC: Fetch_Iss1 (depth 7), Fetch_Iss0 (8), Inv_G_FS0D[0] (7) |

Batch 3 (2026-11-29, fv2/mut/batch3; templates actdorm, bmc2, deep; k013 rerun with E2E_IERR=1): the RTL fixes of
five real Kudu bugs reversed in RTL copies. Each mutant also has an
activation cover Act_<name> (the mutated logic produces a different value)
and its negation Dorm_<name>; a mutant whose Dorm_ step-passes cannot be
caught under the current assumptions, which the table records as dormant.
Pass 2 here also used a deep step (k = 8, every property assumed for 8
cycles), since some effects show only at the trap or commit several cycles
later.

| Mutant | Bug | Result |
|---|---|---|
| k001_mtvecrmw | KUDU-001: mtvec CSRS/CSRC write uses the raw operand instead of the set/clear result | Dormant: mtvec CSR accesses are out of scope (§4.4, §1.1); Act_ not reachable |
| k013_fetcherr | KUDU-013: fetch_fifo64 error flags for a first- or second-word bus error lost | Dormant under Env_NoInstrErr (Act_ not reachable). Caught under E2E_IERR: from-reset BMC Fetch_Iss1 (6 cycles); step Special_Post_Mtval |
| k015_capmtval | KUDU-015: LSU mtval for a capability/AMO fault is addr_last_q instead of the request address | Step: Inv_F_LsuCause (misaligned access, mcause 4, mtval 0x52 = addr_last_q instead of the request address); from-reset BMC (depth limit) found no cex: the misaligned-access path is deeper than the bound |
| k034_umodepriv | KUDU-034: U-mode MRET/WFI no longer trap (ir0_mode_err keeps only DRET) | Deep step: Special_Post_Mcause (U-mode MRET, Kudu mcause 0x1c vs spec 0x2); from-reset BMC: Special_TrapSysctl (12 cycles), Special_Post_Mcause (13) |
| k039_jalrodd | KUDU-039: JALR target bit 0 not cleared | Step: Inv_G_EvenNxt, Inv_G_NxtPc, Inv_G_PcNoneFt |

k001 is the only mutant still dormant; it marks a scope limit (CSR whitelist), not a missing check (§6.1).

Batch 4 (2026-11-30, fv2/mut/batch4, with orig/ the unmutated baseline; templates actdorm, derr_bmc, derr_focus, derr_from, rvk_bmc, rvk_from): four more reversed Kudu fixes, each of
which needs an event the default environment excludes. They were run three
ways: as-is (default build, BMC + step), under E2E_DERR or E2E_REVOKE
(§4.4), and as a deep hunt. From-reset BMC on this harness reaches only
about 10-13 cycles in an hour, and these bugs need a bus error or a
revocation plus a trap or commit, 12-17 cycles. The deep hunt therefore
first covers Act_<name> (or a sharper hazard cover) and then runs
`prove -from <cover>` on the mutant's relevant properties, so the search
starts at the end of the cover's witness (found traces include that
prefix). The same `prove -from` is run on the unmutated RTL as a baseline;
a mutant counts as caught only when the baseline finds no cex.

| Mutant | Bug | As-is | Caught by (deep hunt) | Baseline (unmutated, same prefix) |
|---|---|---|---|---|
| k002_storecause | KUDU-002: store data-bus error reported as load access fault (mcause 5 instead of 7) | Dormant: Act_ unreachable under Env_NoDataErr | E2E_DERR: Special_Post_Mcause (12 cycles), Special_State_Mcause (16) | NCEX 0 in 45 min |
| k008_amocause | KUDU-008: AMO read bus error gets the load cause instead of store/AMO | Dormant: Act_ unreachable | E2E_DERR: Special_Post_Mcause (13), Special_State_Mcause (17) | NCEX 0 in 47 min |
| k051_lrschz | KUDU-051: LR/SC/AMO not stalled on a pending revocation tag clear (OPCODE_AMO dropped from rs_cheri) | see note | E2E_REVOKE, from a revoked-CLC hazard cover: Reg_Cont0/1_Rs1/Rs2 (17 cycles; SC.W issued while the CLC's tag clear is pending) | NCEX 0 in 45 min (mutant: first cex at 11 min) |
| k052_mismtval | KUDU-052 analogue (pre-a6e599e): when a misaligned access's second half is granted with the first word's response, addr_last latches the first word's address, so a second-word bus error reports the wrong mtval | Not caught: Act_ covered at 7 cycles, but BMC (NCEX 0) and the partial step run (job timed out; no cex) find nothing; the wrong address is harmless unless the second word errs | E2E_DERR: Special_Post_Mtval (11 cycles), Special_State_Mtval | NCEX 0 in 44 min (mutant: first cex in 11 s) |

- k051 as-is (default build, run_mutant.sh with E2E_MUT_DORM_FIRST=1): BMC NCEX 0 (Act_ covered
  at 5 cycles); step: Dorm_ cex plus 15 other step cex at length 3 (Cmt_Wr[0/1],
  Mem_GoReq/GoSplit/Kind/IsCap/Idx/Addr/StoreBe/StoreData/CapStore*), the
  rest step-pass. Without E2E_REVOKE tsmap_rdata_i = 0 and no tag is ever
  cleared, so the missing stall is architecturally harmless; the step cex
  are states the unmutated core never reaches (an AMO issued while a CLC
  destination is still reserved), which the invariants exclude via the
  stall. The induction no longer closes, so the flow would not certify the
  mutant, but there is no concrete failing trace: counted as not caught
  as-is.
- All four are caught only by bounded search from a covered prefix. The
  stage-2 invariants are not extended to DERR/REVOKE, so no step proof
  exists under these models (§6.1).

### 5.3 Stage 3 method (liveness)

Stage 2 is a safety result: every step Kudu makes is a spec step. A core
that hangs passes it vacuously. Stage 3 shows that Kudu keeps stepping.

**Fairness is already in the environment** (§4.4): fetch requests are
granted within 4 cycles, data requests within 2, each grant gets one
response in the next cycle, interrupt lines stay up until taken, and there
is no debug and no bus error (with E2E_IERR, instruction-bus errors are
allowed; see the round c3 status below). So every liveness property can be stated as
bounded response ("within B cycles"), i.e. as a safety property over a
saturating harness counter, and proven with the stage-1/2 machinery. The
unbounded forms (s_eventually, +define+E2E_LIVE_NATIVE) are kept for
Jasper's liveness engines and for the mutants.

**Bounded response implies s_eventually.** Live_<name> proven for unbounded
time means that on every reachable trace DONE (or the end of WAIT) comes
within B cycles, which is strictly stronger than s_eventually. That the
native forms stay undetermined (Jasper's liveness engines make no progress
on this cone: Live_EvProgress reaches bound 1 in an hour) does not weaken
the result; they are only a cross-check. The argument rests on:

- the counters: each saturates and is wider than its bound (LV_DWELLW 16
  bits for the global lemmas, B <= 14900), so a count cannot wrap past B;
- the environment assumptions of §4.4 (bounded bus latency, interrupt lines
  held until taken): liveness holds only under them, which is why review 1
  gap 6 (below) drops Env_IrqHeld;
- non-vacuity: the assumptions must not cut off the traces on which the
  design would hang. The Cov_Live_* covers and the deadlock mutants (3c),
  each killed by its bounded lemma, check this.

check/live.sv (included by top.sv only with +define+E2E_LIVE). LV_DWELL
counts consecutive cycles in which WAIT holds and DONE has not happened,
asserts Live_<name>: count < B, and covers count == B/2 (Cov_Live_<name>):

| Property | WAIT | DONE | B |
|---|---|---|---|
| Live_Progress | not (SLEEP and no interrupt pending) | non-shadow spec step (s0_upd or s1_upd) | 14900 (LV_B_PROG) |
| Live_StepK | same | any issue (s0_step or s1_step); Kudu-only cone | 14000 (LV_B_STEP) |
| Live_D_Shadow | shadow_q (trap taken, squashed instructions in flight) | cmt_flush | 800 |
| Live_Irq | issuer handle_irq (pending and enabled) | s0_irq | 14100 (LV_B_IRQ) |
| Live_Wake | SLEEP and irq_pending implies not SLEEP next cycle | | 1 |
| Live_D_Boot/Flush/Special | RESET/BOOT_SET, CMT_FLUSH, ISSUE_SPECIAL | | 3 / 2 / 2 |
| Live_D_Trvk | WAIT_TRVK | | 8 |
| Live_D_TrvkO | trvk_outstanding (high through back-to-back CLCs) | a lookup leaves stage 2 (clc_valid_q[2]) | 4 |
| Live_D_Cmt0, D_Final | WAIT_CMT0, WAIT_FINAL (scoreboard drain) | | 800 |
| Live_D_Cmt0E, D_FinalE | the same with an empty scoreboard (only trvk lookups left) | | 8 |
| Live_D_WCmplx, D_Cpx | WAIT_CMPLX; cmplx_unit busy | ; cmplx_instr_done | 32 |
| Live_D_Fetch | DECODE, no ir0 | | 16 |
| Live_D_Issue | DECODE with ir0 (hazard / full scoreboard) | a step, handle_special or cmt_err | 800 |
| Live_D_IssueE | the same with an empty scoreboard | the same | 16 |
| Live_D_SbdHd | scoreboard head valid | head dequeued or flush | 96 |
| Live_D_HdA0, D_HdA1, D_HdLs, D_HdMul | split of D_SbdHd for induction: head valid, its pl bit (alu0, alu1, ls, mult) set, no latched commit error | head dequeued or flush | 16, 16, 48, 48 |
| Live_D_CmtErr | latched commit error (cmt_err_q) | flush | 16 |
| Live_D_Lsq | follower LSQ not empty | lsq_go, a commit or a flush (the head can wait behind a divide at the scoreboard head) | 100 |
| Live_D_Lsu | LSU outstanding_resp_q | lsu_resp_valid | 12 |
| Live_D_Div | divider not idle | MD_FINISH (about 37 cycles worst case) | 40 |

The 800 bounds and the global ones use wider counters (LV_DWELLW: 10 and
16 bits). Stage 3a ran with +define+LV_B_*=160; the defaults above follow
from the ranking lemmas below.

**Helper lemmas (Live_R_*).** Most dwell lemmas are not inductive on their
own. They are proven from relational lemmas over the dwell counters and
design state:

| Lemma(s) | Statement |
|---|---|
| R_HdPl, R_HdA0/A1/Ls/Mul, R_HdErr, R_HdMulDiv | the head has one pipeline bit; D_SbdHd's count equals the per-pipeline count (or D_CmtErr + 48 for an erroring head) |
| R_LsqHd | D_Lsq <= D_SbdHd + 2 (every LSQ entry has a scoreboard entry) |
| R_SbdN | scoreboard count n <= 8, head valid iff n != 0 |
| R_Cmt0Rk/Tl, R_FinalRk/Tl, R_IssRk/Tl | ranking of the drain: count <= D_SbdHd + 96 * (8 - n) while n != 0, <= 769 + D_*E once empty |
| R_ShRk/Tl | the same for the trap shadow over the non-shadow entries, then D_CmtErr |
| R_IssWr, R_IssTr, R_IssRdy | with an empty scoreboard every write reservation is held by an in-flight writer that still owns its WAW token (lv_tok: wb_fwd_valid_q, the waw_fifo bit, or the mult ex2_fwd_ok), and every tag-revocation reservation of x_i by an in-flight capability load to x_i (LSQ, LSU or wb_fifo; lv_clcw) or the trvk stage; a shadow or erroring entry or a flush also counts. All pipelines are ready (for D_IssueE). R_IssWr/R_IssTr were found as 2-induction steps (step template: every proven assert assumed for 2 cycles) and then proven from reset. On the c3 harness R_IssTr no longer converges from reset; it closes by 2-induction (flow/stage3_live_step.tcl) together with R_TrsvTs (a held reservation implies cheri_tsafe_en: a free state without it never runs the clearing revocation lookup) and R_TrsvSp (no reservation in ISSUE_SPECIAL, WAIT_FINAL, WAIT_CMPLX or SLEEP: tsafe_en changes only by a special-path CSR write, which starts after the scoreboard and the trvk pipeline drained) |
| R_StepFl, R_StepNl, R_StepPh, R_StepP | issuer phase ranking between steps: after a flush or a non-step special case the issuer moves only forward through a fixed table of at most 16 phases |
| R_StepRk | StepK <= current phase dwell + 801 * phases so far (each phase < 800) |
| R_IrqStep, R_ProgSh, R_ProgSt | Irq <= StepK + 2; Progress <= D_Shadow + 1 in a trap shadow, <= StepK + 802 outside it |

The only exempt state is WFI asleep with no interrupt pending
(cs_registers irq_pending); Live_Wake shows that it ends as soon as one is
pending, and Live_Irq that it is then taken (unless an instruction ahead of
it clears mstatus.MIE, which drops handle_irq and resets the count).

Plan:

- 3a, flow/stage3_live_bmc.tcl: from-reset BMC (depth 24) of all Live_*
  and Cov_Live_* (early hangs; reachability witnesses for the bounds). Set
  the bounds from these and from the structural worst case above; never
  weaken a WAIT or DONE to make a bound hold.
- 3b, flow/stage3_live_prove.tcl: unbounded proof from reset, one lemma at
  a time in dependency order (units, issuer states, global), each proven
  lemma assumed for the next. All Inv_*/Mem_* invariants (proven in the
  current stage-2 round) are assumed too (helperRe): without them the
  lemmas fail induction from unreachable states, even with every other
  Live_ lemma assumed (D_Cpx and D_WCmplx were undetermined with no or only
  Kudu-local helpers and proven with all of them, in 17-45 minutes). This
  pulls the spec into the cone and needs about 110 GB. If a lemma still
  does not converge, add a finer dwell lemma (e.g. D_SbdHd is split by the
  head's pipeline: D_HdA0/A1/Ls/Mul, D_CmtErr) or a Live_R_* relational or
  ranking lemma (table above); Live_Progress then follows from Live_StepK
  and Live_D_Shadow (after the flush every step is non-shadow). The order
  list in the template is the assume-guarantee order (each lemma was proven
  assuming only those before it); all 58 Live_* lemmas are proven.
- 3b step, flow/stage3_live_step.tcl: the lemmas listed in stepLemmas of
  stage3_live_prove.tcl (R_TrsvSp, R_IssTr) close by 2-induction instead:
  free initial state, every assertion assumed for 2 cycles, each of
  R_TrsvTs, R_TrsvSp and R_IssTr checked at cycle 3 (undetermined at bound
  4 = pass). stage3_live_prove.tcl then needs only their base case: it
  gives them 30 minutes and assumes them (logged STEPBASE) when they are
  undetermined at bound >= 3 from reset. This is sound only together with
  a passing step run on the same build.
- 3c, flow/stage3_live_mut.tcl: deadlock mutants (TrvkStuck, CmplxNoDone,
  LsuNoResp, NoWake), each a stopat plus an assumption; each must be killed
  by its listed bounded Live_* properties (the native s_eventually forms
  ran too, but stayed undetermined at bound 1 in every mutant).
- Review 1 gap 6 (fv_review_1.md): also run 3a/3b without Env_IrqHeld for
  Live_Wake/Live_Irq (a line that drops before it is taken), and derive the
  spec mip from the irq_* inputs rather than from Kudu.

Status (2026-12-06, round c3, current harness; runs in
$E2E_TOOLS/kudu_e2e/c3_20261204_1520{d,i}_*, d = default build, i =
E2E_IERR):

- Stage 2 prerequisite (default build): L0 (34 + 38 proven, 400 + 395
  step-pass), L1 (2 + 54), L2 (6 step-pass) and base (96 proven, 4
  covered, 0 cex) all clean, so the default build is re-closed on the
  current harness (with E2E_IERR it was closed 2026-12-02).
- 3a: no cex in either build (8 of the 31 Cov_Live_* covers hit in
  default, 6 with E2E_IERR).
- 3c: 4/4 killed in both builds. Default: CmplxNoDone via D_WCmplx @41
  at 14468 s, close to the 240 min limit. E2E_IERR: TrvkStuck, LsuNoResp
  and NoWake in the main run; CmplxNoDone undetermined at depth 41 after
  240 min there, killed by the rerun i_s3c_cpx2 (D_WCmplx only, 600 min:
  cex length 41 at 3517 s, peak 264 GB, so request -m 280).
- 3b: closed in both builds. Proven in order (resumed with the earlier
  proven lemmas assumed, which is sound on the same build): default 49/56,
  E2E_IERR 47/56 at first. Live_D_HdMul needs 2451-4202 s (hence the
  180 min limit). Live_R_IssTr stayed undetermined (depth 77, 180 min)
  even with R_StepFl/R_StepNl assumed, leaving D_IssueE, D_Issue,
  R_StepRk, StepK, Irq and Progress open by cascade. Its 2-induction step
  ({d,i}_s3tr) failed at length 3 from a free state with cheri_tsafe_en =
  0 and a reservation held; with the helpers now in live.sv as
  Live_R_TrsvTs and Live_R_TrsvSp ({d,i}_s3tr2) all three pass the step
  (undetermined at bound 4). Base case from reset ({d,i}_s3xb): R_TrsvTs
  proven, R_TrsvSp undetermined at bound 18 (>= 3 needed), R_IssTr at 77.
  Assuming R_IssTr, the rest ({d,i}_s3res) are all proven (D_IssueE
  251/517 s, Progress 126/117 s). The c3 runs had the two helpers as Tcl
  assertions (X_TrsvTs, X_SpecTrsv); flow/stage3_live_step.tcl and the
  stepLemmas list in stage3_live_prove.tcl now reproduce this method.

Earlier status (2026-11-28, 11-28 harness):

- 3a done: 20/20 Live_* with no cex to depth 24 (s3bmc_20261127_162144),
  after the D_TrvkO fix; 10 of 23 covers hit (most B/2 targets lie beyond
  depth 24).
- 3b done: all 56 Live_* lemmas proven for unbounded time from reset, in
  the order of flow/stage3_live_prove.tcl (last: R_IssWr 1208 s, R_IssTr
  187 s, then D_IssueE 500 s and D_Issue 114 s re-proven assuming them;
  s3base_Iss_20261128_192051). Fixed counterexamples: CEX_TRIAGE.md §5.
- 3c done on the lemmas of 2026-11-27: TrvkStuck (D_Trvk @17), LsuNoResp
  (D_Lsu @18), NoWake (Wake @14), CmplxNoDone (D_WCmplx @41) all killed.

Open:

- reach the missing Cov_Live_* covers (round c3: 23 of 31 in the default
  build, 25 with E2E_IERR; deeper BMC or a cover-only run with raised
  bounds) as vacuity evidence for each bound;
- review 1 gap 6 (no Env_IrqHeld, spec mip from the irq_* inputs);
- write up the end-to-end argument: stage 2 (every Kudu step is a spec
  step) plus stage 3 (a non-shadow spec step within LV_B_PROG cycles unless
  asleep with nothing pending) gives observational equivalence with the
  Sail model under the §4.4 environment.

Known risk: if cmplx_unit's result ever arrived with lspl_rdy low in
WAIT_CMPLX, the committer would pop it and cmplx_unit would hang
(Inv_A_CpxCmt rules this out in stage 2; Live_D_Cpx checks it directly).

## 6. Soundness checklist

- Every env assumption above is listed with its justification; vacuity
  checked with covers for every check (each instruction class retires).
- Free (undriven) spec inputs are only for registers the instruction does
  not read.
- Exclusions (debug, dcache, mtvec/mepc CSR accesses; full list in §6.1) are explicit assumes, not
  silent cut points.
- Spec strengthening (Kudu clearing more tags than Sail, e.g. load filter)
  is documented per case; with revocation off the tag comparison is exact
  (review 1 gap 4).
- Bus outputs (review 1 gap 7, check/checks.sv): untagged capability stores
  write the spec's 64 bits (Mem_CapStoreBits), capability stores enable all
  bytes (Mem_CapStoreBe), data_amo_flag_o matches the access kind
  (Mem_AmoFlag; was Out_NoAmoFlag before A was in scope), and an
  ungranted request is held unchanged (Bus_InstrReqHold, Bus_DataReqHold).
  cheri_fatal_err_o is checked against the spec's mtcc_unrecoverable
  (Out_FatalErr0/1, Cov_FatalErr): when the spec takes a fetch exception
  with an unusable MTCC, Kudu enters the trap and raises the flag. Kudu also
  flags other traps with a bad MTCC (it is informational), and the
  addr <= top < addr + 2 corner is waived (Kudu checks addr <= top only).
  Not checked: the revocation-map (tsmap) port, which needs a revocation
  model.
- Instruction bits: Sail decodes Kudu's issued bits, so they must be tied
  to memory separately. Fetch_Iss0/1 (check/fetch.sv) prove that they are
  the bus data at the PC, assuming memory is constant while it is fetched
  (§4.4). Before 2026-11-25 this link was missing.
- Arithmetic lemmas (Env_DivLemma, Env_MulLemma) assume only identities
  proven outside the harness (§4.4). The RTL halves of both are proven
  formally; Sail's divide half is by inspection. Their base case is
  BMC-checked from reset with the real RTL (no cut points), with covers
  showing that each lemma fires.

### 6.1 Limitations (what the proof does not establish)

The stage 1-3 results are theorems about kudu_top under the assumptions
below. A bug that can only show outside them is not covered (mutation batch
3: k001 and k013 were dormant for exactly this reason; batch 4: k002,
k008 and k052 need a data-bus error and k051 a revocation, §5.2). Each row
names the assume or harness choice; §4.4 gives the justification.

Configuration and scope:

| Limitation | Assumption / where | Consequence | Status |
|---|---|---|---|
| CHERIoT mode only | Env_Pmode (top.sv) | a CHERIoTEn = 1 core run with cheri_pmode_i = 0 is not verified; the CHERIoTEn = 0 build is verified separately against the plain RV32 spec (E2E_RV32, §4.4 "RV32 variant") | partly closed 2026-12-04 (CHERIoTEn = 0 build) |
| One configuration | KuduCfg1 with DCacheEn = 0, UseDWMult = 0 (top.sv) | KuduCfg1x, the dcache and the DesignWare multiplier are not verified end to end; KuduCfg2 is closed and KuduCfg3 is in progress (E2E_CFG2/E2E_CFG3, rows below) | open; dcache verified separately by decision 2026-12-02 (dcache/README.md, §4.4), its forwarding consumers and Env_* assumptions remain open (review 1 gap 5) |
| No debug | Env_NoDebugReq; Scope_NoBrkpt | debug mode, dret, dcsr/dpc, triggers not verified | by decision 2026-11-18 |
| CSR scope | Env_InsnScope (insn_in_scope) | mtvec/mepc accesses (a known Kudu/Sail divergence), mip, mstatush, counters (KUDU-019 sits here), trigger/debug/PMP CSRs, cpuctrl, and the unknown-CSR trap are not verified; the spec gets mcycle = 0, mcounteren = 0 | open |
| Wrong-path pruning | Env_InsnScope applies to every valid IR entry, including entries later flushed | wrong-path side effects of an out-of-scope CSR instruction are not explored | open (review 2 gap 5) |
| No PC wrap | Env_NoPcWrap | an instruction ending at 2^32 is not verified (the spec is undefined there) | spec limit |
| Self-modifying code | fetch.sv memory model (memory constant while fetched) | stores to code, FENCE.I and external code writes are not verified | open |
| Lossy MEPCC read | Env_NoDivGRd0/1 (spec_instance.sv) | CSpecialRW reads of an MEPCC built from a malformed PCC are not compared (Kudu divergence G, §1.1) | accepted divergence |
| Spec deviations | §1.1 | where the spec was changed to follow Kudu, Kudu is checked against the changed spec | documented per item |

Environment:

| Limitation | Assumption / where | Consequence | Status |
|---|---|---|---|
| Bus timing | Env_*GntReq/GntWithin/Rsp (top.sv), bounds E2E_*GNT_MAX/E2E_*RSP_MAX | each proof covers one fixed set of bounds; grant delay is 0-3 (fetch) and 0-1 (data, default) and the response comes 1..*RSP_MAX cycles after the grant. Stage 2 is closed at RSP=1 and 2 and at DGNT_MAX=2; stage 3 has been run only at the defaults; longer delays are unexplored | partly closed (review 1 gap 2) |
| No data-bus errors | Env_NoDataErr (default build) | load/store/AMO bus access faults are not verified by stages 1-3 | E2E_DERR model (§4.4), bounded checking only |
| No instruction-bus errors | Env_NoInstrErr | fetch access faults not verified by the default build | removed by E2E_IERR (§4.4): stages 1 and 2 closed 2026-12-02, stage 3 closed 2026-12-06 (round c3, §5.3) |
| Deterministic fetch errors | fch_e frozen per word (fetch.sv, E2E_IERR) | a transient error (fails once, then succeeds) is not explored | open |
| Capability second-word bus error | Env_DerrCapRd/Wr (checks.sv, E2E_DERR) | a bus error that the spec would attribute to the upper word of a CLC/CSC is not explored (Kudu makes one 65-bit transaction) | by design |
| No revocation | Env_NoRevoke (default build) | the load filter / tsmap port and revocation tag clearing are not verified by stages 1-3 | E2E_REVOKE model (§4.4), bounded checking only |
| One revoked granule | Env_RvkRigid (top.sv, E2E_REVOKE) | at most one heap granule is revoked, fixed for the whole trace; revocation changing while code runs, several revoked granules and the other bits of a tsmap word are not explored | open |
| Interrupt lines held | Env_IrqHeld | a line that drops before it is taken is not explored; stage 3 liveness depends on it | open (review 1 gap 6) |
| mip from Kudu | abs.sv dut_mip | irq_*_i to mip wiring not checked | open (review 2 gap 7) |
| No memory model | Mem_Rdata*, Mem_ScFail (checks.sv) | load data are free and tied to the spec's read; store-to-load data flow is not checked end to end (sound only while there is no store forwarding and no dcache) | open (review 1 gap 5) |
| Well-formed capabilities in memory | Mem_RdataCapWF, Mem_RdataCapWFAny, Mem_SpecRdCapWF0/1 | Kudu and Sail behaviour on malformed tagged encodings is not compared | justified, not proven by a memory invariant |
| Failing SC data | Atomics (§4.4) | write data and byte enables of a failing SC.W are not checked | by design (memory drops it) |

Lemmas and proof method:

| Limitation | Where | Consequence | Status |
|---|---|---|---|
| Divider datapath | Env_DivLemma | inside the e2e harness the divider result is assumed; covered instead by the divfv Jasper proof and z3 (RTL half) and by inspection (Sail half) | Sail half by inspection |
| Multiplier datapath | Env_MulLemma | the same, covered by LEC, mulpipe and mulnarrow | proven outside the harness |
| Formal-only RTL | +define+KUDU_FORMAL_RTL (regfile read mux) | the proven regfile read path is not the synthesised one (trivially equivalent) | SEC not run (review 1 gap 11) |
| Bound-2 induction | stage-2 L0 step: every property assumed with assume -from_assert -bound 2 | for properties with \|=>, $past or $stable (Bus_*ReqHold, Harness_PastValidSoon, some Inv_E_*), the soundness of the step relies on the JasperGold semantics of -bound (no failure within the bound), as documented; this has not been confirmed with a targeted mutant | open (review 2 gap 4) |
| Reset values | PC_Boot only; the first pre-state is copied from Kudu | Kudu's reset values of the root capabilities and CSRs are not compared with Sail's | open (review 2 gap 2) |
| Shadow writes | cmt_chk excludes shadow entries | a trap-shadow register or CSR write is caught only indirectly (later Reg_Cont) | open (review 2 gap 3) |
| DUT-sourced constants | misa, vendor/arch/impl IDs from Kudu / csr_pkg | not independently checked | open (review 1 gap 10) |
| Liveness bounds | stage 3 Live_* bounded-response form | proven bounds (up to 14900 cycles) are only upper bounds; 23 of the 31 Cov_Live_* covers are not yet hit (default build, round c3; 25 with E2E_IERR), and the native s_eventually forms stay undetermined (§5.3) | open items in §5.3 |
| E2E_IERR | stage 3 | stages 1 and 2 are closed with it (2026-12-02: s1a/s1c, rounds ck1, ck2, dg2); stage 3 with it is closed (round c3, 2026-12-06: 3a clean, 3b all lemmas, 3c 4/4), as for the default build, which also re-closed stage 2 on the current harness. Live_R_IssTr and Live_R_TrsvSp rest on a 2-induction step plus a bounded base case (§5.3) | closed 2026-12-06 |
| KuduCfg2 | E2E_CFG2 (stages 1-3 closed, default and E2E_IERR) | the second pipeline configuration (IR stage is a 2-entry stage_fifo, compressed decoding in IF, BTB/JTB prediction, no ALT, RdataBypass) has its own front-end invariants (inv.sv, fetch.sv under E2E_CFG2); stage 1 is clean (default and E2E_IERR, covers 48/48); stage 2 (default and E2E_IERR): base 0 cex to 6, every step property passes or is proven except the 7 known-slow L0 entries (Mem_GoReq/GoTrap, Inv_F_LsqTrap, Inv_F_LsqCause, Inv_H_AluIss_X[11]), which timed out at bound 3 and pass in 120 min reruns (stage 2 closed 2026-12-07); stage 3 default: step and 3a clean (7 covers), 3b closed (Live_D_HdMul by a resume run), 3c 4/4 killed, so stage 3 of the default build is closed 2026-12-07; stage 3 with E2E_IERR: step, 3a clean, 3b all lemmas, 3c 4/4 killed | closed 2026-12-08 (same residual limits as KuduCfg1: DERR/REVOKE bounded only, default bus timing for stage 3) |
| KuduCfg3 | E2E_CFG3 (not yet closed) | the 6-stage configuration (KuduCfg1 with IrStageBypass = 00, no s0 write-through) reuses the KuduCfg1 model; stage 1 clean (default and E2E_IERR, covers 48/48 with deeper cover-only runs for Cov_Irq and the fetch covers); stage 2 default closed; stage 2 with E2E_IERR and stage 3 running | in progress 2026-12-08 |
| E2E_DERR, E2E_REVOKE | bounded only | from-reset BMC (about 10-13 cycles) plus deep hunts from covered prefixes (§5.2 batch 4); the Inv_* invariants are not extended, so there is no induction (stage 2) or liveness (stage 3) proof under these models, and a bug deeper than the hunt is missed | open, deferred 2026-12-06. Closing needs invariants for error-carrying LSQ/follower entries in place of Inv_F_LsqNoBerr/Inv_F_NoBerr (DERR) and for pending tag clears in place of Inv_F_NoRvk (REVOKE); estimated 4-7 days wall for DERR alone, 1-2 weeks for both (licence-bound) |

## 7. Layout

| Path | Contents |
|---|---|
| fv2/README.md | this document |
| fv2/CEX_TRIAGE.md | every counterexample found and how it was resolved |
| fv2/fv_review_*.md | external reviews of the proof and their action items |
| fv2/check/ | harness: top wrapper, abstraction, follower, checks; inv.sv holds the stage-2 invariants; fetch.sv is the instruction-fetch consistency check (§4.4); live.sv the stage-3 liveness properties (only with +define+E2E_LIVE, §5.3) |
| fv2/spec/ | spec_api wrapper adapted from Ibex, native-function stubs, CHERI helpers |
| fv2/dcache/ | block-level dcache proofs (dcfv coherence, ls_pipeline equivalence and forwarding), see dcache/README.md |
| fv2/div/ | block-level divider proof (divfv.sv/.tcl, udiv_z3.py, mut/*.diff) |
| fv2/mult/ | multiplier lemma proofs (Conformal LEC + Jasper), run_mult.sh, spec_mul_check.sh |
| fv2/mut/ | mutation batches (§5.2): mut.diff + mut.tcl per mutant, tcl/ templates, run_mutant.sh |
| fv2/verify.tcl | interactive JasperGold set-up (analyze + elaborate only) |
| fv2/flow/ | batch run templates and scripts for stages 1, 2 and 3 (§8) |
| fv2/spec_build/ | everything needed to rebuild the tools and the spec: setup_tools.sh, build_spec.sh, env.sh, versions.sh, toolchain/ (opam switch, Python requirements), Makefile, variant patches, spec_sha256.txt, fallback fork diffs (§8.1) |
| $E2E_TOOLS/ | tools directory built by setup_tools.sh (opam, Sail, pyenv), not in the repo |
| $E2E_TOOLS/upstream_spec/ | spec fork clones and the generated spec (out/, out_ierr/, out_derr/) |
| $E2E_TOOLS/kudu_e2e/ | JG run directories (scratch), STATE.md run log |

## 8. Running the flow

All commands run from a login shell on the LSF cluster. Jasper licences are
scarce. Keep the number of live Jasper jobs (running, queued and suspended)
within the site licence limit. queue8.sh and similar launchers take that
limit as MAX. Most stage-1 and stage-2 jobs need about 64-110 GB (r10 l0s0
peaked at 107 GB). Stage 3 needs far more (§8.5).

### 8.1 Toolchain and spec

Everything the flow needs outside this repository lives in one tools
directory, $E2E_TOOLS (any scratch path; ours is
/home/scratch/fortress/kunyanliu/e2e_tools). It is rebuilt from public
sources at pinned versions and checked against committed hashes. No local
or lowRISC repository is used.

| What | Pinned in | Version |
|---|---|---|
| opam | spec_build/versions.sh | 2.2.1 static binary, sha256 checked |
| OCaml switch "sail" | spec_build/toolchain/sail.opam-switch | OCaml 4.14.2 and every package at its exported version |
| Sail compiler | versions.sh, patches/sail/sail-upstream.diff | rems-project/sail 59304f91 plus lowRISC's SV backend commits 1be9491d and 3f317060 and the -sv_unroll_loops option |
| Spec sources | versions.sh | github.com/kunyanliu/cheriot-sail kudu-fv ab61987, submodule github.com/kunyanliu/sail-riscv kudu-fv 9b8c527 |
| z3, pyslang | spec_build/toolchain/requirements.txt, versions.sh (pip) | z3-solver 4.13.0.0 (provides bin/z3 and the z3 module for div/udiv_z3.py), pyslang 11.0.0, wheels only |
| Generated spec | spec_build/spec_sha256.txt | sha256 of every output file of each variant and of the Sail SV library |
| Licensed tools (not installed) | versions.sh | JasperGold 2024.03, Conformal LEC 21.20-a104 |

Set it up once on a farm host (about 20 minutes, mostly OCaml packages and
Sail; build_spec.sh then takes about 2 minutes).
It needs git, curl, patch, make, gcc, the gmp and zlib headers, and
Python 3.9 or later (python3, or set E2E_PYTHON):

```
export E2E_TOOLS=/home/scratch/fortress/<user>/e2e_tools
cd fv2
submit -i -m 16 -t 240 spec_build/setup_tools.sh
submit -i -m 24 spec_build/build_spec.sh           # base, ierr and derr
spec_build/build_spec.sh --check                   # light: re-hash installed outputs
```

setup_tools.sh skips each step whose result already exists, so it can be
rerun after a failure. It does the following:
- Downloads opam and checks its hash.
- Clones Sail and applies the patch.
- Creates the switch and imports the package list.
- Builds Sail with make sail and make install. This must be a release
  build: a dune dev build makes the SV plugin fail to load with an
  interface mismatch.
- Creates $E2E_TOOLS/pyenv.
- Clones the spec forks and fails unless both are at the pinned commits.

build_spec.sh builds each variant in a fresh work directory under
$E2E_TOOLS/upstream_spec:
- base: the default spec.
- ierr: instruction-bus errors, with fetch_bus_err as a free wire.
- derr: also data-bus errors (data_rd_err/data_wr_err), using
  spec/variants/derr_riscv_mem.patch.

It uses spec_build/Makefile VARIANT=<v> and compares the outputs with
spec_sha256.txt. A matching variant is installed into out/, out_ierr/ or
out_derr/, where verify.tcl and the templates read it. An identical
existing install is left alone. A mismatch is an error and is not
installed; the work directory is kept for inspection.

After an intended change to the spec, rebuild with E2E_SPEC_UPDATE=1 and
commit the new spec_sha256.txt with the change. To replace a differing
install, use E2E_SPEC_FORCE=1; the old install is renamed
<dir>.bak_<time>.

Clean-room check (2026-12-03): with an empty E2E_TOOLS, PATH reduced to
/usr/local/bin:/usr/bin:/bin and no opam or Sail variables set,
setup_tools.sh and build_spec.sh on a RHEL 8 farm host (gcc 8.5, Python
3.9.2) reproduced all 11 hashed files, and check_pyslang.py passed. The
Python packages are installed as wheels only (pip pinned in versions.sh),
so no C++ compiler is needed.

spec_build/env.sh is the only environment file. With E2E_TOOLS set, it:
- Exports T and F (=$E2E_TOOLS/upstream_spec) for the older notes.
- Sets OPAMROOT and the sail switch.
- Puts $E2E_TOOLS/bin and pyenv/bin on PATH.
- Sets SAIL_DIR and LOWRISC_CHERIOT_SAIL_SRC.

verify.tcl and the flow templates find the spec through E2E_TOOLS (or T).
Nothing in fv2/ hard-codes a path.

Fallback without the kunyanliu forks: the same trees are kept as squashed
diffs against CHERIoT-Platform bases (spec_build/patches/BASE.txt:
cheriot-sail dii-read-from-file 1765879 and its sail-riscv submodule
commit 122bcb8). sail-riscv.diff covers model/ only, the part the build
reads.

```
git clone https://github.com/CHERIoT-Platform/cheriot-sail.git $E2E_TOOLS/upstream_spec/cheriot-sail
cd $E2E_TOOLS/upstream_spec/cheriot-sail && git checkout 1765879 && git submodule update --init sail-riscv
git apply --binary <fv2>/spec_build/patches/cheriot-sail.diff
git -C sail-riscv apply --binary <fv2>/spec_build/patches/sail-riscv.diff
```

setup_tools.sh then rejects the commit check, but build_spec.sh's hash
check still decides whether the spec matches.

flow/check_pyslang.py is a licence-free parse and elaboration check of
the whole harness and spec. Run it from fv2/ with the pyenv interpreter:

```
submit -i -m 16 $E2E_TOOLS/pyenv/bin/python3 flow/check_pyslang.py
```

It prints PYSLANG_RESULT: PASS.

### 8.2 Run directories

flow/mkrun.sh instantiates a template into a fresh run directory and
writes its go.sh. It needs E2E_TOOLS and jg on PATH (or JG=<path>). go.sh
sources spec_build/env.sh and launches Jasper through E2E_SUBMIT, which
defaults to "submit -i -q interactive -m <mem> -t <timeout>
--resource=CORES/6". Set E2E_SUBMIT="" to run Jasper directly or on
another scheduler.

```
fv2/flow/mkrun.sh <template.tcl> <rundir> [mem_GB=80] [timeout_min=1200]
<rundir>/go.sh          # blocks until the job ends; run it in the background
```

Each run writes <rundir>/jg.out, res.txt (one line per property: status,
bound, name; written after the prove finishes) and a VCD per cex or cover.
While a job runs, the IPF055 lines of jg.out name each cex as it is found.
flow/vcdq.py <vcd> '<regex>' prints the value changes of matching signals.

Instruction-bus errors (§4.4): set E2E_IERR=1 in the environment when
running mkrun.sh. go.sh then exports it, and every flow template switches
to the spec in $E2E_TOOLS/upstream_spec/out_ierr (build_spec.sh ierr) and
adds +define+E2E_IERR. Without it
the default spec (out) and Env_NoInstrErr are used. check_pyslang.py takes
-DE2E_IERR for the same switch.

Data-bus errors and revocation (§4.4): E2E_DERR=1 switches to the spec in
$E2E_TOOLS/upstream_spec/out_derr (build_spec.sh derr, a superset of
out_ierr, so it also adds +define+E2E_IERR) and adds
+define+E2E_DERR, replacing Env_NoDataErr. E2E_REVOKE=1 adds
+define+E2E_REVOKE (any spec build), replacing Env_NoRevoke. Both are
exported by go.sh and may be combined; check_pyslang.py takes -DE2E_DERR /
-DE2E_REVOKE. Deep hunts (§5.2 batch 4) are fv2/mut/tcl/derr_from.tcl and
rvk_from.tcl (baseline: E2E_MUT_ACT_FROM=<mutant> on batch4/orig): cover the
activation or hazard property, then
`prove -property <props> -from <cover>` on the mutant and on the
unmutated RTL.

Build variants (§4.4): E2E_RV32=1 (CHERIoTEn = 0 against the RV32 spec,
out_rv32), E2E_CFG2=1 (KuduCfg2) and E2E_CFG3=1 (KuduCfg3) are set the
same way and exported by go.sh; check_pyslang.py takes -DE2E_RV32 /
-DE2E_CFG2 / -DE2E_CFG3.

Bus timing (§4.4): E2E_IGNT_MAX, E2E_DGNT_MAX, E2E_IRSP_MAX and
E2E_DRSP_MAX, if set when mkrun.sh runs, are exported by go.sh and passed
as +define+NAME=value by every flow template; check_pyslang.py takes
-DE2E_IRSP_MAX=2 etc. and checks the fv2 tree it lives in.

### 8.3 Stage 1 (bounded, from reset)

| Template | Content | Typical job |
|---|---|---|
| flow/stage1_bmc_cover.tcl | all Cov_* covers (non-vacuity, §5 criterion a) | -m 80 -t 110 |
| flow/stage1_bmc_assert.tcl | every non-Inv assert, BMC to depth 16 under an 80 min limit (criterion b) | -m 80 -t 110 |

Edit set_max_trace_length, set_prove_time_limit and the engine list in the
generated run.tcl for deeper runs. In res.txt, "undetermined N" means no cex
to depth N; record the bounds in the §5 table. Stage 1 is closed when every
cover is covered and no assert has a cex.

The cover template stops at depth 16 (set_max_trace_length 16). On KuduCfg3,
which has the extra IR stage, Cov_Irq needs 17, so it reports "undetermined 16"
there. That is a depth limit, not a hole. Rerun the missing covers alone with
a deeper cap. For example, select `regexp {\.Cov_Irq$}`, set
set_max_trace_length 24 and give a 600 min limit (KuduCfg3 runs c3_s1irq2 and
c3i_s1irq: covered at 17).

### 8.4 Stage 2 (induction, §5.1)

flow/stage2_step.tcl is the step-mode base (free initial state, rst_ni high,
trace length 3); flow/mkfinal8.py rewrites it for one level of the
step-ordered induction, and flow/stage2_fetch_base.tcl is the from-reset base
case of the fetch checks. A full run is 5 jobs:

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

queue8.sh runs the jobs in order, at most MAX at a time (default 4; set
MAX=<n> to the licences you may use; about 12-16 h in total with 2). If other Jasper jobs are already running, list their PIDs in
EXT_PIDS (for example EXT_PIDS="1234 5678" nohup bash ...) so they count
toward the limit. In res.txt (trace length 3), "undetermined 4" is a passing step,
"cex 3" a step failure (a VCD is saved) and "undetermined 3" a time-out;
"proven" is an unbounded proof. Rerun each time-out at 120 min (round
ck tx*, KuduCfg2 c2_tx_*): instantiate stage2_step.tcl again, set
`set mine {}` and `set myslow [lsearch -all -inline -regexp $all {<names>}]`
after the shard selection, and raise every set_prove_time_limit to 120m;
the known-slow entries (Inv_F_LsqTrap/LsqCause, Mem_GoReq/GoTrap,
Inv_H_AluIss_X[11]) pass in 2500-4200 s at about 100 GB. "proven" is an unbounded proof. Stage 2 is closed when every L0/L1/L2
property passes its step and the base job (and the stage-1 assert BMC as the
base case of the other properties) shows no cex. Record each failure and its
fix in CEX_TRIAGE.md.

Larger configurations (KuduCfg2, KuduCfg3, or more properties) are too slow
with 2 L0 shards: c2_s2 reached 86 of 815 in 90 min. Split L0 into 8 shards
instead. Each shard needs about 100 GB; run it with -m 100 -t 600. L1 and L2
need about 70 GB.

```
for k in 0 1 2 3 4 5 6 7; do $FL/mkrun.sh $FL/stage2_step.tcl ${R}l0s$k 100 600
  python3 $FL/mkfinal8.py ${R}l0s$k ${R}l0s$k 0 $k 8; done
```

Run the known-slow entries of each shard at 120 min from the start: in each
generated run.tcl, split `foreach p [concat $retry $myslow]` so that $myslow
runs after a `set_prove_time_limit 120m`. At the 45 min retry limit they
time out on every configuration so far.

stage2_fetch_base.tcl caps the from-reset BMC at depth 5, which covers the
asserts (the induction needs only depth 3). Its C_Fetch* covers need depth
6-7 on KuduCfg3, and 8-9 for C_FetchErr* with E2E_IERR. At the cap they
report "undetermined 5". Confirm them with a covers-only copy at cap 12
(KuduCfg3 runs c3_fcov, c3i_fcov).

### 8.5 Stage 3 (liveness, §5.3)

All four templates source flow/stage3_setup.tcl, which builds the harness
with +define+E2E_LIVE (check/live.sv); stages 1 and 2 are unaffected.

| Template | Content | Typical job |
|---|---|---|
| flow/stage3_live_bmc.tcl | 3a: from-reset BMC of Live_* and Cov_Live_*, depth 24 | -m 80 -t 180 |
| flow/stage3_live_prove.tcl | 3b: unbounded proof from reset, lemma by lemma (proven lemmas assumed for the next); helperRe selects the assumed invariants (default all Inv_/Mem_) | -m 110 -t 1200 (KuduCfg1). Live_D_HdMul needed 324 GB on KuduCfg2; run it alone in a resume run (proven lemmas assumed) with -m 330 -t 1440 |
| flow/stage3_live_step.tcl | 3b: 2-induction step (free state, all asserts assumed for 2 cycles) of Live_R_TrsvTs, R_TrsvSp and R_IssTr; run once per build next to stage3_live_prove.tcl, which assumes the stepLemmas on their base case | -m 110 -t 600 |
| flow/stage3_live_mut.tcl | 3c: deadlock mutants, re-elaborated per mutant, with E2E_LIVE_NATIVE; res.txt says KILLED or SURVIVED per mutant (BMC to depth 80, 240 min each), VCDs in mut_<name>/ | -m 280 -t 1440 on KuduCfg1 (CmplxNoDone peaked at 264 GB); -m 400 -t 1440 on KuduCfg2/3 (398 GB peak); about 13 h for the 4 mutants |

```
R=$E2E_TOOLS/kudu_e2e/s3bmc_$(date +%Y%m%d_%H%M%S)
fv2/flow/mkrun.sh fv2/flow/stage3_live_bmc.tcl $R 80 180
nohup $R/go.sh > $R/go.log 2>&1 &
```

Override the bounds with +define+LV_B_PROG=<n> / LV_B_IRQ=<n> / LV_B_STEP=<n> on the
harness analyze line of stage3_setup.tcl. The licence-free check of the
stage-3 build is flow/check_pyslang.py -DE2E_LIVE -DE2E_LIVE_NATIVE (extra
-D arguments are passed to slang). Stage 3 is closed when the §5 criteria
(a)-(c) hold.

### 8.6 Keeping fv2/ in step

The run templates in flow/ are copies of the run.tcl of the latest
stage-1/stage-2 runs with the run directory and fv2 path replaced by
@RUNDIR@ and @FV2@. Update them whenever a run script changes. When the
spec changes, push the new fork commits to the kunyanliu kudu-fv branches,
bump versions.sh, regenerate patches/*.diff and BASE.txt (git diff
commands are recorded in BASE.txt), and rebuild with E2E_SPEC_UPDATE=1 so
spec_sha256.txt is committed with the change.
