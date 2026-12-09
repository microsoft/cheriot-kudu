# Kudu fv2: toolchain and Sail spec

The tools, the golden Sail model, every change made to it, and how to rebuild
both. The harness that uses the spec is in [README.md](README.md) (§2 spec
interface, §4 proof architecture).

Contents:

- §1 Toolchain
- §2 Golden model
- §3 Sail SV-backend fixes
- §4 Deliberate deviations from upstream cheriot-sail
- §5 Known Sail model issues (fix pending)
- §6 Spec change log
- §7 Building the toolchain and spec

## 1. Toolchain

- Built outside the repo in a tools directory $E2E_TOOLS (also exported as
  $T) by spec_build/setup_tools.sh.
- Versions are pinned in spec_build/ (§7).
- Before any other command: `export E2E_TOOLS=<dir>; source fv2/spec_build/env.sh`.

| Tool | Version | Use |
|---|---|---|
| Sail: rems-project/sail 59304f91 + patches/sail/sail-upstream.diff (identical to lowRISC's lowrisc branch 3f317060 plus a -sv_unroll_loops option) | 0.17.1, OCaml 4.14.2, $E2E_TOOLS/opam | Sail -> combinational SV (-sv-fun2wires etc.) |
| cheriot-sail (kudu-fv branch, §2) | ab61987, $E2E_TOOLS/upstream_spec/cheriot-sail | the spec |
| z3 (z3-solver wheel) | 4.13.0, $E2E_TOOLS/pyenv | Sail constant folding |
| pyslang | 11.0.0, $E2E_TOOLS/pyenv | licence-free elaboration check (flow/check_pyslang.py) |
| JasperGold | jasper_2024.03, via submit -i -q interactive ([RUNNING.md](RUNNING.md)) | proofs |
| Conformal LEC | 21.20-a104 | multiplier equivalence (multiply lemma, [METHOD.md](METHOD.md) §3.2) |

## 2. Golden model

- Base: CHERIoT-Platform cheriot-sail (dii-read-from-file branch), with
  lowRISC's FV-enabling changes ported onto it.
- Top repo: branch kudu-fv of https://github.com/kunyanliu/cheriot-sail,
  cloned into $E2E_TOOLS/upstream_spec/cheriot-sail.
- Submodule: sail-riscv branch kudu-fv of
  https://github.com/kunyanliu/sail-riscv.
- Rebuild with spec_build/build_spec.sh (§7). Outputs go to
  $E2E_TOOLS/upstream_spec/out (ibexspec.sv, module sail_ibexspec, about
  3.8 MB).
- verify.tcl reads the outputs from there unless $E2E_SPEC_BLD is set.
- spec_build/PORT_REPORT.md documents the port in full.
- The model has RV32 + C + M + A (LR.W/SC.W/AMO*.W, added 2026-11-26) + B
  (Zba/Zbb/Zbc/Zbs) + Zicsr + CHERIoT.
- Variant builds (ierr, derr, rv32) are described in
  [VARIANTS.md](VARIANTS.md).

## 3. Sail SV-backend fixes

Translation fixes, not deviations: the spec keeps Sail's meaning.

### 3.1 Loop unrolling (found 2026-11-26, when B came into scope)

- The SV backend unrolls every Sail loop a fixed number of times
  (sail_plugin_sv.ml, unroll_loops = Some 4, i.e. 5 iterations).
- The unrolled copy ends in a match failure, so a loop that runs longer
  sets sail_reached_unreachable.
- Spec_NoIntErr catches this. It failed on CLMUL and CLZ, whose loops run 32
  times. No earlier result is affected: every earlier in-scope loop ran at
  most 5 times.
- Fix: a -sv_unroll_loops <n> option added to Sail (default 4; part of
  patches/sail/sail-upstream.diff). The spec build passes
  -sv-unroll-loops 32 (spec_build/Makefile).
- The longest in-scope loop runs 32 times. Spec_NoIntErr stays the guard.

### 3.2 Rotates (found 2026-11-26)

- Found as a Cmt_Wr / Reg_Cont cex on ROR x5, x15, x13 with x13 = 16.
- prelude.sail rotate_bits_right/left compute the complementary amount as
  to_bits(length(n), length(v)) - n.
- The SV backend emits that as an unmasked 128-bit subtraction on the
  dynamic sail_bits struct (0 - 16 wraps to 2^128 - 16).
- The native stubs sail_shift_bits_left/right (spec/stub.sv, copied from
  cheriot-ibex) shifted by the raw 128-bit y.bits. The second half of the
  rotate was 0, so ROR/RORI/ROL returned v >> n (v << n).
- Fix in stub.sv: mask the shift amount to y.size and the result to x.size,
  matching Sail's shift by uint(y) on size(x) bits.
- The rotates are the only unmasked sail_bits arithmetic in ibexspec.sv and
  both feed these stubs. The earlier callers (SLL/SRL/SRA, Zba, Zbs) pass
  canonical operands, so no earlier result is affected.

## 4. Deliberate deviations from upstream cheriot-sail

Changes where the spec follows Kudu rather than upstream. Each is a decision
about the reference behaviour, not a harness workaround. CEX names and cause
letters refer to [CEX_TRIAGE.md](CEX_TRIAGE.md).

| § | Item | Kind | Commits |
|---|---|---|---|
| 4.1 | sfence.vma | deviation (Kudu-aligned) | sail-riscv 4520628, cheriot-sail 84ab893 |
| 4.2 | mcause write | deviation (WLRL) | sail-riscv 740ba28, cheriot-sail d7f76c4 |
| 4.3 | mie write | Sail bug fix | sail-riscv 9d7bd77, cheriot-sail e6554e3 |
| 4.4 | mstatus.MPP write | deviation (WARL) | sail-riscv 9d7bd77, cheriot-sail e6554e3 |
| 4.5 | store MSHWM update | port bug fix (not a deviation) | sail-riscv 9d7bd77, cheriot-sail e6554e3 |
| 4.6 | RV32E register check | Sail bug fix | cheriot-sail dd34eaa, 3e3a02c |
| 4.7 | U-mode M-level interrupt | Sail bug fix | sail-riscv 67633f5, cheriot-sail 1663dfc |
| 4.8 | wfi in U-mode | Sail bug fix | sail-riscv 74efd9f, cheriot-sail ba93b28 |
| 4.9 | interrupt at an unrepresentable PC | Sail bug fix | cheriot-sail 5ca398e |
| 4.10 | platform fast interrupts | deviation (Kudu/cheriot-ibex) | sail-riscv fba1588, cheriot-sail 5adb53a |
| 4.11 | Zbkb/Zbkx | deviation (optional extension) | sail-riscv 9b8c527 |
| 4.12 | A extension | scope extension | sail-riscv 9b8c527, cheriot-sail b14d7ea |
| 4.13 | untagged PCC/MEPCC with E > 24 | accepted Kudu divergence G (harness only) | fv2/spec/cheri.sv |

Upstream behaviour that Kudu does not match, which is still kept in the
spec and therefore excluded from scope in check/top.sv (insn_in_scope):
mtvec/mepc CSR accesses (upstream raises internal_error on a write with ASR).

### 4.1 sfence.vma (0x12000073 with any rs1/rs2)

- Upstream: retires as a NOP in M-mode, illegal in U-mode.
- Spec here: not decoded, so it is an illegal-instruction trap in every mode.
- Reason: Kudu's ir_decoder.sv traps it (only ecall/ebreak/mret/dret/wfi are
  legal SYSTEM funct3=0 encodings). CHERIoT has no S-mode or address
  translation. lowRISC 2e3ab10 removed it for Ibex too.
- Found as the Special_TrapExec CEX.
- Where: sail-riscv 4520628, cheriot-sail 84ab893.

### 4.2 mcause CSR write (0x342)

- Upstream: stores all 32 bits.
- Spec here: keeps the Interrupt bit (31) and Cause[4:0]; bits 30:5 read as 0.
- Reason: mcause is WLRL in the privileged spec. Kudu (cs_registers.sv
  mcause_q[5:0]) and cheriot-ibex legalize writes this way, so this is
  spec-compliant, not a Kudu bug.
- Found as the CSR_Post_Mcause and Special_State_Mcause CEXs.
- Where: sail-riscv 740ba28, cheriot-sail d7f76c4.

### 4.3 mie CSR write (0x304)

- Upstream: writes MEIE/MTIE/MSIE and SEIE/STIE/SSIE; bits 30:16 read as 0.
- Spec here: writes MEIE/MTIE/MSIE and the fast-interrupt enables 30:16;
  SEIE/STIE/SSIE read as 0.
- Reason: CHERIoT has no S-mode, so the privileged spec makes the S bits
  read-only zero (an upstream Sail bug).
- Kudu (irqs_t mie_q) and cheriot-ibex implement the fast-interrupt enables
  at 30:16. Sail stored them but did not dispatch fast interrupts (now
  dispatched, §4.10).
- Found as the CSR_Post_Mie CEX.
- Where: sail-riscv 9d7bd77, cheriot-sail e6554e3.

### 4.4 mstatus.MPP write with an unsupported value (0b01, 0b10)

- Upstream: lowest supported privilege, U.
- Spec here: Machine (0b11).
- Reason: MPP is WARL, so both are legal. Kudu (cs_registers.sv) and
  cheriot-ibex map it to M.
- Found as the CSR_Post_Mstatus CEX.
- Where: sail-riscv 9d7bd77, cheriot-sail e6554e3.

### 4.5 Store MSHWM update

- Upstream: ext_check_phys_mem_write lowers MSHWM on stores to
  [MSHWMB, MSHWM).
- Spec here: same (restored).
- Not a deviation: the FV port b0589c3 rewrote checked_mem_write and dropped
  the hook call, so the spec lost the store update. Kudu was correct.
- Found as the CSR_Post_Mshwm CEX.
- Where: sail-riscv 9d7bd77, cheriot-sail e6554e3.

### 4.6 RV32E register check (x16-x31)

- Upstream: Error_not_rv32e_register when rX/wX/rC/wC touch the register, at
  execute, after earlier side effects or faults.
- Spec here: checked at decode. An instruction with a register field (as
  used by Kudu's ir_decoder.sv rf_ren_a/rf_ren_b/rf_we) naming x16-x31
  decodes as ILLEGAL (C_ILLEGAL for RVC).
- Reason: a Sail bug fix. The RV32E check must take priority (Kudu,
  cheriot-ibex and lowRISC's encdec_r all trap at decode).
- Not register uses: CSR immediates, the CSpecialRW SCR field, the reserved
  FENCE fields, and compressed hints (Kudu zeroes their register fields:
  c.mv/c.add with rd=x0, c.addi/c.slli with immediate 0).
- Found as cause A (Special_Post_Mcause and 13 other CEXs).
- Where: cheriot-sail dd34eaa, 3e3a02c (src/cheri_decode_ext.sail
  rv32e_illegal).

### 4.7 M-level interrupt in U-mode with mstatus.MIE=0

- Upstream: dispatchInterrupt uses its M-only path for any system without S
  and N: assert(priv == Machine), then no interrupt unless mstatus.MIE=1.
- Spec here: taken whenever it is enabled in mie and pending in mip, if
  priv != Machine or mstatus.MIE=1.
- Reason: a Sail bug fix. The privileged spec (§3.1.6.1) always enables
  interrupts for a higher privilege level; Kudu and cheriot-ibex take them.
- Upstream would fail the assert in any U-mode step (it is a no-op in the SV
  build).
- Found as cause H (Special_TrapIrq, Spec_NoIntErr0, Exc_HandlerPC).
- Where: sail-riscv 67633f5, cheriot-sail 1663dfc
  (model/riscv_sys_control.sail dispatchInterrupt).

### 4.8 wfi in U-mode

- Upstream: illegal-instruction trap unconditionally (execute WFI,
  riscv_insts_base.sail:570).
- Spec here: illegal only when mstatus.TW=1; otherwise executes (waits).
- Reason: a Sail bug fix. The privileged spec requires a U-mode WFI to trap
  regardless of TW only when S-mode is implemented, and CHERIoT has none.
- Kudu (issuer.sv ir0_mode_err: wfi & TW & priv != M) and Ibex behave this
  way.
- Found as cause F (Special_TrapSysctl, Special_Post_Priv,
  Special_Post_Mstatus, Special_Post_Mcause).
- Where: sail-riscv 74efd9f, cheriot-sail ba93b28 (model/riscv_insts_base.sail
  execute WFI).

### 4.9 Interrupt taken with PC outside PCC's representable range

- Upstream: handle_trap_extension sets MEPCC = setCapAddr(PCC, pc) and
  asserts (representable or untagged).
- The case is reachable: jump/branch targets are only bounds-checked at
  fetch, and interrupts are dispatched before fetch.
- Spec here: MEPCC = clearTagIf(setCapAddr(PCC, pc), not(representable)).
- Reason: a Sail bug fix. The assert only holds after a fetch bounds fault
  (which clears the PCC tag first). The SV build drops asserts, so the spec
  kept a tagged malformed MEPCC.
- Kudu (cheri_pkg.sv pcc2fullcap, set_address) clears the tag.
- Found as the B_CsrWF and Special_Post_Mepc CEXes (round 4).
- Where: cheriot-sail 5ca398e (src/cheri_sys_exceptions.sail).

### 4.10 Platform fast interrupts (mip/mie 30:16)

- Upstream: not dispatched. findPendingInterrupt considers only MEI/MSI/MTI
  (and S/U bits), so a pending enabled fast interrupt is ignored and a lower
  standard one is taken.
- Spec here: dispatched first, lowest index highest, mcause 0x10 + index
  (I_Fast).
- Reason: Kudu (irq_fast_i, cs_registers irqs) and cheriot-ibex take them
  with this priority. cheriot-ibex's own sail-riscv fork has the same
  findPendingInterrupt.
- Found as the Inv_E_Cur_mcause CEX (fast 27 and MEI both pending).
- Where: sail-riscv fba1588, cheriot-sail 5adb53a.

### 4.11 Zbkb/Zbkx (pack, packh, brev8, zip, unzip, xperm4, xperm8)

- Upstream: legal (haveZbkb/haveZbkx = true).
- Spec here: illegal (both false). rev8 and the rotates, shared with Zbb,
  stay legal.
- Reason: Kudu implements Zba/Zbb/Zbc/Zbs only (ir_decoder.sv). Not a bug in
  either: Zbk* is an optional extension Kudu does not claim.
- Where: sail-riscv 9b8c527 (model/riscv_sys_regs.sail).

### 4.12 A extension (LR.W, SC.W, AMO*.W)

- Upstream: absent (CHERIoT's sail-riscv has no A).
- Spec here: ported from sail-riscv riscv_insts_aext.sail onto the FV memory
  interface.
  - The address is cs1's address, checked by ext_data_get_addr (tag, seal,
    permissions Load for LR, Store for SC, Load+Store for AMOs, bounds).
  - Misaligned is E_Load_Addr_Align for LR and E_SAMO_Addr_Align otherwise.
  - The SC outcome is the match_reservation port (fun2wires), driven by the
    harness from Kudu's data_sc_fail_i.
  - A failing SC writes rd = 1 and no memory.
  - An AMO is a read plus a write in one step.
- Reason: Kudu implements A for integer words (cmplx_unit for AMOs, the LS
  pipeline for LR/SC, the reservation held by the memory). The cs1 checks
  follow cheri_pkg.sv check_ls_err and the CHERIoT load/store rules.
- Where: sail-riscv 9b8c527, cheriot-sail b14d7ea (RV32E decode check for
  LR/SC/AMO).

### 4.13 Untagged PCC/MEPCC with E > 24 (raw bounds fields) — divergence G

- Upstream: keeps raw B/T/E of any untagged cap in PCC.
- Spec here: unchanged; the harness relaxes the comparison.
- Reason: Kudu's PCC (pcc_cap_t) holds decoded base32/top33 only. An
  untagged cap with E>24 (CSetHigh can build one; it reaches PCC via a trap
  to MTCC) loses its raw B/T.
- Accepted as a Kudu divergence:
  - Special_State/Post_Pcc compare only the tag of an untagged PCC (the
    address is checked as the PC).
  - The Mepc checks compare only the address of an untagged MEPCC with
    E>24, since a trap builds MEPCC from the same PCC.
- Found as the Special_State_Pcc CEX (cause G).
- Where: fv2/spec/cheri.sv pcc_eq_noaddr, xepc_eq. Related harness
  assumption: Env_NoDivGRd0/1 ([METHOD.md](METHOD.md) §1.10).

## 5. Known Sail model issues (fix pending)

CEXs where Kudu is correct and the Sail model is wrong, and the model has
not been fixed yet. These properties are expected to keep failing until it
is. The per-CEX status of every run is tracked in CEX_TRIAGE.md.

None at present. The U-mode WFI trap that was listed here is fixed (§4.8,
sail-riscv 74efd9f).

## 6. Spec change log

Every change made to the reference relative to upstream CHERIoT-Platform
cheriot-sail (dii-read-from-file, base 1765879) and its sail-riscv submodule
(base 122bcb8).

- Repos: the kudu-fv branches of github.com/kunyanliu/cheriot-sail (top) and
  github.com/kunyanliu/sail-riscv (submodule), cloned in
  $E2E_TOOLS/upstream_spec/cheriot-sail.
- Build inputs: fv2/spec_build/ (Makefile, Sources.mk, spec/).
- spec_build/PORT_REPORT.md has the per-step detail of the FV port.
- §4 and §5 are the behaviour-level views of the same changes.

### 6.1 FV port (makes the model provable; intended to keep upstream behaviour)

| Commit | Change |
|---|---|
| cheriot-sail 2e72030 | Port of lowRISC 4ee9a6c "Prepare for FV": removes the effective-address/VM paths and the revocation memory model (mem_read_cap_revoked becomes a port), turns the CHERI compressed instructions into decompress clauses, StoreCapImm uses the lowRISC version, and drops the DII-only rvfi_read65/rvfi_write65. x16-x31 stay; rC and wC_bits keep upstream's RV32E check (Error_not_rv32e_register), hoisted out of wC because wC becomes SV wires. |
| cheriot-sail ca0079c | Port of lowRISC cd5f3d3 "Never throw an exception": check_mtcc_for_fetch_exception no longer calls not_implemented when MTCC itself fails the fetch checks; it sets spec_mtcc_unrecoverable and takes the CHERI fetch exception. The harness does not count the flag as a spec error (int_err_o): a tagged, executable MTCC with an out-of-bounds address is reachable by software. |
| cheriot-sail 87ba739 | Points the sail-riscv submodule at the local kudu-fv branch. |
| cheriot-sail ab61987 | Points the sail-riscv submodule at github.com/kunyanliu/sail-riscv kudu-fv (2026-12-03, no spec change). |
| sail-riscv b0589c3 | Squash of kudu-fv-steps: lowRISC sail-riscv 5fca3f9 (all FV-enabling changes: aligned-word memory with byte enables, split-access mtval, decompress+execute, C_ILLEGAL to ILLEGAL, CSR rs1 read only on write, no strings/VEXT/MMIO, PMP unreachable) with the 15 Ibex-behaviour commits reverted, and the CHERIoT semantics re-applied: MIE-gated dispatchInterrupt, MPP and mtvec reset values, RV32E check in rX/wX_bits, read_mcycle_value, misa, no mconfigptr, no A extension. Also restores Zba/Zbb/Zbc/Zbs/Zbkb/Zbkx, FENCE_TSO and SRET (illegal); keeps the __ReadRAM_Meta/__WriteRAM_Meta calls (FV tag ports); removes RV64-only compressed instructions and satp; adds register spec_trap (set by trap_handler). |

### 6.2 Behaviour changes to the Sail source (see §4)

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

Not yet changed in the Sail source (§5): none.

### 6.3 Spec build inputs (fv2/spec_build)

A copy of cheriot-ibex dv/formal's Makefile, Sources.mk and spec/*.py.

- Makefile/Sources.mk:
  - CHERI = ../../src (relative to the model directory).
  - The hint and Zb* instruction files are added, and riscv_insts_aext.sail
    (the kudu-fv port of the A extension, added 2026-11-26; upstream
    cheriot-sail leaves A out).
  - SAIL_EXTRACTED adds the <_u operator (needed by
    encCapabilityToCapability since upstream 087d07f).
- spec/main.sail:
  - dispatchInterrupt/handle_interrupt in the (intr, fast, priv) form
    (fast interrupts, mip/mie bits 30:16).
  - try_execute maps Error_not_rv32e_register to handle_illegal(), as
    upstream riscv_step.
  - main wraps main_inner in try/catch and reports Error_internal_error /
    Error_not_implemented on the spec_internal_error / spec_not_implemented
    outputs.
  - main clears the four spec_* flags (including spec_trap and
    spec_mtcc_unrecoverable) at the start of each step.
- spec/variants/:
  - ierr_main.patch: spec/main.sail with the instruction fetch error as the
    free fun2wires input fetch_bus_err (the ierr and derr builds).
  - derr_riscv_mem.patch: sail-riscv riscv_mem.sail with the
    data_rd_err/data_wr_err inputs (derr only).
  - The Makefile applies them for VARIANT=ierr/derr.
- The post-processing scripts (fix_pmp_bug.py, unreachable_loc_info.py,
  extract_funcs.py, cull_funcs.py) are unchanged from cheriot-ibex.

### 6.4 Harness-side spec interface fixes (fv2/spec, fv2/check)

These change how Kudu state is mapped onto, or compared with, the spec. They
do not change the Sail model.

| File | Change | Found by |
|---|---|---|
| fv2/spec/cheri.sv regcap2sail | Overrides T with Kudu's top9 (as well as E). With cE=0 the Sail decoder derived T[8] as a denormal, so the root PCC/MTCC decoded with the wrong top. | Spec_NoIntErr0/1 |
| fv2/spec/spec_api.sv mem_read_cap_o | A capability load requires a width-8 __ReadRAM_Meta call; upstream checked_mem_read calls it on every load, so c.lwsp was flagged as a cap load. | Mem_IsCap |
| fv2/spec/cheri.sv pcc2sail | Uses pcc2fullcap_lite: pcc2fullcap's set_address clears the tag when the PC is outside the representable range, but Sail's PCC keeps its tag (the fetch fault is reported separately). | Special_State_Pcc |
| fv2/spec/cheri.sv cap_well_formed, fv2/check/checks.sv Mem_RdataCapWF | Environment assumption: tagged caps returned by memory are well formed (E <= 24, 0 <= base <= top <= 2^32); see [METHOD.md](METHOD.md) §1.9. | CSR_Post_Mscratchc, CSR_Post_Mtdc, Special_State_Pcc |
| fv2/spec/cheri.sv pcc_eq_noaddr, xepc_eq | Untagged PCC compared on tag only; untagged MEPCC with E > 24 compared on address only (Kudu divergence G, §4.13). | Special_State_Pcc |

## 7. Building the toolchain and spec

Everything the flow needs outside this repository lives in one tools
directory, $E2E_TOOLS (any scratch path; ours is
/home/scratch/fortress/kunyanliu/e2e_tools).

- It is rebuilt from public sources at pinned versions and checked against
  committed hashes.
- No local or lowRISC repository is used.

### 7.1 Pinned inputs

| What | Pinned in | Version |
|---|---|---|
| opam | spec_build/versions.sh | 2.2.1 static binary, sha256 checked |
| OCaml switch "sail" | spec_build/toolchain/sail.opam-switch | OCaml 4.14.2 and every package at its exported version |
| Sail compiler | versions.sh, patches/sail/sail-upstream.diff | rems-project/sail 59304f91 plus lowRISC's SV backend commits 1be9491d and 3f317060 and the -sv_unroll_loops option |
| Spec sources | versions.sh | github.com/kunyanliu/cheriot-sail kudu-fv ab61987, submodule github.com/kunyanliu/sail-riscv kudu-fv 9b8c527 |
| z3, pyslang | spec_build/toolchain/requirements.txt, versions.sh (pip) | z3-solver 4.13.0.0 (provides bin/z3 and the z3 module for div/udiv_z3.py), pyslang 11.0.0, wheels only |
| Generated spec | spec_build/spec_sha256.txt | sha256 of every output file of each variant and of the Sail SV library |
| Licensed tools (not installed) | versions.sh | JasperGold 2024.03, Conformal LEC 21.20-a104 |

### 7.2 One-time set-up

- Run once on a farm host: about 20 minutes, mostly OCaml packages and Sail.
  build_spec.sh then takes about 2 minutes.
- Needs git, curl, patch, make, gcc, the gmp and zlib headers, and Python 3.9
  or later (python3, or set E2E_PYTHON).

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

### 7.3 Building the spec variants

build_spec.sh builds each variant in a fresh work directory under
$E2E_TOOLS/upstream_spec:

- base: the default spec.
- ierr: instruction-bus errors, with fetch_bus_err as a free wire.
- derr: also data-bus errors (data_rd_err/data_wr_err), using
  spec/variants/derr_riscv_mem.patch.
- (The plain RV32 spec, VARIANT=rv32, out_rv32, is described in
  [VARIANTS.md](VARIANTS.md) §7.)

Install rules:

- It uses spec_build/Makefile VARIANT=<v> and compares the outputs with
  spec_sha256.txt.
- A matching variant is installed into out/, out_ierr/ or out_derr/, where
  verify.tcl and the templates read it.
- An identical existing install is left alone.
- A mismatch is an error and is not installed; the work directory is kept
  for inspection.
- After an intended change to the spec, rebuild with E2E_SPEC_UPDATE=1 and
  commit the new spec_sha256.txt with the change.
- To replace a differing install, use E2E_SPEC_FORCE=1; the old install is
  renamed <dir>.bak_<time>.

### 7.4 Clean-room check (2026-12-03)

- Set-up: an empty E2E_TOOLS, PATH reduced to /usr/local/bin:/usr/bin:/bin
  and no opam or Sail variables set, on a RHEL 8 farm host (gcc 8.5, Python
  3.9.2).
- setup_tools.sh and build_spec.sh reproduced all 11 hashed files, and
  check_pyslang.py passed.
- The Python packages are installed as wheels only (pip pinned in
  versions.sh), so no C++ compiler is needed.

### 7.5 Environment file

spec_build/env.sh is the only environment file. With E2E_TOOLS set, it:

- Exports T and F (=$E2E_TOOLS/upstream_spec) for the older notes.
- Sets OPAMROOT and the sail switch.
- Puts $E2E_TOOLS/bin and pyenv/bin on PATH.
- Sets SAIL_DIR and LOWRISC_CHERIOT_SAIL_SRC.

verify.tcl and the flow templates find the spec through E2E_TOOLS (or T).
Nothing in fv2/ hard-codes a path.

### 7.6 Fallback without the kunyanliu forks

The same trees are kept as squashed diffs against CHERIoT-Platform bases
(spec_build/patches/BASE.txt: cheriot-sail dii-read-from-file 1765879 and
its sail-riscv submodule commit 122bcb8). sail-riscv.diff covers model/
only, the part the build reads.

```
git clone https://github.com/CHERIoT-Platform/cheriot-sail.git $E2E_TOOLS/upstream_spec/cheriot-sail
cd $E2E_TOOLS/upstream_spec/cheriot-sail && git checkout 1765879 && git submodule update --init sail-riscv
git apply --binary <fv2>/spec_build/patches/cheriot-sail.diff
git -C sail-riscv apply --binary <fv2>/spec_build/patches/sail-riscv.diff
```

setup_tools.sh then rejects the commit check, but build_spec.sh's hash
check still decides whether the spec matches.

### 7.7 Licence-free elaboration check

flow/check_pyslang.py is a licence-free parse and elaboration check of the
whole harness and spec. Run it from fv2/ with the pyenv interpreter:

```
submit -i -m 16 $E2E_TOOLS/pyenv/bin/python3 flow/check_pyslang.py
```

- It prints PYSLANG_RESULT: PASS.
- Variant switches (-DE2E_IERR etc.) are listed in [VARIANTS.md](VARIANTS.md)
  §1.
