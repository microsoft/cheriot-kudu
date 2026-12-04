<!-- Historical record of the FV port (copied from the original
     $E2E_TOOLS/upstream_spec/REPORT.md). Paths and build steps here predate
     spec_build/setup_tools.sh and build_spec.sh; README.md §8.1 is current. -->

# Provable SV spec of the upstream CHERIoT Sail model (kudu-fv)

## Result

`out/ibexspec.sv` (module `sail_ibexspec`, 3,848,792 bytes) plus
`out/sail_genlib_ibexspec.sv` and `out/extracted.sv`. The file and module names
are unchanged, so the spec can replace `$T/ibex_formal/build/` in fv2. That old
spec was 5.43 MB.

Sources:

- cheriot-sail: `CHERIoT-Platform/cheriot-sail` dii-read-from-file @1765879, local
  branch `kudu-fv` @87ba739.
- sail-riscv submodule: local branch `kudu-fv` @b0589c3, a squash of the
  step-by-step branch `kudu-fv-steps` @19bc1be.

Tool: lowRISC Sail fork 0.17.1 (3f31706), using the same flags as ibex_formal.

### Rebuild

```
cd $E2E_TOOLS/upstream_spec
./build_spec.sh          # sources ./env.sh, runs `make sv` in build/, copies to out/
```

- Build time: about 51 s wall clock.
- Peak RSS: 225 MB (`out/time.log`).
- `out/VERSION` records the commits and whether either tree is dirty.
- `out/sail.log` has the compiler log. It contains warnings only: deprecations,
  one incomplete match, and 109 suppressed warnings.

### Syntax and elaboration check

pyslang (`check/check_pyslang_*.py`) elaborates the following together, using
the same file set as `$T/kudu_e2e/check_pyslang.py`:

- the Kudu RTL;
- the new spec;
- `fv2/spec/{stub,cheri}.sv`;
- `fv2/check/top.sv`.

Results:

- **With the unmodified `fv2/spec/spec_api.sv`:** 12 errors (`check/pyslang_full.log`).
  All are connections in `spec_api.sv` to ports that no longer exist:
  `nmi*`, `mstack*` and `mconfigptr*`.
- **With `check/spec_api_upstream.sv`: PASS, 0 errors** (`check/pyslang_patched.log`).
  This is a scratch copy of `spec_api.sv`. Its diff is
  `check/spec_api_upstream.patch` (+10/−16 lines). It drops those connections,
  ties the new `spec_*_in` inputs to 0, and derives `trap_o` from
  `spec_trap_out` instead of the `mstack_cause` sentinel.
  - The repository was not modified; this patch must be applied to fv2 before
    switching specs.
  - `extracted.sv` now also needs `zz8operatorz0zI_uz9` (`<_u`). This is added
    to `SAIL_EXTRACTED` and was needed because of upstream 087d07f
    (implicit-T `encCapabilityToCapability`).

## Ported changes

### Top repo, `cheriot-sail` branch `kudu-fv` (base 1765879)

| commit | derives from | notes |
|---|---|---|
| 2e72030 | lowRISC **4ee9a6c** "Prepare for FV" | See the 4ee9a6c details below. |
| ca0079c | lowRISC **cd5f3d3** "Never throw an exception" | `check_mtcc_for_fetch_exception` no longer calls `not_implemented`. It sets the new register `spec_mtcc_unrecoverable` and lets the fetch exception proceed, as lowRISC does, but flagged rather than silent. |
| 87ba739 | lowRISC ab2c83c (submodule switch) | Points `sail-riscv` at the local `kudu-fv`. |

Details of 2e72030 (the 4ee9a6c port):

- Removes the effective-address memory model and revocation:
  `mem_read_cap_revoked` returns `false` and is kept as a fun2wires port.
- Uses the decompression mechanism.
- Conflicts with the upstream commits since 8d0274b were resolved as follows:
  - `StoreCapImm` uses lowRISC's version.
  - `cheri_regs.sail` keeps x16-x31, which upstream needs for RV32I emulation.
  - `rC` and `wC_bits` throw `Error_not_rv32e_register` when
    `rv32e_register_file` is set and the register is 16 or higher.
  - `wC` reports `rvfi_wX` instead of the DII-only `rvfi_wX65`.
  - `mem_read_cap`/`mem_write_cap` use lowRISC's ac58b3f versions. The DII-only
    `rvfi_read65`/`rvfi_write65` are dropped.

### sail-riscv: reverse port

Forward cherry-picking lowRISC's sail-riscv commits onto CHERIoT's sail-riscv
conflicted on almost every file. Instead, `kudu-fv-steps` starts from lowRISC
`5fca3f9`, the version pinned by lowRISC ab2c83c, which already contains every
FV-enabling change. It then:

1. **Reverts the 15 Ibex-behaviour commits:** HINT behaviour, MIE legalization,
   fast IRQs, NMI/MStack, internal-IRQ/MPP config, CSR E-mode checks,
   configurable EBREAK mtval, E-mode `encdec_r`, WFI, fence relax, EBREAK mtval
   reset, C_LUI preconditions, Ibex decompression, S** mie bits, and the Ibex
   CSR instruction.
2. **d5d675c:** restores `riscv_insts_{zba,zbb,zbc,zbs,zbkb,zbkx}.sail` (from
   77bd4d5), plus FENCE_TSO and SRET (always illegal). lowRISC had deleted these
   in 2e3ab10/5faf997. d5d675c also restored SFENCE_VMA (illegal in U-mode, NOP
   in M-mode); 4520628 removed it again (see step 7).
3. **51ccd5d:** re-applies the CHERIoT sail-riscv semantics:
   - `dispatchInterrupt` is gated on `mstatus.MIE` (4b215f1).
   - MPP resets to M (cf541be).
   - mtvec resets to 0x807f0000 (122bcb8).
   - The RV32E register check: `Error_not_rv32e_register` in `rX` and
     `wX_bits` (4d04efa).
   - `read_mcycle_value()` (122bcb8, non-DII branch).
   - `mconfigptr` is removed.
   - The `misa` reset value.
   - `riscv_insts_aext.sail` is removed. Upstream cheriot-sail does not compile
     it; 86bb71e only enables A in the standalone sail-riscv emulator through
     `riscv_ext_regs.sail`, which cheriot-sail does not use.
4. **4cc152f:** restores the `__ReadRAM_Meta(paddr)` and `__WriteRAM_Meta` calls
   in `checked_mem_write`. These are FV memory-interface changes that lowRISC
   bundled into 4ee4ea1, and fv2 uses those ports.
5. **4b8afb9:** removes the RV64-only compressed instructions and `satp`, which
   the reverts had brought back. They do not type-check on RV32 with this fork.
6. **19bc1be:** adds `register spec_trap`, set in `trap_handler`. It replaces
   the `mstack_cause` sentinel that fv2 used for trap detection.
7. **4520628 (deliberate deviation from upstream):** drops SFENCE_VMA, so it
   decodes as ILLEGAL in every mode. Upstream retires it as a NOP in M-mode,
   but Kudu's `ir_decoder.sv` traps it, as Ibex does, and CHERIoT has no
   S-mode or VM. The e2e Special_TrapExec CEX (insn 0x12208073) exposed the
   difference. cheriot-sail 84ab893 bumps the submodule.
8. **740ba28 (deliberate deviation from upstream):** legalizes CSR writes to
   mcause, keeping only the Interrupt bit (31) and Cause[4:0]; bits 30:5 read
   as 0. Upstream stores all 32 bits. mcause is WLRL in the privileged spec,
   and Kudu (`cs_registers.sv` mcause_q[5:0]) and cheriot-ibex both legalize
   this way, so Kudu is compliant. The e2e CSR_Post_Mcause and
   Special_State_Mcause CEXs (writes of 0x80 and 0x4000000) exposed it.
   cheriot-sail d7f76c4 bumps the submodule.

lowRISC FV changes that were kept:

- aligned-word memory interface with byte enables, which is the
  `read_ram`/`write_ram` fun2wires (b63cba3, bae8f76, 530278d, e5c3506);
- split-access mtval (cd1f0ca);
- decompress+execute (93c01cb);
- C_ILLEGAL decompresses to ILLEGAL (05bcf4c);
- the CSR rs1 is read only on a write (81a266b);
- string, VEXT and MMIO removal (2e3ab10, 5faf997);
- PMP rework. PMP code is `-sv-unreachable`, since `sys_pmp_count` is 0.

Upstream sail-riscv changes inherited from the 77bd4d5 base, which the CHERIoT
fork lacks:

- Smepmp (`mseccfg`, illegal when the PMP count is 0);
- MPP legalization to the lowest privilege (157d4d1);
- Zcb and AMO ordering. Neither is compiled.

Not ported, as instructed: ae95fbb E mode, 9d01cc0 ignoring mtvec/mepc writes,
d6bbb21 disabling CCSR, c599352 ZTOP/SCR 27, NMIs, fast IRQs, and the lowRISC
c.addi hint change. Upstream UART MMIO (036655d) and the DII/RVFI/LFSR/ELF
code paths are not compiled; they live in C/`riscv_step`/RVFI. No stubbing was
needed.

### Build directory, `build/`

`build/` is a copy of ibex_formal's Makefile, Sources.mk and `spec/*.py`.
Changes from ibex_formal:

- `CHERI = ../../src`, relative to the model directory;
- hints and zb* files added to the source list;
- `SAIL_EXTRACTED` adds `<_u`.

`spec/main.sail` changes:

- dispatches interrupts in the `(intr, priv)` form, with no fast IRQs;
- `try_execute` maps `Error_not_rv32e_register` to `handle_illegal()`, as
  upstream `riscv_step` does;
- the new `main` wraps `main_inner` in try/catch. `Error_internal_error` sets
  `spec_internal_error`; `Error_not_implemented` sets `spec_not_implemented`.
- `main` clears all four `spec_*` flags at the start of each step.

## Port-list diff against the old `ibexspec.sv`

The old spec has 213 ports and the new one has 209 (`check/port_diff.txt`). No
port changed type or width, and no struct typedef used on a port changed. The
fun2wires ports are identical:

- `read_ram`/`write_ram` ×2;
- `wX`, `wC`;
- `__ReadRAM_Meta`, `__WriteRAM_Meta`;
- `mem_read_cap_revoked`.

Removed ports (each is an `_in`/`_out` pair):

| port | type | reason |
|---|---|---|
| `nmi` | bit | lowRISC Ibex NMI support (bffa52d) is not ported. |
| `nmi_mode` | bit | Same as `nmi`. |
| `mstack` | t_Mstatus | Same as `nmi`. |
| `mstack_epc` | [31:0] | Same as `nmi`. |
| `mstack_cause` | t_Mcause | Same as `nmi`. |
| `mconfigptr` | [31:0] | Not present upstream. |

Added ports (each is an `_in`/`_out` pair; tie the `_in` inputs to 0):

| port | type | meaning |
|---|---|---|
| `spec_trap` | bit | The step took a trap (exception or interrupt). |
| `spec_internal_error` | bit | The upstream model hit `internal_error`, for example on a CSR write to mtvec or mepc. The result of the step is undefined. |
| `spec_not_implemented` | bit | The upstream model hit `not_implemented`. |
| `spec_mtcc_unrecoverable` | bit | A fetch exception occurred while MTCC itself fails the fetch checks (cd5f3d3). |

Internal typedef changes: `option(InterruptType, Privilege)` replaces the
fast-IRQ tuple, the CSR AST now uses `bits(5)` regidx, and `t_Sstatus` was added.

## Behaviour of the new model

| item | behaviour |
|---|---|
| A extension | Absent. `riscv_insts_aext.sail` is not compiled and `misa.A=0`, so AMO/LR/SC decode as illegal. This matches upstream cheriot-sail, where `aext` is commented out of the Makefile. |
| B extension | Zba, Zbb, Zbc, Zbs, Zbkb and Zbkx are present. `misa.B=1`. |
| misa.E | Compile-time `rv32e_register_file = true`, which gives E=1 and I=0; misa is a register input. Any instruction using x16-x31 (`rX`/`rC`/`wX_bits`/`wC_bits`) throws `Error_not_rv32e_register`, which becomes an illegal-instruction trap at execute time. Side effects before the throw remain, as upstream (4d04efa). This is not lowRISC's decode-time `encdec_r`. |
| CSR mtvec (0x305), mepc (0x341), CHERIoT mode | Without ASR: CHERI AccessSystemRegs exception (`ext_check_CSR`). With ASR, a read returns `MTCC.address` or `MEPCC.address & pc_alignment_mask`. With ASR, a write (`set_mtvec`/`set_xret_target`) calls `internal_error`, upstream's simulator abort. It is caught and `spec_internal_error_out=1`, and the step's state is undefined. lowRISC's "ignore the write" (9d01cc0) was not used. |
| sfence.vma | Illegal instruction in every mode. This deliberately deviates from upstream (NOP in M-mode) to match Kudu; see step 7. |
| CSR mcause (0x342) write | Keeps bit 31 and bits 4:0; bits 30:5 read as 0. This deliberately deviates from upstream (stores all 32 bits) to match Kudu's WLRL legalization; see step 8. |
| CSpecialRW SCR 27 | Illegal instruction. Only SCRs 28-31 (MTCC, MTDC, MScratchC, MEPCC) exist; there is no ZTOP. |
| c.addi with imm=0, rd≠0 | `C_ADDI_HINT`. It retires as a NOP and does not write rd. |
| c.nop with imm≠0 | `C_NOP_HINT`, a NOP. |
| plain c.nop | Decompresses to `None`: no execute, the PC advances. This is the same as lowRISC. |
| c.slli/c.srli/c.srai, shamt=0 | `C_{SLLI,SRLI,SRAI}_HINT`. They retire as a NOP and do not write rd. |
| c.slli with rd=0 | Also `C_SLLI_HINT`. |
| shamt[5]=1 on RV32 | Illegal. |
| mcycle | A plain counter read (`read_mcycle_value = mcycle`). The LFSR exists only in RVFI_DII builds. |
| CCSR (0xBC0) | Kept, as upstream. |
| Interrupts | Gated on `mstatus.MIE`. No NMI and no fast IRQs; `mie` keeps the upstream S-bit legalization, and S-mode is absent. |
| Reset values | The mtvec reset value 0x807f0000 and the MPP=M reset are in `init_sys`. They do not affect the SV step function, because every register is an input. |

Exception paths that had to be neutralised:

- All `internal_error`/`not_implemented` throws are caught in `main` and turned
  into the flags above. Besides mtvec/mepc, they cover "PCC sealed or not
  executable", `ext_data_get_addr`, an S-mode `xret` target, an unsupported trap
  mode, and NOT_CAPMODE. The harness should assume
  `!spec_internal_error_out && !spec_not_implemented_out` or report them.
- When an exception is caught, `main` skips the `nextPCC` E/B fixup.
- The throw/try/catch support in the 0.17.1 SV backend was checked with a
  small test (`scratch/exc/`).

## Blockers and open items

- fv2's `spec_api.sv` must be updated, using `check/spec_api_upstream.patch`,
  plus the `nmi`/`mstack` header comment. `fv2/check/spec_instance.sv` still
  passes `mconfigptr_i`, which is harmless.
- JasperGold has not been run, so provability and proof run time are untested.
  The spec is smaller (3.8 MB against 5.4 MB), so a similar or better run time
  is expected.
- Kudu-versus-upstream differences now visible to the proof:
  - mtvec/mepc writes, which raise `internal_error`;
  - RV32E faults at execute time rather than decode time. This is a Sail model
    bug, not a Kudu bug: the RV32E check must take priority over other faults
    (e2e CEX Special_Post_Mcause). A fix is pending; the model is unchanged.
  - WFI in U-mode traps unconditionally (riscv_insts_base.sail:570). This is a
    Sail model bug: with no S-mode and TW=0, Kudu correctly executes it (e2e CEX
    Special_TrapSysctl). A fix is pending; the model is unchanged.
  - hint NOPs;
  - no A extension. If Kudu executes RV32A instructions, they will mismatch
    unless they are constrained out.
