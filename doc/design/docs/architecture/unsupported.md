# Unsupported features

This page lists architectural features that Kudu does not implement, and
how the core behaves when software uses them.

## Physical memory protection (PMP)

Kudu has no PMP. Memory protection comes from CHERIoT capabilities
instead (see [CHERIoT support](../cheriot/cheriot-support.md)).

- The PMP CSRs (pmpcfg0–3, pmpaddr0–15, mseccfg and mseccfgh) are not
  implemented. Any access to them is an illegal CSR access and raises an
  illegal-instruction exception.
- cs_registers.sv still contains PMP CSR logic from Ibex, but kudu_top.sv
  leaves its **PMPEnable** parameter at the default of 0, and the LSU's PMP
  error input (data_pmp_err_i) is tied to 0.

## Supervisor mode and address translation

Kudu supports only M mode and U mode. There is no S mode and no virtual
memory, so every data address is a physical address. mstatus.MPP and
dcsr.prv accept only M and U; writing any other value stores M.

## Privilege of data accesses

The load/store pipeline does not use the privilege level. A load or store
behaves the same in M mode and U mode: with no PMP and no address
translation, nothing in the data path depends on privilege. Access
control for data comes from the CHERIoT checks on the authorising
capability (tag, seal, permissions and bounds), which are independent of
privilege.

As a result, **mstatus.MPRV has no effect**:

- MPRV is readable and writable, and MRET clears it when returning to U
  mode, as the privileged specification requires.
- cs_registers.sv computes the effective data-access privilege
  (priv_mode_lsu_o = MPRV ? MPP : current privilege), but kudu_top.sv
  leaves that output unconnected.
- CSR and SCR accesses, which go through the LS pipeline, are checked
  against the privilege of the instruction itself, not the MPRV-adjusted
  privilege.

!!! note "MPRV in debug mode and on DRET"
    dcsr.mprven is fixed at 0, so MPRV would be ignored in debug mode. As
    debug specification 1.0 requires, DRET clears MPRV when it returns below
    M mode, in the same way as MRET.
