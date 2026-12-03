# Static inputs

These **kudu_top** inputs configure the core at integration time. They are
not clocked configuration registers: treat them as quasi-static, and change
them only while the core is held in reset (rst_ni low).

| Signal | Width | Description |
|---|---|---|
| **cheri_pmode_i** | 1 | Selects CHERIoT mode (1) or RV32 mode (0). |
| **boot_addr_i** | 32 | Boot address. Sets the reset PC and the initial trap vector. |
| **hart_id_i** | 32 | Hardware thread ID, returned by the **mhartid** CSR. |

## cheri_pmode_i

Selects the core's operating mode when CHERIoT is built in:

| CHERIoTEn | cheri_pmode_i | Behaviour |
|---|---|---|
| 0 | don't care | Plain RV32 core |
| 1 | 0 | RV32 mode: backward-compatible RV32, all CHERIoT behaviour disabled |
| 1 | 1 | CHERIoT mode: capability instructions, PCC and capability CSRs, memory capability checks |

Every block that implements CHERIoT behaviour gates it with
CHERIoTEn & cheri_pmode_i. This includes the decoders, ALU, branch unit, CSRs
and LS pipeline. Temporal safety also needs **cpu_ctrl.tsafe_en**; see
[cpu_ctrl CSR](cpu-ctrl.md#effective-temporal-safety).

In simulation, the testbench drives cheri_pmode_i from the CHERIoT build
setting, and the **+PMODE=0** plusarg runs a CHERIoT build in RV32 mode.

## boot_addr_i

After reset:

- the core starts fetching at **{boot_addr_i[31:8], 0x80}**, that is, the
  boot address rounded down to 256 bytes, plus 0x80;
- **mtvec** is initialised to **{boot_addr_i[31:2], 2'b00}** (direct mode).

The branch-prediction target tables also reset to boot_addr_i. Bits [7:0] of
boot_addr_i do not affect the reset PC.

The testbench uses boot_addr_i = 0x8000_0000, so execution starts at
0x8000_0080.

## hart_id_i

Read back by software through the **mhartid** CSR. It has no other effect on
the core.
