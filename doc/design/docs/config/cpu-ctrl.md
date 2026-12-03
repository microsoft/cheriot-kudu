# cpu_ctrl CSR

**Address:** 0x7C0 (custom machine-mode CSR)

**cpu_ctrl** enables or disables performance and security features at run
time. Fields that are not present in the build configuration read as 0 and
ignore writes.

## Fields

| Bit | Field | Reset value | Writable when | Function |
|---|---|---|---|---|
| 31:7 | — | 0 | never | Reserved |
| 6 | **tsafe_en** | 1 if CHERIoT is built in | CHERIoT built in | Temporal safety: TSMAP revocation check on capability loads |
| 5 | **data_ind_timing** | 1 | always | Data-independent timing for the divider (no early finish on zero operands) |
| 4 | **const_fetch** | 0 | always | Constant-time fetch: an instruction in the last halfword of a 64-bit fetch word always waits for the next word, even if it is compressed |
| 3 | **dcache_en** | CFG.DCacheEn | CFG.DCacheEn = 1 | Enable the load data cache |
| 2 | **pdt_en** | 1 | always | Enable branch prediction. When 0, ALT is also off. |
| 1 | **alt_en** | CFG.AltEnable | CFG.AltEnable = 1 | Enable the [ALT](../frontend/fetch.md#alternate-path-alt) fall-through buffer |
| 0 | **ra_pdt_en** | CFG.PredictRA | CFG.PredictRA = 1 | Enable return-address prediction |

## Values per build

| Build | Reset value | Writable mask |
|---|---|---|
| CFG1 / CFG1x / CFG3, CHERIoT built in | 0x6F | 0x7F |
| CFG1 / CFG1x / CFG3, RV32 only | 0x2F | 0x3F |
| CFG2, CHERIoT built in | 0x6C | 0x7C |
| CFG2, RV32 only | 0x2C | 0x3C |

## Effective temporal safety

Temporal safety is active only when all three of the following hold:

- CHERIoT is built in (**CHERIoTEn**),
- CHERIoT mode is selected at run time (**cheri_pmode_i**), and
- **cpu_ctrl.tsafe_en** is 1.

## Write behaviour

Any CSR instruction that accesses cpu_ctrl, including a read, is a
[special case](../backend/issuer.md#special-cases): the issuer drains the
pipeline before executing it. The write does not flush the front end. Software that changes
fetch-related fields (**const_fetch**, **pdt_en**, **alt_en**, **ra_pdt_en**)
should also execute **fence.i** before and after the write, so that no
instructions fetched under the old setting remain in the front end.

```
fence.i
csrw  0x7c0, t0      # update cpu_ctrl
fence.i
```
