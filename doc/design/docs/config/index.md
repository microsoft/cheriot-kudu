# Core configuration

Kudu is configured at three levels, from fixed at build time to changeable by
software:

| Level | When it is set | Mechanism | Page |
|---|---|---|---|
| Top-level parameters | Elaboration (build) | **kudu_top** parameters, including the **kudu_cfg_t** struct | [Top-level parameters](parameters.md) |
| Static inputs | Integration, held stable while the core runs (cheri_pmode_i can also be switched by software) | **kudu_top** input pins: cheri_pmode_i, boot_addr_i, hart_id_i | [Static inputs](static-inputs.md) |
| Run-time controls | Any time, by machine-mode software | The **cpu_ctrl** CSR (0x7C0) | [cpu_ctrl CSR](cpu-ctrl.md) |

The levels combine. A feature that is not built in cannot be enabled at run
time; for example, **cpu_ctrl.dcache_en** is writable only when
**CFG.DCacheEn** = 1, and temporal safety is active only when the CHERIoTEn
parameter, the cheri_pmode_i input and **cpu_ctrl.tsafe_en** are all 1.

```mermaid
flowchart LR
  P["Top-level parameters<br/>CHERIoTEn, CFG, ..."] --> S["Static inputs<br/>cheri_pmode_i, boot_addr_i, hart_id_i"]
  S --> C["cpu_ctrl CSR<br/>run-time enables"]
```
