# CHERIoT-Kudu

CHERIoT-Kudu is a 32-bit RISC-V microcontroller core under development at
Microsoft. It implements RV32 with the CHERIoT capability extensions and
targets secure embedded systems, with higher performance than earlier
CHERIoT cores such as cheriot-ibex.

## Feature highlights

| Feature | Description |
|---|---|
| Pipeline | Configurable 4, 5 or 6 stages (see [Pipeline configurations](architecture/configurations.md)) |
| Issue | In-order, dual-issue |
| ISA | RV32IMAC, Bitmanip (Zba, Zbb, Zbc, Zbs); RV32E-based (x0–x15) in CHERIoT mode |
| Security | CHERIoT capability support, compatible with cheriot-ibex |
| Modes | RV32 mode and CHERIoT mode, selected by the cheri_pmode_i input without rebuilding |
| Performance | CoreMark 5.25/MHz (KuduCfg1, RV32 mode, GCC 12.2 -Ofast with Zba/Zbb/Zbc/Zbs, zero-wait-state memory) |

## Block diagram

![CHERIoT-Kudu block diagram](img/Kudu_block_diagram.svg)

## How this document is organised

- **Micro-architecture overview**: the execution model, the conceptual pipeline and the
  build-time pipeline configurations.
- **Front end**: instruction fetch, branch prediction, the ALT fall-through
  buffer, alignment and the IR (decode) stage.
- **Back end**: the issuer, scoreboard and commit logic, and the load/store
  pipeline.
- **CHERIoT support**: how capabilities are represented, forwarded, checked and
  revoked.
- **Core configuration**: build-time parameters, static input pins and the
  cpu_ctrl run-time control register.

## Related resources

- Integration guide: [microsoft.github.io/cheriot-kudu/integration](https://microsoft.github.io/cheriot-kudu/integration/)
- Verification document: [microsoft.github.io/cheriot-kudu/dv](https://microsoft.github.io/cheriot-kudu/dv/)
- Testbench and simulation guide: [microsoft.github.io/cheriot-kudu/sim](https://microsoft.github.io/cheriot-kudu/sim/)
- Repository: [github.com/microsoft/cheriot-kudu](https://github.com/microsoft/cheriot-kudu)
- FPGA emulation platform: [cheriot-safe](https://github.com/microsoft/cheriot-safe)
