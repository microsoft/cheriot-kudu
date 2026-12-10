# Random tests (TestRIG)

[TestRIG](https://github.com/CHERIoT-Platform/TestRIG/tree/dii-read-from-file)
generates random instruction sequences with the QuickCheck VEngine
(QCVEngine), runs them on the CHERIoT Sail model and replays the resulting
ELFs on Kudu in DII mode; the two RVFI streams are compared packet by
packet. The Kudu-specific plan is
[sim/testplan/TestRIG.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/TestRIG.md).

## Templates

Counts from the 2026-11-26 coverage campaign (each × 100 outer runs):

| Template | Sail | Content | Cases × instructions |
|---|---|---|---|
| caprandom | CHERIoT | Random ALU, capability, load/store and jump instructions | 100 × 1000 |
| caparith | CHERIoT | Capability arithmetic: bounds, exponents, permissions, otypes | 10 × 20000 |
| caprevoke | CHERIoT | Capability loads with a randomised revocation-bitmap neighbourhood | 10 × 10000 |
| rv32mem | RV32 | RV32IM/A arithmetic and memory | 10 × 10000 |
| strrandom | CHERIoT | Structured programs with subroutines, calls and returns | 10 × 3000 |
| capauth | CHERIoT | Loads/stores through capabilities with random tag, bounds, permissions, otype and address | 10 × 10000 |
| capjump | CHERIoT | Capability jumps with varied permissions, bounds and sentry types | 30 × 10000 |
| ctxmix | CHERIoT | Dense mixed windows for the pipeline-context crosses | 30 × 10000 |
| rv32ctxmix | RV32 | RV32IMAC counterpart of ctxmix, with AMOs and jump pairs | 20 × 10000 |
| random, compressed | RV32 | Generic RV32 and RVC templates, PMODE=0 campaigns only (unconstrained addresses, so kept short) | 30 × 1000 |

Since the per-mode coverage split (2026-12), each template runs 25 invocations
per mode into separate p1 (PMODE=1), p0 (PMODE=0) and rv32 (simv32) databases;
the RV32-Sail templates feed p0 and, for rv32mem and rv32ctxmix, rv32.

The local flow runs the QCVEngine binary installed in $CHERIOT_TOOLS (Docker
runs the image's copy), not the source tree: rebuild it after a template
change, or the run stops with "Unknown template label".

## What TestRIG cannot reach

- **No interrupts, debug requests or bus errors**: Sail does not model them.
  Those come from stress_rand and the directed tests.
- **No A extension in CHERIoT Sail**: AMO coverage in CHERIoT mode comes only
  from stress_rand and directed tests; rv32mem and rv32ctxmix cover AMOs in
  RV32 mode.
- **Single machine-mode trap handler** that resumes at mepc + 4, with x15
  reserved.
- **Prefix comparison**: a case proves only that the first +RVFI_MAX packets
  matched.

Relaxed comparison rules and per-template limits are in TestRIG.md §3.2 and
§3.3.

## Context-cross tests and results

Two tests target the x_s0_s1 and x_ir_special_ex context crosses
(TestRIG.md §4): rv32ctxmix and the self-checking stress_rand ctxwin
category. The 2026-11-27/28 runs (400 rv32ctxmix cases, 160 ctxwin runs) all
passed and reduced the holes from 680 to 76 (x_s0_s1) and from 1499 to 987
(x_ir_special_ex). The merged coverage figures are in TestRIG.md §5 and on
the [Coverage](../coverage/index.md) page.
