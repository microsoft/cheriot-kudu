# Micro-architecture overview

Kudu is a dual-issue microcontroller implementing **RV32 with CHERIoT
capability extensions**. The core targets secure embedded systems while
improving performance relative to earlier designs (cheriot-ibex, etc).

## Execution model

| Property | Description |
|---|---|
| Issue | In-order |
| Execution | Parallel pipelines |
| Commit | In-order |
| Issue width | 2 |
| In-flight instructions | Up to 8 (scoreboard depth) |

## Pipeline overview

```mermaid
flowchart LR
  IF[IF<br/>fetch + predict] --> IR[IR<br/>buffer + decode]
  IR --> ISS[ISSUE / EX1<br/>hazards, dispatch,<br/>early execution]
  ISS --> EX2[EX2<br/>LS and MULT only]
  ISS --> WB[COMMIT / WB]
  EX2 --> WB
```

| Stage | Description |
|---|---|
| IF | Instruction fetch and branch prediction |
| IR | Instruction buffering and decoding |
| ISSUE/EX1 | Hazard detection and dispatch; early execution stage |
| EX2 | Later execution stage |
| COMMIT | Architectural state update |

!!! note "Stage count depends on the configuration"
    The diagram above is the conceptual pipeline. The number of register
    stages in the front end (IF and IR) is selected at build time, giving a
    4-, 5- or 6-stage pipeline. See
    [Pipeline configurations](configurations.md).

## Execution resources

| Unit | Stages | Function |
|---|---|---|
| [ALU0](../backend/alu-pipeline.md) | EX1 | Integer, bit-manipulation and single-cycle CHERIoT operations; link writes of JAL/JALR. Takes instructions from IR slot A. |
| [ALU1](../backend/alu-pipeline.md) | EX1 | As ALU0, for IR slot B |
| [LS](../backend/load-store.md) | EX1, EX2 | Loads, stores, LR/SC, CSR and SCR accesses; optional data cache; capability-load revocation check (TRVK) |
| [MULT](../backend/mult-pipeline.md) | EX1, EX2 | Multiply/divide, CSetBounds*, and CJALR in CHERIoT mode |
| Branch unit | Issue | Resolves branches, JAL and JALR and checks CJALR targets, in the issue cycle |
| Complex unit | Issue | Sequences AMO instructions through the LS pipeline |

See [Unsupported features](unsupported.md) for what Kudu does not
implement, such as PMP.

## Design goals

- Maintain simple pipeline semantics.
- Support capability safety efficiently.
- Keep the hardware small and verifiable.
