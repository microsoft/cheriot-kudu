# IR stage

The IR stage buffers instructions between fetch and issue and performs
instruction decoding.

## Structure

```mermaid
flowchart LR
  IF[IF stage] --> S0[S0 FIFO] --> DEC[Decoder] --> S1["S1 FIFO (IR0 / IR1)"] --> ISS[Issuer]
```

Depending on **IrStageBypass**, the S0 FIFO can be write-through and the S1
register can be removed; see
[Pipeline configurations](../architecture/configurations.md).

## Functions

- Decode instructions.
- Decouple fetch from execution.
- Maintain dual-issue bandwidth.
- Absorb branch bubbles.
- Pre-read the register file for instruction operands.

## IR registers

| Entry | Description |
|---|---|
| IR0 | Oldest instruction |
| IR1 | Next instruction |

IR0 has priority during issue.
