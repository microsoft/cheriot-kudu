# Pipeline details

## Conceptual pipeline

IF → IR → ISSUE/EX1 → EX2 → COMMIT

## IF stage

Responsible for:

- PC generation
- Branch prediction
- Fetch requests
- Prefetch buffering

See [Fetch stage](../frontend/fetch.md).

## IR stage

Responsible for:

- Instruction decoding
- Operand pre-loading (from the register file)
- CHERIoT fetch checking (PCC-based)
- Debug trigger (breakpoint) matching

Two entries are visible to the issuer:

- **IR0** (older)
- **IR1** (younger)

These feed the issue stage. See [IR stage](../frontend/ir-stage.md).

## ISSUE stage

Performs:

- Register hazard detection
- Pipeline selection
- Forwarding selection
- Scoreboard insertion
- Branch resolution (branch unit)

See [Issuer](../backend/issuer.md).

## Execution stages

Only the LS and MULT pipelines have an EX2 stage. The ALU pipelines have a
single stage (EX1), whose result goes straight to the commit (WB) register.

### EX1

- ALU operations
- Load/store address generation, and early loads
- First cycle of multiply/divide and CSetBounds*; CJALR

### EX2

- Normal (non-early) load/store requests, after the CHERIoT bounds and
  permission checks
- Multiply/divide and CSetBounds* results

## Commit

Writes results back to the register file and resolves error conditions. All
instructions commit in order to preserve precise exceptions. See
[Scoreboard and commit](../backend/scoreboard-commit.md).
