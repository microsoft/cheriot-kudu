# MULT pipeline

The MULT pipeline (mult_pipeline) runs the multi-cycle and timing-critical
operations that do not fit in a single ALU stage. There is one MULT pipeline,
fed from either IR slot, and it accepts at most one instruction per cycle. It
never raises an exception.

## Instructions

| Group | Instructions | Unit |
|---|---|---|
| Multiply (**RV32M**) | MUL, MULH, MULHSU, MULHU | Pipelined multiplier |
| Divide (**RV32M**) | DIV, DIVU, REM, REMU | Iterative divider |
| CHERIoT bounds | CSetBounds, CSetBoundsExact, CSetBoundsImm, CSetBoundsRoundDown, CRRL (CRepresentableLength), CRAM (CRepresentableAlignmentMask) | Two-stage bounds logic |
| CHERIoT jump | CJALR (JALR in CHERIoT mode) | PCC and link-capability logic |

## Structure

```mermaid
flowchart LR
  IN[Issue / EX1] --> MUL1[Multiplier<br/>stage 1]
  IN --> DIV[Divider<br/>start]
  IN --> SB1[Bounds prep<br/>prep_bound_req]
  IN --> CJ1[CJALR: new PCC,<br/>MIE update,<br/>link capability]
  MUL1 --> EX2[EX2<br/>select result]
  DIV -->|iterates| EX2
  SB1 --> SB2[set_bounds] --> EX2
  CJ1 --> SA[set_address] --> EX2
  EX2 --> WB[WB register] --> OUT[Commit and<br/>forwarding]
```

| Stage | Work |
|---|---|
| EX1 (issue cycle) | Decode; start the multiplier or divider; first half of CSetBounds* (prep_bound_req); CJALR updates PCC and MIE |
| EX2 | Multiplier result; divider iterations; second half of CSetBounds* (set_bounds or set_bounds_rndn); CJALR link set_address |
| WB | Result register, sent to the committer and forwarded to the issuer |

EX2 moves to WB when its operation is done and WB is free. Every operation
except divide is done in its first EX2 cycle, so the pipeline accepts a new
instruction every cycle until a divide arrives.

## Multiplier

- A 33 × 33 signed multiplier, so the same array serves the signed, unsigned
  and mixed-sign forms. MUL returns the low 32 bits; MULH* return the high 32.
- Pipelined across EX1 and EX2: one multiply can start every cycle, and the
  result is ready in EX2.
- The default build uses an in-house Wallace-tree multiplier with one pipeline
  register. **UseDWMult** = 1 uses the Synopsys DesignWare DW_mult_pipe
  (2 stages) instead.

## Divider

- A long-division divider, derived from Ibex, producing one quotient bit
  per cycle. From issue to the WB stage a divide takes about 38 cycles
  (operand sign handling, 32 iteration steps, sign correction), against 2 for
  a multiply.
- The divider is not pipelined. While a divide is in EX2 the MULT pipeline
  is not ready, so later MULT instructions wait. ALU and LS instructions can
  still issue, but they cannot commit past the divide, so the pipelines and
  the scoreboard soon fill.
- Division by zero finishes early and returns the RISC-V results (quotient
  all ones, remainder = dividend). When **cpu_ctrl.data_ind_timing** = 1 the
  shortcut is disabled and every divide takes the full time
  ([cpu_ctrl CSR](../config/cpu-ctrl.md)).
- A flush aborts a divide in progress.

## CSetBounds* family

Setting bounds requires computing a representable exponent and rounding the
bounds, which is too slow for one ALU stage. The work is split:

- **EX1**: prep_bound_req computes the bounds-request context from cs1 and the
  requested length (rs2, or the 12-bit unsigned immediate for CSetBoundsImm).
- **EX2**: set_bounds (or set_bounds_rndn for CSetBoundsRoundDown) produces
  the new capability. The result's tag is cleared if the requested bounds are
  outside cs1's bounds, if cs1 is sealed, or, for CSetBoundsExact, if the
  bounds cannot be represented exactly. CRRL and CRAM use the same logic, returning the
  representable length or the alignment mask.

## CJALR

In CHERIoT mode the issuer sends JALR to both the branch unit and the MULT
pipeline, and IR1 is not issued in the same cycle (see
[Special cases](issuer.md#special-cases)). In the MULT pipeline:

- **EX1**: PCC is set to the unsealed cs1 (cjalr_pcc_set). mstatus.MIE is
  set or cleared if cs1 is an interrupt-enabling or interrupt-disabling
  sentry. The link capability is derived from PCC and the next PC; when rd is
  ra it is sealed as a backward sentry recording the current MIE.
- **EX2**: set_address finalises the link capability, which is written to rd.

The branch unit resolves the jump target and the misprediction. It also
checks cs1's tag, seal type and execute permission in the issue cycle; a
violation is an issue-time exception (when **CJALRErrEn** = 1), so the
instruction never enters the MULT pipeline. The bounds of the new PCC are
checked when fetching from it.

## Flow control, forwarding and WAW

- Ready (multpl_rdy) when EX2 is empty, or its operation is done and WB can
  accept.
- Results are forwarded only from the WB register (not from EX2), two cycles
  after issue for single-cycle-EX2 operations.
- A younger writer to the same register cancels forwarding and clears wrsv, as
  in the [ALU pipelines](alu-pipeline.md#forwarding-and-waw).

## Configuration

| Item | Effect |
|---|---|
| **CFG.RV32M** | When 0, multiply and divide instructions are illegal (the hardware is still built) |
| **UseDWMult** | Use the DesignWare multiplier |
| **CHERIoTEn** / **cheri_pmode_i** | Build or enable the CSetBounds* and CJALR paths; in RV32 mode JALR goes to an ALU |
| **cpu_ctrl.data_ind_timing** | Fixed-time divide |
