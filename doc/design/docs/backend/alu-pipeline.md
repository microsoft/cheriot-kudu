# ALU pipelines

Kudu has two identical ALU pipelines (alu_pipeline), so two ALU
instructions can issue in the same cycle:

| Instance | Takes instructions from |
|---|---|
| ALU0 | IR slot A |
| ALU1 | IR slot B |

Each pipeline accepts one instruction per cycle, completes it in one stage,
and never raises an exception.

## Instructions

| Group | Instructions |
|---|---|
| RV32I | LUI, AUIPC, register-immediate and register-register arithmetic, logic, shifts and compares |
| Bit manipulation (**RV32B**) | Zba (shNadd), Zbb (andn/orn/xnor, clz/ctz/cpop, min/max, sext, zext.h, rol/ror, orc.b, rev8), Zbc (clmul, clmulh, clmulr), Zbs (bclr, bext, binv, bset) |
| Jumps | The link value of JAL, and of JALR in RV32 mode. The jump itself is resolved by the branch unit in the issuer, which issues together with the ALU. |
| CHERIoT, single cycle | AUIPCC, AUICGP, CAndPerm, CClearTag, CGetAddr, CGetBase, CGetHigh, CGetLen, CGetPerm, CGetTag, CGetTop, CGetType, CIncAddr, CIncAddrImm, CMove, CSeal, CUnseal, CSetAddr, CSetEqualExact, CSetHigh, CSub, CTestSubset |

Conditional branches do not use an ALU; the branch unit resolves them in the
issue stage. In CHERIoT mode JALR (CJALR) goes to the
[MULT pipeline](mult-pipeline.md) instead, and CSetBounds*, CRRL and CRAM also
go to MULT. CSpecialRW goes to the [LS pipeline](load-store.md).

## Structure

```mermaid
flowchart LR
  IN[Issue / EX1<br/>operands from<br/>RF or forwarding] --> DEC[alu_decoder]
  DEC --> RV[rv32_alu]
  IN --> CA[cheri_alu]
  RV --> CA
  RV --> WBR[WB register]
  CA --> WBR
  WBR --> SA[CHERIoT result<br/>finish]
  SA --> OUT[Commit and<br/>forwarding]
```

**EX1 (issue cycle).**

- alu_decoder selects the operator, operands (register, PC, immediate) and
  immediate format. AUIPC uses the CHERIoT immediate format in CHERIoT mode.
- rv32_alu produces the integer result. For JAL/JALR this is the link
  address, PC + 2 or PC + 4.
- cheri_alu (CHERIoT builds only) computes the capability result from cs1,
  cs2 and the rv32_alu result. For JAL it derives the link capability from
  PCC; when rd is ra the link is sealed as a backward sentry that records the
  current mstatus.MIE.

**WB.** The integer result and the intermediate capability result are
registered. For instructions that change a capability's address (JAL link,
CIncAddr, CSetAddr and similar), the final representability step
(set_address_lite) runs after the WB register. The WB output goes to the
committer and is also a forwarding source.

The module also has an optional EX2 stage (parameter SingleStage = 0). It is
not used: kudu_top always builds the single-stage version, and the CHERIoT
result path supports only that version.

## Flow control

The pipeline is ready (alupl_rdy) when its WB register is empty or the
committer is taking the WB result in the same cycle. A commit stall therefore
stalls the ALU one instruction deep. A flush clears the WB register.

## Forwarding and WAW

- The WB result is forwarded to the issuer one cycle after issue. The 32-bit
  fwd_act mask, which marks the registers with a forwardable result, comes
  straight from flops for timing.
- If the issuer issues a younger instruction that writes the same register, the
  WB entry stops forwarding, and its wrsv flag is cleared so that committing it
  does not release the newer register reservation. See
  [Operand forwarding](issuer.md#operand-forwarding) and
  [WAW](issuer.md#waw-write-after-write).

## Configuration

| Item | Effect |
|---|---|
| **CHERIoTEn** | Builds cheri_alu. Without it, all CHERIoT instructions are illegal. |
| **cheri_pmode_i** | When 0, CHERIoT opcodes are illegal and AUIPC/JAL produce plain 32-bit results |
| **CFG.RV32B** | Builds the bit-manipulation operations. When 0 they are illegal. |
