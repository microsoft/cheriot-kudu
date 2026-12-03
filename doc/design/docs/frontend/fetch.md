# Fetch stage

The fetch front end supplies instructions to the pipeline while hiding memory
latency.

## Components

| Component | RTL | Function |
|---|---|---|
| Fetch address generation | prefetch_buffer64 | Selects the next fetch address: sequential, predicted target, redirect from the issuer, or ALT restart address |
| Fetch FIFO and alignment | fetch_fifo64 | Buffers 64-bit fetch words and extracts up to two 16/32-bit instructions per cycle |
| ALT table | fetch_fifo64 | Saves the fall-through path of predicted-taken branches (see [ALT](#alternate-path-alt)) |
| Branch predictor | branch_predict | Predicts branches, JAL and returns, and redirects fetch |

## Fetch path

```mermaid
flowchart LR
  PC[Fetch address] --> MEM[Instruction memory] --> FIFO[Fetch FIFO] --> AL[Alignment]
  AL --> BP[Branch predictor] --> IR[IR stage] --> ISS[Issuer]
  BP -. predicted target .-> PC
  FIFO -. save fall-through .-> ALT[ALT table]
  ALT -. restore on mispredict .-> FIFO
  ISS -. redirect .-> PC
```

Where the pipeline flops sit along this path depends on the build
configuration; see [Pipeline configurations](../architecture/configurations.md).

## Fetch bandwidth

The front end fetches 64-bit words and passes up to two instructions per cycle
to the IR stage. Compressed (RVC) instructions are expanded in the IF stage or
the IR stage, depending on **IfCompDecEn** / **IrCompDecEn**.

## Branch prediction

Prediction is done on the two aligned instructions, before they enter the IR
stage. When an instruction is predicted taken, fetch is redirected to its
target and the younger instructions in the fetch FIFO are discarded.

| Instruction | Prediction |
|---|---|
| Conditional branch | Dynamic. An *agree* predictor: a 2-bit counter per BHT entry records whether the branch agrees with a static bias (backward taken, forward not taken). |
| JAL | Always taken |
| Return (JALR / C.JR / C.JALR with rs1 = ra and offset 0) | Taken to the current value of ra, when **PredictRA** = 1 |
| Other JALR | Not predicted; resolved at issue |

Branch and JAL targets are computed from the instruction when
**PredictUseBtb** = 0. When it is 1, they are looked up in a branch target
buffer (BTB, **PredictBhtSize** entries) and a 4-entry jump target buffer
(JTB), which shortens the timing path. The tables are updated by the issuer
when branches resolve.

Return-address prediction keeps a shadow copy of ra, updated from the
register-file write ports. Values outside the **RALimitLo**..**RALimitHi**
window are ignored, so a return is never predicted to an address that the
memory system might not handle.

Branches, JAL and JALR are resolved at issue by the branch unit. A
mispredict redirects fetch and flushes the front end.

## Alternate path (ALT)

When a conditional branch is predicted **taken**, the instructions after it
(the fall-through path) have often already been fetched. Without ALT they
are discarded, and if the branch turns out to be not taken they have to be
fetched again. ALT keeps them:

1. **Save.** When the predictor redirects fetch for a taken branch, the
   fetch FIFO contents after the branch (up to three 64-bit words) and the
   next sequential fetch address are copied into a free entry of the ALT
   table. The entry ID travels with the branch through the IR stage.
2. **Resolve.** At issue, the branch unit resolves the branch:
    - **Predicted correctly (taken):** the entry is released.
    - **Mispredicted (actually not taken):** the saved words are restored
      into the fetch FIFO, and fetch restarts from the saved next address.
      The fall-through instructions are available without a new memory
      access, which cuts the mispredict penalty.
3. **Flush.** Any front-end flush (exception, interrupt, other mispredict)
   releases all entries.

| Property | Value |
|---|---|
| Entries | 2 (two predicted-taken branches in flight) |
| Entry contents | Up to three 64-bit fetch words, their error flags, and the next fetch address |
| Used for | Conditional branches only (not JAL or JALR) |
| Build enable | **AltEnable** (also deepens the fetch FIFO by 3 entries) |
| Run-time enable | [cpu_ctrl](../config/cpu-ctrl.md) **alt_en**, and **pdt_en** (ALT works only with prediction on) |

If both entries are busy, a predicted-taken branch simply does not get one.
It works normally, without the shorter mispredict penalty.

KuduCfg2 builds without ALT (AltEnable = 0) to keep the 4-stage fetch path
short. ALT must not be combined with **UnalignedFetch** = 1.

## Run-time control

Prediction (**pdt_en**), ALT (**alt_en**), return-address prediction
(**ra_pdt_en**) and constant-time fetch (**const_fetch**) can be switched at
run time through the [cpu_ctrl CSR](../config/cpu-ctrl.md).
