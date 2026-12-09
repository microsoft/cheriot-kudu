# Block proofs and mutation

## Block proofs used by fv2

The fv2 harness assumes some datapath results (fv2/METHOD.md §3 lemmas) and builds Kudu
without the dcache. These are covered by separate block proofs:

| Block | Document | What is proven |
|---|---|---|
| Data cache | [fv2/dcache/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/dcache/README.md) | dcache alone: coherent with memory and forwards only correct load data. Two ls_pipeline copies with and without the dcache: the dcache never suppresses or changes a memory access or other output, forwarded data are never stale, OBI requests are stable |
| Multiplier | [fv2/mult/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/mult/README.md) | Env_MulLemma: Conformal LEC of the partial-product and Wallace-tree datapath against a*b (four variants covering all inputs), JasperGold pipeline proofs (mulpipe), and the spec-side product width (mulnarrow) |
| Divider | fv2/div (divfv.tcl, udiv_z3.py) | Env_DivLemma: RTL half by a JasperGold proof and z3; Sail half by inspection |

## Mutation testing

[fv2/mut/README.md](https://github.com/microsoft/cheriot-kudu/blob/main/fv2/mut/README.md)
describes the mutation batches that check the harness catches injected bugs
(fv2/METHOD.md §5; results in fv2/RESULTS.md §15):

| Batch | Content |
|---|---|
| batch1 | Plain-RV32 and CHERIoT bugs |
| batch2 | CHERIoT and interrupt bugs |
| fetch | A fetch_fifo64 lane bug |
| batch3 | Reversed fixes of real KUDU bugs |
| batch4 | Reversed KUDU fixes that need the bus-error or revocation models |

Each mutant is a mut.diff against rtl/ plus a per-mutant mut.tcl; the driver
is run_mutant.sh. A mutant that is not caught must be explained (for
example, batch 3 found k001 and k013 dormant because they lie outside the
harness assumptions).

## Liveness mutants

Stage 3 also has deadlock mutants (fv2/flow/stage3_live_mut.tcl); every one
must be killed for the liveness exit criterion.
