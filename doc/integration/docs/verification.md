# Verification status

This page summarises what the verification covers, from an integrator's
point of view. The
[verification document](https://microsoft.github.io/cheriot-kudu/dv/) has
the details; its [Status](https://microsoft.github.io/cheriot-kudu/dv/status/)
page is the dated snapshot.

## What has been verified

| Item | Verified | Less verified or not verified |
|---|---|---|
| Configuration | **KuduCfg1** with the generic multiplier, in both the CHERIoTEn = 1 and CHERIoTEn = 0 builds (the coverage campaign uses the CHERIoTEn = 1 build only) | KuduCfg2, KuduCfg3, UseDWMult = 1, and every custom field value |
| Modes | cheri_pmode_i = 1 and 0, tied off | Run-time switching of cheri_pmode_i (directed tests only) |
| Bus timing | See [Bus timing that has been verified](interfaces/index.md#bus-timing-that-has-been-verified) | Longer wait states than those listed |
| Memory map | Default early-load and dcache decoders | KUDU_CUSTOM_ADDR_DECODE |
| Methods | Trace comparison against cheriot-sail and cheriot-ibex, functional and code coverage, fv1 assertion proofs, fv2 end-to-end proof | |

A custom configuration that changes only the SoC fields of KuduCfg1
(HeapBase, TSMapSize, RALimitLo/Hi, DmHaltAddr, DmExcAddr; see
[Configuration](config.md#soc-fields)) changes addresses and table sizes, not
logic structure, so it stays close to what was verified. Changing any other
field moves the build away from the verified one.

## Integration rules found by verification

Three behaviours of the core need to be handled by the SoC. They are
described where they apply, and tracked in the DV document under
[Integration issues](https://microsoft.github.io/cheriot-kudu/dv/bugs/integration/):

| ID | Rule | Page |
|---|---|---|
| INT-1 | Hold interrupt lines until software acknowledges them at the source. | [Interrupts and debug](irq-debug.md#int-1-hold-interrupt-lines-until-acknowledged) |
| INT-2 | Hold debug_req_i until the hart has halted. | [Interrupts and debug](irq-debug.md#int-2-hold-debug_req_i-until-the-hart-has-halted) |
| INT-3 | The word above the early-load region must also be free of read side effects. | [Memory map](memory-map.md#int-3-the-word-above-the-region) |

## Open bugs

See [Bugs and issues](https://microsoft.github.io/cheriot-kudu/dv/bugs/) for
the current list. At the time of writing, the open bugs are KUDU-019
(minstret never increments) and KUDU-042 (mstatush not implemented). Neither
affects the bus interfaces.

## Verifying the integration

The core's own verification uses its testbench memory models. Check the SoC
side of each interface in the SoC's own environment:

- Run software from every memory the core fetches or loads from, including
  the boot and debug ROMs, with the bus wait states the SoC can produce.
- Check the [integration checklist](index.md#integration-checklist) items,
  in particular tag handling on every write, atomics, the revocation map
  read latency and the interrupt and debug request handshakes.
- Simulate with the RVFI define and the tracer files
  ([Files and build](files-build.md#simulation)). The core then writes
  trace_kudu_core.log, which can be compared with a run of the same
  software on cheriot-sail to locate a divergence.
- Add bus protocol assertions on the SoC side of the fetch, data and
  revocation map interfaces, based on the rules in
  [Bus interfaces](interfaces/index.md#common-rules).
