# Integration issues

[integration_issues.md](https://github.com/microsoft/cheriot-kudu/blob/main/sim/testplan/integration_issues.md)
lists core behaviour that the design owner has waived, provided that the
SoC integrator meets a requirement. Each entry gives the requirement, what
goes wrong when it is violated, and the evidence. All entries are to be
added to the integration manual.

| ID | Area | Requirement | Source | Waived |
|---|---|---|---|---|
| INT-1 | Interrupts | Interrupt lines stay asserted until acknowledged at their source | KUDU-072 | 2026-11-14 |
| INT-2 | Debug | debug_req stays asserted until the hart is halted | KUDU-073 | 2026-11-14 |
| INT-3 | Memory map | The first word above the early-load region is side-effect-free to read | FV, AssertEarlyLoadSplitInRegion | 2026-11-15 |

## How verification honours these rules

- The testbench's random interrupt and debug-request generators keep a line
  raised until it is acknowledged (see [Testbench](../env/testbench.md)).
- The fv2 harness assumes interrupt lines are held (Env_IrqHeld) and has no
  debug requests.
- The fv1 fcov flow reports AssertEarlyLoadSplitInRegion as its only
  expected counterexample, waived by INT-3.
- The directed tests rtl_bug_irq_withdraw (KUDU-072) and
  rtl_bug_dbg_req_withdraw (KUDU-073) still reproduce the waived behaviour on
  a testbench that withdraws the request; they report DEFER, not FAIL.
