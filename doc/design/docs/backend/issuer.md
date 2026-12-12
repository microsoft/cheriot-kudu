# Issuer

Kudu uses the following execution model:

- **In-order issue**
- **Out-of-order execution**
- **In-order commit**

Instructions are issued in program order. At most **two instructions** may be
issued per cycle.

Issue is allowed when:

- the required execution pipeline is available,
- no hazards exist, and
- scoreboard entries are available.

## Hazard detection

The issue stage checks several types of hazards.

### RAW (read after write)

Occurs when an instruction reads a register that is written by an earlier
instruction.

Resolution methods:

- Operand forwarding
- Pipeline stall

### WAR (write after read)

WAR hazards are prevented automatically because instructions issue in program
order.

### WAW (write after write)

Multiple writes to the same register may be in flight in different
pipelines. Kudu does not stall for this (AllowWaW = 1). When a later
instruction that writes the same register issues, the issuer broadcasts a
WAW action, and every pipeline still holding an older result for that
register stops forwarding it. Consumers therefore always see the newest
value. The register file itself ends up correct because writes happen in
commit (program) order.

### Capability-load reservation

In CHERIoT mode with temporal safety on, a capability load (CLC) also
reserves its destination register until the revocation check (TRVK) has
finished. Later instructions that read or write that register wait. See
[CHERIoT support](../cheriot/cheriot-support.md#capability-load-filtering).

## Operand forwarding

Forwarding lets instructions use results before they are written to the
register file.

| Source | Forwarded from |
|---|---|
| ALU0, ALU1 | WB register (one cycle after EX1) |
| MULT | WB register |
| LS | Data-cache hits only (when DCacheEn = 1). Other loads are not forwarded; consumers wait for the register-file write. |

Forwarded values are muxed in the issuer, and capability tags are cleared
on the fly if a revocation check hits the same register.

## Branch resolution

Branches, JAL and JALR are resolved by the branch unit in the issue cycle,
to minimise the mispredict penalty. A mispredict redirects fetch and
flushes the front end. A mispredicted IR0 also cancels IR1. If the branch
had an [ALT](../frontend/fetch.md#alternate-path-alt) entry, its
fall-through instructions are restored from it.

## Exceptions

| Stage | Examples |
|---|---|
| Issue | Illegal instructions, fetch errors, PCC (fetch) bounds/permission faults, CJALR target faults |
| Commit | Load/store faults (bus errors, CHERIoT checks), illegal CSR accesses. Only the LS pipeline reports commit-time errors. |

The processor maintains precise exceptions by committing instructions in
order.

## Special cases

Some events cannot go through the normal dual-issue path. The issue control
state machine handles them one at a time, in IR0 only, and does not apply
the usual hazard and backpressure checks. If several are pending, the
highest-priority one wins (special_case_e in super_pkg.sv):

| Priority | Case | Trigger | Action |
|---|---|---|---|
| 1 | EXEC (commit) | Exception reported by the committer (cmt_err_i) | Flush; jump to mtvec, or DmExcAddr in debug mode |
| 2 | DEBUG | Debug request; EBREAK when dcsr.ebreakm/ebreaku is set; trigger (breakpoint) match; end of a single step. Not taken in debug mode. | Enter debug mode at DmHaltAddr |
| 3 | EXEC (issue) | IR0 error: illegal instruction, fetch error, CHERI register/permission/bounds/ASR violation, CJALR target-check error (when CJALRErrEn = 1), DRET outside debug mode, MRET outside M mode, WFI in U mode with mstatus.TW set | Jump to mtvec, or DmExcAddr in debug mode |
| 4 | IRQ | Pending interrupt that is enabled (mstatus.MIE, or U mode). Not taken in debug mode or while single-stepping. | Jump to mtvec (direct mode only) |
| 5 | SYSCTL | ECALL, EBREAK, MRET, DRET, FENCE.I, WFI; CSR writes to mstatus or mie; any CSR instruction that accesses [cpu_ctrl](../config/cpu-ctrl.md), minstret or minstreth, including reads | Issue alone. ECALL, EBREAK, MRET, DRET and FENCE.I redirect fetch; WFI sleeps. |
| 6 | CMPLX | AMO read-modify-write instruction (RV32A = 1). LR/SC are issued normally through the LS pipeline. | Issue alone to the complex-instruction unit |
| 7 | STEP | Single-step (dcsr.step) outside debug mode | Issue one instruction alone, then enter debug (case 2) |

The [control state machine](#control-state-machine) handles each case.

!!! note "IR1 and serialisation"
    IR1 is never issued in the same cycle as a special case. If IR1 itself
    is special (an error, a system instruction, an AMO or a breakpoint
    match), it waits until it moves into IR0. IR1 is also held while
    single-stepping. CJALR is **not** a special case. In CHERIoT mode, a
    JALR/CJALR in IR0 only stops IR1 issuing in the same cycle. Its
    target-check error is an ordinary issue-time exception (EXEC).


## Control state machine

The issue control FSM (ctrl_fsm_cs in issuer.sv; states ctrl_fsm_e in
super_pkg.sv) decides whether the issuer is issuing normally, handling a
[special case](#special-cases), or recovering from a commit error.

| State | Duration | What happens |
|---|---|---|
| RESET | Until reset is released | Fetch is disabled. |
| BOOT_SET | 1 cycle | Redirects fetch to the boot address, then goes to DECODE. |
| **DECODE** | Most of the time | **Normal issue.** Up to two instructions per cycle, subject to the hazard and backpressure checks. Branch mispredictions redirect fetch from here. |
| WAIT_CMT0 | Until drained | A special case is pending in IR0. Normal issue stops until the scoreboard FIFO is empty and no TRVK check is outstanding. |
| ISSUE_SPECIAL | 1 cycle | Handles the special case. |
| WAIT_CMPLX | Until the AMO is done | The complex-instruction unit runs the AMO. |
| WAIT_FINAL | Until drained | Waits until the special instruction has committed and no TRVK check is outstanding. |
| SLEEP | Until wake-up | Entered after WFI. Fetch is disabled. |
| CMT_FLUSH | 1 cycle | Handles a commit error; see [Commit-error flush](#commit-error-flush). |
| WAIT_TRVK | Until no TRVK is outstanding | Completes the commit-error flush. |

### Normal issue and special cases

<svg class="fsm" viewBox="0 0 500 425" role="img" aria-label="Issue control state machine: normal issue and special cases">
<defs><marker id="fsm-arrow" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor"/></marker></defs>
<path class="edge" d="M270,65 V110"/><text class="lbl" x="280" y="92">special case</text>
<path class="edge" d="M270,148 V195"/><text class="lbl" x="280" y="176">drained</text>
<path class="edge" d="M240,233 L165,285"/><text class="lbl" x="196" y="250" text-anchor="end">AMO</text>
<path class="edge" d="M270,233 V375"/>
<path class="edge" d="M165,323 L238,375"/>
<path class="edge" d="M300,233 L395,285"/><text class="lbl" x="352" y="250">WFI</text>
<path class="edge" d="M420,287 V60 Q420,40 400,40 H357"/><text class="lbl" x="430" y="170">wake-up</text>
<path class="edge" d="M205,395 H60 Q40,395 40,375 V60 Q40,40 60,40 H183"/><text class="lbl" x="48" y="220">drained</text>
<rect class="node main" x="185" y="15" width="170" height="50" rx="25"/><text class="name" x="270" y="32" font-weight="bold">DECODE</text><text class="name" x="270" y="50">(normal issue)</text>
<rect class="node" x="205" y="112" width="130" height="36" rx="18"/><text class="name" x="270" y="130">WAIT_CMT0</text>
<rect class="node" x="190" y="197" width="160" height="36" rx="18"/><text class="name" x="270" y="215">ISSUE_SPECIAL</text>
<rect class="node" x="75" y="287" width="130" height="36" rx="18"/><text class="name" x="140" y="305">WAIT_CMPLX</text>
<rect class="node" x="370" y="287" width="100" height="36" rx="18"/><text class="name" x="420" y="305">SLEEP</text>
<rect class="node" x="205" y="377" width="130" height="36" rx="18"/><text class="name" x="270" y="395">WAIT_FINAL</text>
</svg>

RESET and BOOT_SET lead into DECODE after reset. Commit-error transitions
are not shown; see [Commit-error flush](#commit-error-flush).

1. **Drain (WAIT_CMT0).** Normal issue stops. The issuer waits until every
   earlier instruction has committed (the scoreboard FIFO is empty) and no
   load-capability revocation (TRVK) check is outstanding. A trap or CSR
   update must not affect instructions still in flight.
2. **Act (ISSUE_SPECIAL).** For SYSCTL, CMPLX and STEP, the instruction is
   issued on its own. For EXEC, IRQ and DEBUG, no instruction is issued. If
   the case needs it, fetch is redirected to the target: mtvec, DmHaltAddr,
   DmExcAddr, mepc, depc, or the next PC after FENCE.I.
3. **Complete.** An AMO waits in WAIT_CMPLX until the complex-instruction
   unit is done. WFI waits in SLEEP until an interrupt is pending (whatever
   the value of mstatus.MIE), a debug request arrives, or the core is in
   debug mode or single-stepping. Every other case waits in WAIT_FINAL until
   the special instruction has committed. Then normal issue resumes in
   DECODE.

### Commit-error flush

When the committer reports an error (cmt_err_i), the FSM goes to CMT_FLUSH
from any of these states:

- DECODE
- WAIT_CMT0
- WAIT_CMPLX
- WAIT_FINAL

ISSUE_SPECIAL and SLEEP are entered only after the pipelines have drained,
so no commit error can occur in them.

<svg class="fsm" viewBox="0 0 540 60" role="img" aria-label="Commit-error flush: CMT_FLUSH, then WAIT_TRVK, then DECODE">
<path class="edge" d="M140,30 H178"/>
<path class="edge" d="M300,30 H358"/><text class="lbl" x="304" y="18" font-size="11">no TRVK</text>
<rect class="node" x="10" y="12" width="130" height="36" rx="18"/><text class="name" x="75" y="30">CMT_FLUSH</text>
<rect class="node" x="180" y="12" width="120" height="36" rx="18"/><text class="name" x="240" y="30">WAIT_TRVK</text>
<rect class="node main" x="360" y="12" width="120" height="36" rx="18"/><text class="name" x="420" y="30" font-weight="bold">DECODE</text>
</svg>

- **CMT_FLUSH** (1 cycle) flushes the pipelines and the scoreboard
  (cmt_flush_o), saves the committer's exception cause, and redirects fetch
  to mtvec, or to DmExcAddr in debug mode.
- **WAIT_TRVK** waits until no TRVK check is outstanding, then returns to
  DECODE without going through ISSUE_SPECIAL.
