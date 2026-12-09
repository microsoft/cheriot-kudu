#!/usr/bin/env python3
# Parse + elaborate kudu RTL + Sail spec + fv2 harness with pyslang.
# Run it with the Python of $E2E_TOOLS/pyenv (spec_build/setup_tools.sh), which
# has the pinned pyslang (spec_build/toolchain/requirements.txt).
import os, sys
import pyslang
from pyslang import driver as sd

SUPER = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
T = os.environ.get("E2E_TOOLS") or os.environ.get("T")
if not T:
    sys.exit("check_pyslang.py: set E2E_TOOLS (fv2/SPEC.md §7)")
RTL = SUPER + "/rtl"
FV2 = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# -DE2E_IERR (instruction-bus errors) needs the spec with fetch_bus_err.
# -DE2E_DERR (data-bus errors) needs the spec with data_rd_err/data_wr_err.
# -DE2E_RV32 (Kudu with CHERIoTEn=0) needs the plain RV32 spec, no CHERIoT
# define (super_pkg 32-bit registers) and rv32_types.sv instead of ext_bounds.sv.
# -DE2E_PMODE0 (CHERIoT build, cheri_pmode_i = 0) uses the same spec and harness
# switch (E2E_RV32 is added) but keeps the CHERIoT define.
PM0 = "-DE2E_PMODE0" in sys.argv[1:]
RV32 = PM0 or "-DE2E_RV32" in sys.argv[1:]
SPEC = T + "/upstream_spec/" + ("out_rv32" if RV32 else
                                "out_derr" if "-DE2E_DERR" in sys.argv[1:] else
                                "out_ierr" if "-DE2E_IERR" in sys.argv[1:] else "out")

rtl_files = """cheri_pkg csr_pkg super_pkg kudu_cfg_pkg dual_fifo stage_fifo wt_fifo
waw_tracking_fifo regfile ir_decoder ir_stage issuer fetch_fifo64 prefetch_buffer64
compressed_decoder if_stage alu_decoder rv32_alu cheri_alu alu_pipeline
load_store_unit lsu_if dcache cheri_trvk_stage ls_pipeline multdiv32 mult_pipeline
committer branch_unit branch_predict ibex_counter ibex_csr cs_registers cmplx_unit
kudu_top""".split()

files = [f"{RTL}/{f}.sv" for f in rtl_files] + [
    f"{SPEC}/ibexspec.sv",
    f"{FV2}/spec/stub.sv",
    f"{SPEC}/extracted.sv",
    f"{FV2}/spec/rv32_types.sv" if RV32 else f"{FV2}/spec/ext_bounds.sv",
    f"{FV2}/spec/cheri.sv",
    f"{FV2}/spec/spec_api.sv",
    f"{FV2}/check/top.sv",
]
incs = [RTL, f"{T}/src/sail/lib/sv", SPEC, f"{FV2}/spec", f"{FV2}/check"]

args = ["slang", "--single-unit", "-DSYNTHESIS=1"] + ([] if RV32 and not PM0 else ["-DCHERIoT=1"]) + ["-DKUDU_FORMAL_RTL=1",
        "--top", "kudu_e2e_top", "--error-limit=1000", "--allow-hierarchical-const", "--allow-genblk-reference",
        "--ignore-unknown-modules"]
# extra defines from the command line, e.g. -DE2E_LIVE -DE2E_LIVE_NATIVE (stage 3)
args += [a for a in sys.argv[1:] if a.startswith("-D")]
if PM0 and "-DE2E_RV32" not in args:
    args.append("-DE2E_RV32")
args += [f"-I{i}" for i in incs] + files

d = sd.Driver(); d.addStandardArgs(); d.setTerminalColorsEnabled(False)
if not d.parseCommandLine(" ".join(args)):
    sys.exit("bad command line")
if not d.processOptions():
    sys.exit("bad options")
if not d.parseAllSources():
    print("parse failed")
comp = d.createCompilation()
diags = comp.getAllDiagnostics()
eng = pyslang.DiagnosticEngine(comp.sourceManager)
cl = pyslang.TextDiagnosticClient()
eng.addClient(cl)
show_all = "--all" in sys.argv
n_err = n_fv2 = n_fv2_err = 0
for x in diags:
    sev = eng.getSeverity(x.code, x.location)
    is_err = sev in (pyslang.DiagnosticSeverity.Error, pyslang.DiagnosticSeverity.Fatal)
    fn = str(comp.sourceManager.getFileName(x.location))
    mine = "/fv2/" in fn
    n_err += int(is_err)
    n_fv2 += int(mine)
    n_fv2_err += int(mine and is_err)
    if show_all or mine or is_err:
        eng.issue(x)
print(cl.getString(), end="")
print("-" * 70)
print("total diagnostics: %d, errors: %d, fv2 diagnostics: %d (fv2 errors: %d)"
      % (len(diags), n_err, n_fv2, n_fv2_err))
print("PYSLANG_RESULT:", "PASS" if n_err == 0 else "FAIL")
sys.exit(0 if n_err == 0 else 1)
