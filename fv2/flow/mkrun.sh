#!/bin/bash
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Instantiate a JasperGold run directory from a flow template (RUNNING.md §2).
# usage: mkrun.sh <template.tcl> <rundir> [mem_GB=80] [timeout_min=1200]
# Needs E2E_TOOLS (or T); JG and E2E_SUBMIT are optional (see below).
# Writes <rundir>/run.tcl (@RUNDIR@ and @FV2@ substituted), empty.init (the
# free initial state of the stage-2 step runs) and go.sh, which submits the
# job to the interactive LSF queue (E2E_IERR, E2E_DERR, E2E_REVOKE, E2E_RV32, E2E_PMODE0, E2E_CFG2, E2E_CFG3 and the
# E2E_*GNT_MAX/E2E_*RSP_MAX bus timing bounds, if
# set at mkrun time, are passed on). Run <rundir>/go.sh to start it; the results go to <rundir>/res.txt,
# jg.out and, for each cex, a .vcd.
set -euo pipefail
[ $# -ge 2 ] || { sed -n 6,12p "$0"; exit 1; }
FV2="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TPL="$(readlink -f "$1")"; D="$(readlink -m "$2")"; MEM=${3:-80}; TMO=${4:-1200}
E2E_TOOLS=${E2E_TOOLS:-${T:-}}
[ -n "$E2E_TOOLS" ] || { echo "mkrun.sh: set E2E_TOOLS (fv2/SPEC.md §7)"; exit 1; }
JG=${JG:-$(command -v jg || true)}
[ -n "$JG" ] || { echo "mkrun.sh: jg not in PATH; set JG"; exit 1; }
# E2E_SUBMIT is the job launcher prefix (site LSF wrapper by default; set it
# to "" to run JasperGold directly).
SUBMIT=${E2E_SUBMIT-"submit -i -q interactive -m $MEM -t $TMO --resource=CORES/6"}
mkdir -p "$D"
sed -e "s#@RUNDIR@#$D#g" -e "s#@FV2@#$FV2#g" "$TPL" > "$D/run.tcl"
: > "$D/empty.init"
cat > "$D/go.sh" <<EOF
#!/bin/bash
export E2E_TOOLS=$E2E_TOOLS
source $FV2/spec_build/env.sh
${E2E_IERR:+export E2E_IERR=$E2E_IERR}
${E2E_DERR:+export E2E_DERR=$E2E_DERR}
${E2E_REVOKE:+export E2E_REVOKE=$E2E_REVOKE}
${E2E_RV32:+export E2E_RV32=$E2E_RV32}
${E2E_PMODE0:+export E2E_PMODE0=$E2E_PMODE0}
${E2E_CFG2:+export E2E_CFG2=$E2E_CFG2}
${E2E_CFG3:+export E2E_CFG3=$E2E_CFG3}
${E2E_IGNT_MAX:+export E2E_IGNT_MAX=$E2E_IGNT_MAX}
${E2E_DGNT_MAX:+export E2E_DGNT_MAX=$E2E_DGNT_MAX}
${E2E_IRSP_MAX:+export E2E_IRSP_MAX=$E2E_IRSP_MAX}
${E2E_DRSP_MAX:+export E2E_DRSP_MAX=$E2E_DRSP_MAX}
cd $FV2
$SUBMIT $JG -batch -fpv -allow_unsupported_OS -proj $D/jgproj $D/run.tcl > $D/jg.out 2>&1
EOF
chmod +x "$D/go.sh"
echo "$D/go.sh"
