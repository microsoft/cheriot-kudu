#!/bin/bash
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Run one RTL mutant through the fv2 harness (fv2/mut/README.md).
# usage: run_mutant.sh <mutdir> [rundir|-] [template]
#   mutdir    fv2/mut/<batch>/<mutant> (holds mut.diff and mut.tcl)
#   rundir    fresh output directory outside the repository; "-" or absent:
#             $E2E_TOOLS/kudu_e2e/mut_<mutant>_<template>_<timestamp>
#   template  name of fv2/mut/tcl/<template>.tcl; default bmc12 (batch1,
#             batch2), fetch_bmc (fetch), actdorm (batch3, batch4)
# Copies rtl/ to <rundir>/rtl, applies mut.diff there (patch -p1, no fuzz),
# writes <rundir>/common.tcl and run.tcl (@FV2@, @RUNDIR@, @MUT@
# substituted), empty.init and go.sh, then runs go.sh (E2E_NORUN=1: only
# prints its path). Results go to <rundir>/*.txt, jg.out and *.vcd.
# Needs E2E_TOOLS (or T). jg from PATH or $JG. E2E_SUBMIT is the job
# launcher prefix (default: site LSF wrapper with -m ${E2E_MUT_MEM:-80} and
# the template's LSF-MINUTES or $E2E_MUT_TMO; "" runs locally). E2E_IERR,
# E2E_SPEC_BLD and the E2E_MUT_* template options are passed to the job.
set -euo pipefail
[ $# -ge 1 ] || { sed -n 6,20p "$0"; exit 1; }
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FV2="$(cd "$HERE/.." && pwd)"
REPO="$(cd "$FV2/.." && pwd)"
MUT="$(cd "$1" && pwd)"
NAME="$(basename "$MUT")"
BATCH="$(basename "$(dirname "$MUT")")"
[ -f "$MUT/mut.tcl" ] || { echo "run_mutant.sh: $MUT/mut.tcl not found"; exit 1; }
TPLN=${3:-}
if [ -z "$TPLN" ]; then
  case $BATCH in
    batch1|batch2) TPLN=bmc12 ;;
    fetch) TPLN=fetch_bmc ;;
    batch3|batch4) TPLN=actdorm ;;
  esac
  [ "$NAME" != orig ] || TPLN=
  [ -n "$TPLN" ] || { echo "run_mutant.sh: give a template for $BATCH/$NAME"; exit 1; }
fi
TPL="$HERE/tcl/$TPLN.tcl"
[ -f "$TPL" ] || { echo "run_mutant.sh: no template $TPL"; exit 1; }
E2E_TOOLS=${E2E_TOOLS:-${T:-}}
[ -n "$E2E_TOOLS" ] || { echo "run_mutant.sh: set E2E_TOOLS (fv2/SPEC.md §7)"; exit 1; }
JG=${JG:-$(command -v jg || true)}
[ -n "$JG" ] || { echo "run_mutant.sh: jg not in PATH; set JG"; exit 1; }
if [ -z "${2:-}" ] || [ "$2" = - ]; then
  D="$E2E_TOOLS/kudu_e2e/mut_${NAME}_${TPLN}_$(date +%Y%m%d_%H%M%S)"
else
  D="$(readlink -m "$2")"
fi
case "$D/" in "$REPO"/*) echo "run_mutant.sh: run directory must be outside the repository"; exit 1 ;; esac
if [ -e "$D" ] && [ -n "$(ls -A "$D")" ]; then echo "run_mutant.sh: $D is not empty"; exit 1; fi
mkdir -p "$D"

cp -r "$REPO/rtl" "$D/rtl"
if [ -s "$MUT/mut.diff" ]; then
  patch -p1 -s --fuzz=0 --no-backup-if-mismatch -d "$D" < "$MUT/mut.diff"
fi
for f in "$HERE/common.tcl:$D/common.tcl" "$TPL:$D/run.tcl"; do
  sed -e "s#@FV2@#$FV2#g" -e "s#@RUNDIR@#$D#g" -e "s#@MUT@#$MUT#g" "${f%%:*}" > "${f#*:}"
done
: > "$D/empty.init"

TMO=${E2E_MUT_TMO:-$(sed -n 's/^# LSF-MINUTES: *//p' "$TPL")}
SUBMIT=${E2E_SUBMIT-"submit -i -q interactive -m ${E2E_MUT_MEM:-80} -t ${TMO:-600} --resource=CORES/6"}
{
  echo "#!/bin/bash"
  printf 'export E2E_TOOLS=%q\n' "$E2E_TOOLS"
  printf 'source %q\n' "$FV2/spec_build/env.sh"
  for v in E2E_IERR E2E_SPEC_BLD E2E_MUT_TAG E2E_MUT_PROPS E2E_MUT_STOPAT E2E_MUT_DORM_FIRST E2E_MUT_ACT_FROM; do
    val=$(printenv "$v" || true)
    [ -z "$val" ] || printf 'export %s=%q\n' "$v" "$val"
  done
  printf 'cd %q\n' "$D"
  echo "$SUBMIT $JG -batch -fpv -allow_unsupported_OS -proj $D/jgproj $D/run.tcl > $D/jg.out 2>&1"
} > "$D/go.sh"
chmod +x "$D/go.sh"
if [ -n "${E2E_NORUN:-}" ]; then echo "$D/go.sh"; else "$D/go.sh"; fi
