#!/usr/bin/env bash
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Build the formal SV spec of the CHERIoT Sail model (README.md §8.1) and
# check it against spec_sha256.txt.
#
# Usage: build_spec.sh [--check] [base|ierr|derr|rv32 ...]   (default: all four)
#   E2E_TOOLS must be set (spec_build/env.sh, setup_tools.sh).
#   Each variant is built in a fresh work directory under $F
#   ($E2E_TOOLS/upstream_spec) with Makefile VARIANT=<v> and installed into
#   $F/out (base), $F/out_ierr, $F/out_derr or $F/out_rv32, which verify.tcl and the flow
#   templates read. A variant whose output does not match spec_sha256.txt is
#   not installed (the work directory is kept for inspection).
#   --check only verifies the installed outputs and the Sail SV library.
#   E2E_SPEC_UPDATE=1 accepts new hashes and rewrites spec_sha256.txt (after
#     an intended spec change; commit the new manifest with it).
#   E2E_SPEC_FORCE=1 replaces an installed output that differs (the old one
#     is renamed <dir>.bak_<time>); otherwise such a variant is an error.
# Peak memory is several GB (post-processing): run it on the farm, e.g.
#   submit -i -m 24 fv2/spec_build/build_spec.sh
set -euo pipefail

SB="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck disable=SC1091
source "$SB/env.sh"
# shellcheck disable=SC1091
source "$SB/versions.sh"
MAN="$SB/spec_sha256.txt"
FILES="ibexspec.sv sail_genlib_ibexspec.sv extracted.sv"

check=0; variants=()
for a in "$@"; do
  case "$a" in
    --check) check=1 ;;
    base|ierr|derr|rv32) variants+=("$a") ;;
    *) sed -n 6,21p "$0"; exit 1 ;;
  esac
done
[ ${#variants[@]} -gt 0 ] || variants=(base ierr derr rv32)

outdir() { [ "$1" = base ] && echo "$F/out" || echo "$F/out_$1"; }
hash() { sha256sum < "$1" | cut -d' ' -f1; }
expect() { awk -v k="$1" '$2 == k { print $1 }' "$MAN" 2>/dev/null; }
# compare <dir> <prefix> <files>: 0 when every file matches the manifest
compare() {
  local d=$1 p=$2 rc=0 f e g; shift 2
  for f in "$@"; do
    e=$(expect "$p/$f"); g=$(hash "$d/$f")
    if [ "$e" = "$g" ]; then echo "  ok        $p/$f"
    else echo "  MISMATCH  $p/$f (manifest ${e:-none}, got $g)"; rc=1; fi
  done
  return $rc
}
sail_lib_files() { (cd "$SAIL_DIR/lib/sv" && ls ./*.sv ./*.svh 2>/dev/null | sed 's#^\./##' | sort); }

fail=0
echo "Sail SV library ($SAIL_DIR/lib/sv):"
# shellcheck disable=SC2046
compare "$SAIL_DIR/lib/sv" saillib $(sail_lib_files) || fail=1

if [ $check = 1 ]; then
  for v in "${variants[@]}"; do
    echo "$v ($(outdir "$v")):"
    # shellcheck disable=SC2086
    compare "$(outdir "$v")" "$v" $FILES || fail=1
  done
  [ $fail = 0 ] && echo "build_spec.sh --check: PASS" || echo "build_spec.sh --check: FAIL"
  exit $fail
fi

echo "sail: $(command -v sail) ($(sail -v 2>&1 | head -1)); z3: $(z3 --version)"
top=$(git -C "$LOWRISC_CHERIOT_SAIL_SRC" rev-parse HEAD)
sub=$(git -C "$LOWRISC_CHERIOT_SAIL_SRC/sail-riscv" rev-parse HEAD)
[ "$top" = "$CHERIOT_SAIL_COMMIT" ] || echo "NOTE: cheriot-sail at $top, versions.sh pins $CHERIOT_SAIL_COMMIT"
[ "$sub" = "$SAIL_RISCV_COMMIT" ] || echo "NOTE: sail-riscv at $sub, versions.sh pins $SAIL_RISCV_COMMIT"

for v in "${variants[@]}"; do
  echo; echo "=== variant $v"
  W=$(mktemp -d "$F/work_${v}_XXXXXX")
  cp -r "$SB/Makefile" "$SB/Sources.mk" "$SB/Sources_rv32.mk" "$SB/spec" "$W/"
  if ! (cd "$W" && /usr/bin/time -v -o "$W/time.log" \
          make sv VARIANT="$v" LOWRISC_CHERIOT_SAIL_SRC="$LOWRISC_CHERIOT_SAIL_SRC" > "$W/sail.log" 2>&1); then
    echo "  build FAILED, see $W/sail.log"; fail=1; continue
  fi
  grep -E "Elapsed \(wall clock\)|Maximum resident set size" "$W/time.log" | sed 's/^\s*/  /'
  if [ "${E2E_SPEC_UPDATE:-0}" = 1 ]; then
    tmp=$(mktemp)
    { grep -v " $v/" "$MAN" 2>/dev/null || true
      for f in $FILES; do echo "$(hash "$W/build/$f")  $v/$f"; done
      if ! grep -q " saillib/" "$MAN" 2>/dev/null; then
        for f in $(sail_lib_files); do echo "$(hash "$SAIL_DIR/lib/sv/$f")  saillib/$f"; done
      fi; } | sort -k2 > "$tmp"
    mv "$tmp" "$MAN"; echo "  manifest updated: $MAN"
  fi
  # shellcheck disable=SC2086
  if ! compare "$W/build" "$v" $FILES; then
    echo "  not installed; output kept in $W/build"; fail=1; continue
  fi
  D=$(outdir "$v")
  if [ -d "$D" ]; then
    # shellcheck disable=SC2086
    if compare "$D" "$v" $FILES > /dev/null; then
      echo "  $D already holds this spec; left unchanged"; rm -rf "$W"; continue
    elif [ "${E2E_SPEC_FORCE:-0}" = 1 ]; then
      mv "$D" "$D.bak_$(date +%Y%m%d_%H%M%S)"
    else
      echo "  $D holds a different spec; set E2E_SPEC_FORCE=1 to replace it (output kept in $W/build)"
      fail=1; continue
    fi
  fi
  mkdir -p "$D"
  for f in $FILES; do cp "$W/build/$f" "$D/"; done
  cp "$W/sail.log" "$W/time.log" "$D/"
  { echo "variant:      $v"
    echo "cheriot-sail: $top"
    echo "sail-riscv:   $sub"
    echo "sail:         $(sail -v 2>&1 | head -1)"
    echo "fv2 tree:     $(git -C "$SB" rev-parse HEAD 2>/dev/null)$(git -C "$SB" diff --quiet -- . 2>/dev/null || echo ' (spec_build modified)')"
    echo "built:        $(date)"; } > "$D/VERSION"
  chmod a+r "$D"/*
  echo "  installed in $D"
  rm -rf "$W"
done

[ $fail = 0 ] && echo && echo "build_spec.sh: PASS" || { echo; echo "build_spec.sh: FAIL"; }
exit $fail
