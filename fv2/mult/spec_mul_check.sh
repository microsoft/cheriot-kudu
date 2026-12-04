#!/bin/bash
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Ties the mulnarrow lemma (mulnarrow.sv, "orig") to a generated spec build.
# usage: spec_mul_check.sh <spec_out_dir> [narrowed_out_dir]
# Checks that <spec_out_dir>/ibexspec.sv contains exactly one 256-bit
# product, the MUL/MULH* product of execute_MUL, in the form
#   zzP = {unsigned'(256'(signed'({zzX}))) * unsigned'(256'(signed'({zzY})))}[127:0];
# which is the "orig" expression proven equal to the 66-bit "narrow" form.
# With a second argument, it also writes the narrowed spec used by the
# (abandoned) s2mulnar experiment: a copy of ibexspec.sv with that one line
# replaced by the narrow form, and symlinks to the other spec files. The
# final proof does not need it (it uses Env_MulLemma on the original spec).
set -euo pipefail
[ $# -ge 1 ] || { sed -n 6,15p "$0"; exit 1; }
S="$(cd "$1" && pwd)"
F="$S/ibexspec.sv"
RE="^( *)(zz[0-9]+) = \{unsigned'\(256'\(signed'\(\{(zz[0-9]+)\}\)\)\) \* unsigned'\(256'\(signed'\(\{(zz[0-9]+)\}\)\)\)\}\[127:0\];$"
n=$(grep -c "256'(signed'" "$F" || true)
m=$(grep -cE "$RE" "$F" || true)
if [ "$n" != 1 ] || [ "$m" != 1 ]; then
  echo "spec_mul_check.sh: expected one 256-bit product of the lemma form, found $n product line(s), $m of the form"
  grep -n "256'(signed'" "$F" | cut -c1-200
  exit 1
fi
echo "OK $(grep -nE "$RE" "$F" | sed -E 's/^([0-9]+): */line \1: /')"
if [ $# -ge 2 ]; then
  N="$(readlink -m "$2")"
  mkdir -p "$N"
  sed -E "s/$RE/\1\2 = unsigned'(128'(66'(signed'(\3[32:0])) * 66'(signed'(\4[32:0])))); \/\/ E2E narrowed MUL (mulnarrow lemma)/" \
    "$F" > "$N/ibexspec.sv"
  for f in "$S"/*; do
    b=$(basename "$f"); [ "$b" = ibexspec.sv ] || ln -sfn "$f" "$N/$b"
  done
  [ "$(diff "$F" "$N/ibexspec.sv" | grep -c '^>')" = 1 ] || { echo "spec_mul_check.sh: narrowing failed"; exit 1; }
  echo "narrowed spec in $N"
fi
