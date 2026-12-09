#!/bin/bash
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Multiplier lemma proofs (METHOD.md §3.2, fv2/mult/README.md).
# usage: run_mult.sh <job> [rundir]
#   lec        Conformal LEC, variants V1..V4 (expect 66/66 Equivalent each)
#   lecmut     LEC sanity check M2: V2 with a mutated 3:2 compressor
#              (expect Non-equivalent 64, Equivalent 2)
#   mulpipe    JasperGold: pipelined == combinational Wallace multiplier
#   mulnarrow  JasperGold: spec 256-bit product == 66-bit product
# rundir defaults to $E2E_TOOLS/kudu_e2e/<job>_<timestamp> and must not be
# inside the repository. Tools: lec/jg from PATH, or $LEC/$JG. E2E_SUBMIT is
# the job launcher prefix (site LSF wrapper by default, "" runs locally).
# E2E_NORUN=1 only prepares the run directory and prints the go.sh to run.
set -euo pipefail
[ $# -ge 1 ] || { sed -n 6,17p "$0"; exit 1; }
JOB=$1
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FV2="$(cd "$HERE/.." && pwd)"
RTL="$(cd "$FV2/../rtl" && pwd)"
case $JOB in
  lec|lecmut|mulpipe|mulnarrow) ;;
  *) echo "run_mult.sh: unknown job $JOB"; exit 1 ;;
esac
if [ $# -ge 2 ]; then
  D="$(readlink -m "$2")"
else
  : "${E2E_TOOLS:=${T:-}}"
  : "${E2E_TOOLS:?set E2E_TOOLS or give a run directory}"
  D="$E2E_TOOLS/kudu_e2e/${JOB}_$(date +%Y%m%d_%H%M%S)"
fi
case "$D/" in "$(cd "$FV2/.." && pwd)"/*) echo "run_mult.sh: run directory must be outside the repository"; exit 1 ;; esac
mkdir -p "$D"

# wallace.sv: module signed_mult_33x33_wallace, verbatim from the RTL (the
# first module of rtl/multdiv32.sv, up to its endmodule).
awk '/^module signed_mult_33x33_wallace/{p=1} p{print} p&&/^endmodule/{exit}' \
  "$RTL/multdiv32.sv" > "$D/wallace.sv"
grep -q '^endmodule' "$D/wallace.sv" || { echo "run_mult.sh: cannot extract signed_mult_33x33_wallace"; exit 1; }

# do-file body shared by all LEC variants: $1 name, $2 golden, $3 revised
# files, $4 optional b[32] pin constraint.
mkdo() {
  {
    echo "set log file $D/$1.log -replace"
    echo "read design -systemverilog $2 -golden -root mulwrap"
    echo "read design -systemverilog $3 -revised -root mulwrap"
    [ -z "${4:-}" ] || echo "add pin constraints $4 b[32] -both"
    cat <<'EOF'
set system mode lec
analyze datapath -merge -wordlevel -addertree -effort high -verbose
add compared points -all
compare
report compare data -summary
exit -force
EOF
  } > "$D/$1.do"
}

case $JOB in
  lec)
    # V1: a*b == sum of the RTL partial products (incl. the b[32] sign row)
    # V2/V3: a*b == Wallace tree, b[32] = 0 / 1
    # V4: a*{0,b[31:0]} == sum of the 32 unsigned partial products
    mkdo V1 "$HERE/gold.sv" "$HERE/ppsum.sv"
    mkdo V2 "$HERE/gold.sv" "$D/wallace.sv $HERE/rev.sv" 0
    mkdo V3 "$HERE/gold.sv" "$D/wallace.sv $HERE/rev.sv" 1
    mkdo V4 "$HERE/gold32.sv" "$HERE/ppsum32.sv"
    VARS="V1 V2 V3 V4"; MEM=16; TMO=240; RES="" ;;
  lecmut)
    # Drop the x&y term of the majority (carry) in compress_3to2.
    sed 's/result\.carry = ((x & y) | (x & z) | (y & z)) << 1;/result.carry = ((x \& z) | (y \& z)) << 1;/' \
      "$D/wallace.sv" > "$D/wallace_mut.sv"
    [ "$(diff "$D/wallace.sv" "$D/wallace_mut.sv" | grep -c '^>')" = 1 ] || { echo "run_mult.sh: compressor mutation did not apply once"; exit 1; }
    mkdo M2 "$HERE/gold.sv" "$D/wallace_mut.sv $HERE/rev.sv" 0
    VARS="M2"; MEM=16; TMO=60; RES="" ;;
  mulpipe)   MEM=16; TMO=90; RES=" --resource=CORES/6" ;;
  mulnarrow) MEM=16; TMO=40; RES=" --resource=CORES/6" ;;
esac

SUBMIT=${E2E_SUBMIT-"submit -i -q interactive -m $MEM -t $TMO$RES"}
case $JOB in
  lec|lecmut)
    LECBIN=${LEC:-$(command -v lec || true)}
    [ -n "$LECBIN" ] || { echo "run_mult.sh: lec not in PATH; set LEC"; exit 1; }
    cat > "$D/all.sh" <<EOF
#!/bin/bash
cd $D
for v in $VARS; do
  $LECBIN -xl -nogui -dofile $D/\$v.do > $D/\$v.out 2>&1
  echo "== \$v exit \$?"; grep -E "^(Equivalent|Non-equivalent|Abort|Not-compared)|quality|Error" $D/\$v.log
done
EOF
    chmod +x "$D/all.sh"
    printf '#!/bin/bash\n%s %s/all.sh 2>&1 | tee %s/res.txt\n' "$SUBMIT" "$D" "$D" > "$D/go.sh" ;;
  *)
    JGBIN=${JG:-$(command -v jg || true)}
    [ -n "$JGBIN" ] || { echo "run_mult.sh: jg not in PATH; set JG"; exit 1; }
    cat > "$D/go.sh" <<EOF
#!/bin/bash
export E2E_RUNDIR=$D
cd $D
$SUBMIT $JGBIN -batch -fpv -allow_unsupported_OS -proj $D/jgproj $HERE/$JOB.tcl > $D/jg.out 2>&1
cat $D/res.txt
EOF
    ;;
esac
chmod +x "$D/go.sh"
if [ -n "${E2E_NORUN:-}" ]; then echo "$D/go.sh"; else "$D/go.sh"; fi
