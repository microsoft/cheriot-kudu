#!/bin/bash
# Run the go.sh scripts given as arguments, at most $MAX (default 4) at a time, in order.
# EXT_PIDS="pid ..." (optional): other live Jasper jobs that count toward $MAX.
max=${MAX:-4}; pids=()
for g in "$@"; do
  while :; do
    live=(); for p in "${pids[@]}"; do kill -0 $p 2>/dev/null && live+=($p); done; pids=("${live[@]}")
    ext=0; for p in $EXT_PIDS; do kill -0 $p 2>/dev/null && ext=$((ext+1)); done
    [ $(( ${#pids[@]} + ext )) -lt $max ] && break; sleep 60
  done
  echo "$(date +%H:%M) launch $g"; bash $g & pids+=($!); sleep 120
done
wait; echo "$(date +%H:%M) all done"
