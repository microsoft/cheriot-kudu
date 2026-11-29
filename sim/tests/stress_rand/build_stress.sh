#!/bin/bash
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# Build stress_rand programs into <outdir>/bin (nothing is written to sim/).
#   build_stress.sh <outdir> <seed> [<seed> ...]   (extra generator options via GEN_OPTS)
# Produces bin/stress_<seed>.{vhx,elf,dis} and bin/stress_dbgrom.vhx
# (GEN=rv32: bin/stress32_<seed>.* and bin/stress32_dbgrom.vhx, run with +PMODE=0).
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=$(mkdir -p "$1" && cd "$1" && pwd); shift
source "$HERE/../../scripts/common_setup.sh"
BIN2VHX=$HERE/../../scripts/bin2vhx64.pl
# GEN=rv32 builds the legacy-mode (+PMODE=0) variant: stress32_<seed>, stress32_dbgrom.
if [ "$GEN" = rv32 ]; then
  MATTR="+a,+m,+c,+experimental-zba,+experimental-zbb,+experimental-zbs,+experimental-zbc"
  MC="$LLVM_HOME/llvm-mc -triple=riscv32-unknown-unknown -mattr=$MATTR -target-abi=ilp32 -filetype=obj"
  PFX=stress32; GENPY=gen_stress_rv32.py; ROM=debug_rom_rv32.S
else
  MATTR="+xcheri,+cap-mode,+a,+m,+c,+experimental-zba,+experimental-zbb,+experimental-zbs,+experimental-zbc"
  MC="$LLVM_HOME/llvm-mc -triple=riscv32-unknown-unknown -mcpu=cheriot -mattr=$MATTR -target-abi=cheriot -filetype=obj"
  PFX=stress; GENPY=gen_stress.py; ROM=debug_rom.S
fi
mkdir -p "$OUT/bin" "$OUT/work"
cd "$OUT/work"

if [ ! -f ../bin/${PFX}_dbgrom.vhx ]; then
  $MC "$HERE/$ROM" -o ${PFX}_dbgrom.o
  $LLVM_HOME/ld.lld -Ttext=0x84000000 -o ${PFX}_dbgrom.elf ${PFX}_dbgrom.o
  $GCC_OBJCOPY -O binary -S ${PFX}_dbgrom.elf ${PFX}_dbgrom.bin
  $BIN2VHX ${PFX}_dbgrom.bin > ../bin/${PFX}_dbgrom.vhx
  $LLVM_HOME/llvm-objdump -d --mattr=$MATTR ${PFX}_dbgrom.elf > ${PFX}_dbgrom.dis
fi

for seed in "$@"; do
  t=${PFX}_$seed
  python3 "$HERE/$GENPY" --seed "$seed" $GEN_OPTS --out $t.S --ld $t.ld
  $MC $t.S -o $t.o
  $LLVM_HOME/ld.lld -T $t.ld -o $t.elf $t.o
  $GCC_OBJCOPY -O binary -S $t.elf $t.bin
  $BIN2VHX $t.bin > ../bin/$t.vhx
  cp $t.elf ../bin/
  $LLVM_HOME/llvm-objdump -d --mattr=$MATTR $t.elf > ../bin/$t.dis
done
