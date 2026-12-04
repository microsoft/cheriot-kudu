#!/usr/bin/env bash
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Populate $E2E_TOOLS with everything the fv2 flow needs that is not in this
# repository (README.md §8.1), at the versions pinned in versions.sh and
# toolchain/. Each step is skipped when its result already exists, so the
# script can be rerun after a failure. Needs git, curl, patch, make, a C
# compiler, gmp and zlib headers, and Python >= 3.9 (python3, or set
# E2E_PYTHON to the interpreter). Takes about
# 20 minutes (OCaml packages); run it on a build host, e.g.
#   E2E_TOOLS=/path/to/tools submit -i -m 16 spec_build/setup_tools.sh
# then build the spec with spec_build/build_spec.sh.
set -euo pipefail

SB="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
: "${E2E_TOOLS:?set E2E_TOOLS to the fv2 tools directory (README.md 8.1)}"
mkdir -p "$E2E_TOOLS"/{bin,src,upstream_spec,kudu_e2e}
# shellcheck disable=SC1091
source "$SB/versions.sh"
# shellcheck disable=SC1091
source "$SB/env.sh"

step() { echo; echo "=== $*"; }

step "opam binary"
if [ ! -x "$E2E_TOOLS/bin/opam" ]; then
  curl -fsSL -o "$E2E_TOOLS/bin/opam.tmp" "$OPAM_URL"
  echo "$OPAM_SHA256  $E2E_TOOLS/bin/opam.tmp" | sha256sum -c -
  chmod +x "$E2E_TOOLS/bin/opam.tmp" && mv "$E2E_TOOLS/bin/opam.tmp" "$E2E_TOOLS/bin/opam"
fi
opam --version

step "Sail source ($SAIL_COMMIT + patches/sail/sail-upstream.diff)"
if [ ! -d "$SAIL_DIR" ]; then
  git clone -q "$SAIL_URL" "$SAIL_DIR"
  git -C "$SAIL_DIR" checkout -q --detach "$SAIL_COMMIT"
  git -C "$SAIL_DIR" apply "$SB/patches/sail/sail-upstream.diff"
fi
git -C "$SAIL_DIR" log -1 --format='sail %H'
[ "$(git -C "$SAIL_DIR" rev-parse HEAD)" = "$SAIL_COMMIT" ] ||
  echo "WARNING: $SAIL_DIR is not at $SAIL_COMMIT; build_spec.sh's hash check decides whether it is usable"

step "opam switch sail (toolchain/sail.opam-switch)"
if [ ! -d "$OPAMROOT/sail" ]; then
  opam init --bare -n --disable-sandboxing default https://opam.ocaml.org
  opam switch create sail ocaml-base-compiler.4.14.2
  opam switch import --switch sail "$SB/toolchain/sail.opam-switch"
fi
eval "$(opam env --switch=sail --set-switch)"
ocaml -version

step "Sail compiler"
if [ ! -x "$OPAMROOT/sail/bin/sail" ]; then
  # Release build: a dune dev build makes the SV plugin fail to load.
  make -C "$SAIL_DIR" sail
  make -C "$SAIL_DIR" install
fi
sail -v
sail -h 2>&1 | grep -q -- '-sv-unroll-loops' || { echo "sail lacks -sv-unroll-loops: patch not applied?"; exit 1; }

step "Python venv (toolchain/requirements.txt)"
if [ ! -x "$E2E_TOOLS/pyenv/bin/python3" ]; then
  PY=${E2E_PYTHON:-python3}
  "$PY" -c "import sys; assert sys.version_info >= (3, 9), sys.version"
  "$PY" -m venv "$E2E_TOOLS/pyenv"
  # A pip older than 20.3 does not know manylinux_2_28 and would build
  # pyslang from source (needs a C++20 compiler); install wheels only.
  "$E2E_TOOLS/pyenv/bin/python3" -m pip install -q "pip==$PIP_VERSION"
  "$E2E_TOOLS/pyenv/bin/python3" -m pip install -q --only-binary=:all: -r "$SB/toolchain/requirements.txt"
fi
z3 --version
"$E2E_TOOLS/pyenv/bin/python3" -c "import pyslang; print('pyslang', pyslang.__version__)"

step "Spec sources ($CHERIOT_SAIL_URL $CHERIOT_SAIL_BRANCH)"
if [ ! -d "$LOWRISC_CHERIOT_SAIL_SRC" ]; then
  git clone -q -b "$CHERIOT_SAIL_BRANCH" "$CHERIOT_SAIL_URL" "$LOWRISC_CHERIOT_SAIL_SRC"
  git -C "$LOWRISC_CHERIOT_SAIL_SRC" checkout -q "$CHERIOT_SAIL_COMMIT"
  git -C "$LOWRISC_CHERIOT_SAIL_SRC" submodule -q update --init sail-riscv
fi
got_top=$(git -C "$LOWRISC_CHERIOT_SAIL_SRC" rev-parse HEAD)
got_sub=$(git -C "$LOWRISC_CHERIOT_SAIL_SRC/sail-riscv" rev-parse HEAD)
echo "cheriot-sail $got_top"; echo "sail-riscv   $got_sub"
[ "$got_top" = "$CHERIOT_SAIL_COMMIT" ] || { echo "cheriot-sail is not at $CHERIOT_SAIL_COMMIT"; exit 1; }
[ "$got_sub" = "$SAIL_RISCV_COMMIT" ] || { echo "sail-riscv is not at $SAIL_RISCV_COMMIT"; exit 1; }

echo; echo "setup_tools.sh: done. Next: $SB/build_spec.sh"
