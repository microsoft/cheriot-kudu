# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Environment of the fv2 flow (README.md §8.1). Source it (bash) with
# E2E_TOOLS set to the directory that holds the toolchain, the spec sources
# and builds, and the run directories:
#   $E2E_TOOLS/bin/opam, $E2E_TOOLS/opam      opam and its "sail" switch
#   $E2E_TOOLS/pyenv                          Python venv (z3, pyslang)
#   $E2E_TOOLS/src/sail                       Sail compiler source (SAIL_DIR)
#   $E2E_TOOLS/upstream_spec/cheriot-sail     spec sources
#   $E2E_TOOLS/upstream_spec/out{,_ierr,_derr} generated spec (build_spec.sh)
#   $E2E_TOOLS/kudu_e2e                       JasperGold run directories
# spec_build/setup_tools.sh populates it.
: "${E2E_TOOLS:?set E2E_TOOLS to the fv2 tools directory (README.md 8.1)}"
E2E_TOOLS="$(cd "$E2E_TOOLS" && pwd)"
# T is the name the flow templates and older notes use.
export E2E_TOOLS T="$E2E_TOOLS"
export F="$E2E_TOOLS/upstream_spec"
export OPAMROOT="$E2E_TOOLS/opam" OPAMSWITCH=sail
export OPAMNODEPEXTS=1 OPAMYES=1 OPAMCOLOR=never
export XDG_CACHE_HOME="$E2E_TOOLS/cache" TMPDIR="$E2E_TOOLS/tmp"
mkdir -p "$TMPDIR"
export PATH="$E2E_TOOLS/bin:$E2E_TOOLS/pyenv/bin:$PATH"
if [ -d "$OPAMROOT/sail" ] && command -v opam >/dev/null; then
  eval "$(opam env --switch=sail --set-switch)"
fi
export SAIL_DIR="$E2E_TOOLS/src/sail" LOWRISC_SAIL_SRC="$E2E_TOOLS/src/sail"
export LOWRISC_CHERIOT_SAIL_SRC="$F/cheriot-sail"
