# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Pinned external inputs of the fv2 flow (README.md §8.1), sourced by
# setup_tools.sh and build_spec.sh.

# Sail compiler: upstream + patches/sail/sail-upstream.diff
SAIL_URL=https://github.com/rems-project/sail.git
SAIL_COMMIT=59304f91335d4550c6e95707d5c70fa6bfb28240
# Spec sources (kudu-fv branches; the submodule commit is recorded in cheriot-sail)
CHERIOT_SAIL_URL=https://github.com/kunyanliu/cheriot-sail.git
CHERIOT_SAIL_BRANCH=kudu-fv
CHERIOT_SAIL_COMMIT=ab61987088040c76ff67586f920e59b9588e1550
SAIL_RISCV_COMMIT=9b8c5274fc296ff6d86ceb919a21106a6f915b10
# opam 2.2.1 release binary; OCaml 4.14.2 and every package version are in
# toolchain/sail.opam-switch (opam switch export)
OPAM_URL=https://github.com/ocaml/opam/releases/download/2.2.1/opam-2.2.1-x86_64-linux
OPAM_SHA256=01d6a02adcfe978f7a2ee5f82aa8e807e0ac26cf6bb8b4ede4781318b6405e3f
# Python 3.9 (pyslang wheels); z3 and pyslang versions in toolchain/requirements.txt
PYTHON_MIN=3.9
PIP_VERSION=24.3.1
# Licensed tools used for the recorded results
#   JasperGold 2024.03, Conformal LEC 21.20-a104
