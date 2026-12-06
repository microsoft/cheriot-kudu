#!/usr/bin/env python3
# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Render every WaveDrom source in this directory to ../docs/img/<name>.svg.

Needs the wavedrom Python package (pip install wavedrom).
"""
import pathlib
import wavedrom

here = pathlib.Path(__file__).resolve().parent
out_dir = here.parent / "docs" / "img"
out_dir.mkdir(parents=True, exist_ok=True)
for src in sorted(here.glob("*.json5")):
    svg = out_dir / (src.stem + ".svg")
    wavedrom.render(src.read_text()).saveas(str(svg))
    print(f"{src.name} -> {svg.relative_to(here.parent)}")
