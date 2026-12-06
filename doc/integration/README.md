# CHERIoT-Kudu integration guide

MkDocs (Material theme) sources for the CHERIoT-Kudu integration guide,
published at https://microsoft.github.io/cheriot-kudu/integration/ next to
the design document (https://microsoft.github.io/cheriot-kudu/design/) and
the verification document (https://microsoft.github.io/cheriot-kudu/dv/) by
the .github/workflows/docs.yml workflow on every push to main that touches
doc/.

The guide is written for SoC integrators: it describes the ports, bus
protocols, memory-map requirements and configuration of kudu_top. Internal
micro-architecture belongs in the design document; link to it rather than
copying it here.

## Build locally

```
cd doc/integration
python3 -m venv venv && venv/bin/pip install -r requirements.txt
venv/bin/mkdocs serve                              # live preview at http://127.0.0.1:8000
venv/bin/mkdocs build --strict                     # static site in site/
venv/bin/mkdocs build --strict -f mkdocs-offline.yml   # site_offline/, opens from file://
```

## Timing diagrams

The timing diagrams are WaveDrom sources in wavedrom/*.json5, rendered to
static SVG files in docs/img/ that are checked in, so the site needs no
JavaScript to show them. After editing a source, re-render all of them:

```
venv/bin/pip install wavedrom
venv/bin/python wavedrom/render.py
```

The Python renderer reads the sources as YAML flow syntax: keys may be
unquoted, but // comments are not allowed. Write a level that stays the same
with '.', not by repeating the character ('0.1', not '001'), because the
renderer draws a glitch between repeated levels.

Links to repository files use absolute
https://github.com/microsoft/cheriot-kudu/blob/main/... URLs, so they work
both on the published site and in a local build.
