# CHERIoT-Kudu simulation environment document

MkDocs (Material theme) sources for the CHERIoT-Kudu simulation environment
document, published at https://microsoft.github.io/cheriot-kudu/sim/ next to
the design document (https://microsoft.github.io/cheriot-kudu/design/), the
verification document (https://microsoft.github.io/cheriot-kudu/dv/) and the
integration guide (https://microsoft.github.io/cheriot-kudu/integration/) by
the .github/workflows/docs.yml workflow on every push to main that touches
doc/.

The document is the user guide for everything under sim/: the testbench, the
test programs, the VCS and Verilator flows, debugging, regressions and
coverage. Verification strategy, test plans, bug logs and status belong in
the verification document; link to it rather than copying it here.

## Build locally

```
cd doc/sim
python3 -m venv venv && venv/bin/pip install -r requirements.txt
venv/bin/mkdocs serve                              # live preview at http://127.0.0.1:8000
venv/bin/mkdocs build --strict                     # static site in site/
venv/bin/mkdocs build --strict -f mkdocs-offline.yml   # site_offline/, opens from file://
```

Links to repository files use absolute
https://github.com/microsoft/cheriot-kudu/blob/main/... URLs, so they work
both on the published site and in a local build.
