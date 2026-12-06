# CHERIoT-Kudu verification document

MkDocs (Material theme) sources for the CHERIoT-Kudu design-verification
document, published at https://microsoft.github.io/cheriot-kudu/dv/ next to
the design document (https://microsoft.github.io/cheriot-kudu/design/) by the
.github/workflows/docs.yml workflow on every push to main that touches
doc/design/ or doc/dv/.

The pages are a guide: they summarise each verification area and link to the
detailed documents that stay next to the code (sim/testplan, sim/fcov, fv1,
fv2 and so on). Update those documents first, then the summary here if a
headline fact (a count, a status, a command) changes.

## Build locally

```
cd doc/dv
python3 -m venv venv && venv/bin/pip install -r requirements.txt
venv/bin/mkdocs serve                              # live preview at http://127.0.0.1:8000
venv/bin/mkdocs build --strict                     # static site in site/
venv/bin/mkdocs build --strict -f mkdocs-offline.yml   # site_offline/, opens from file://
```

Pages are in docs/; the navigation is in mkdocs.yml. Links to repository
files use absolute https://github.com/microsoft/cheriot-kudu/blob/main/...
URLs, so they work both on the published site and in a local build.
