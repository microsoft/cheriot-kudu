# CHERIoT-Kudu design document

MkDocs (Material theme) sources for the CHERIoT-Kudu design document,
published at https://microsoft.github.io/cheriot-kudu/design/ by the
.github/workflows/docs.yml workflow on every push to main that touches
doc/design/.

## Build locally

```
cd doc/design
python3 -m venv venv && venv/bin/pip install -r requirements.txt
venv/bin/mkdocs serve                              # live preview at http://127.0.0.1:8000
venv/bin/mkdocs build --strict                     # static site in site/
venv/bin/mkdocs build --strict -f mkdocs-offline.yml   # site_offline/, opens from file://
```

Pages are in docs/; the navigation is in mkdocs.yml. Diagrams use Mermaid
code blocks, or inline SVG (styled by docs/stylesheets/extra.css) where a
fixed layout is needed.
