#!/usr/bin/env python3
"""IC01, IC02: check the pinned scope and the correspondence map.

docs/impl-closure-map.tsv lists, per C function on nginx's HTTP/1.1
buffered proxy path, the proof unit and VST statement (implementations/nginx/
proofs/<unit>, ported from fv-nginx), the pure model in
implementations/nginx/model/, the fv-http bridge theorem, the fv-http model
and whether the bridge is in the main theorems' proof terms.  Everything is
checked from this repository alone:
  - the fv-nginx commit docs/impl-closure.md records as the provenance is the
    one implementations/nginx/units.tsv was imported from;
  - each model file in the map exists in implementations/nginx/model/;
  - each unit exists, its result.json targets nginx 1.31.10 with the pinned
    tarball sha256 and lists the VST statement (or one of the unit's files
    declares it), and the unit stages the map's model file (units.tsv);
  - each bridge theorem File.name is declared in implementations/nginx/bridge/File.v;
  - link 'used' rows name a lemma in scripts/impl-deps.py USED, 'off'
    rows one in UNUSED, 'manual' rows have no bridge theorem.
Exits 1 on any mismatch.
"""
import hashlib, os, pathlib, re, subprocess, sys, json

root = pathlib.Path(__file__).resolve().parent.parent
NGINX_VERSION = "1.31.10"
NGINX_SHA = "a9b690957fca84abdae8a9b52d66b1bb459282d7f01fe4b94b498ed8e977bdb3"

doc = (root / "docs" / "impl-closure.md").read_text()
m = re.search(r"\| fv-nginx \| 提交 `([0-9a-f]{40})`", doc)
if not m:
    sys.exit("error: docs/impl-closure.md does not pin an fv-nginx commit")
PIN = m.group(1)
for want in (NGINX_VERSION, NGINX_SHA):
    if want not in doc:
        sys.exit(f"error: docs/impl-closure.md does not mention {want}")

ns = {"__file__": str(root / "scripts" / "impl-deps.py")}
exec((root / "scripts" / "impl-deps.py").read_text().split("DECL = ")[0], ns)
USED, UNUSED = ns["USED"], ns["UNUSED"]

ng = root / "implementations" / "nginx"
model = {p.name for p in (ng / "model").glob("*.v")}
units = {}  # unit -> {file name in its theories/: ported path}
port_commit = None
for line in (ng / "units.tsv").read_text().splitlines():
    mm = re.match(r"# fv-nginx ([0-9a-f]{40})", line)
    if mm:
        port_commit = mm.group(1)
    if not line.strip() or line.startswith("#") or line.startswith("unit\t"):
        continue
    u, role, orig, ported, _ = line.split("\t")
    if orig.startswith("theories/"):
        units.setdefault(u, {})[orig[len("theories/"):]] = ported
    elif orig == "-" and role in ("model", "shared", "unit"):  # a file fv-http added
        units.setdefault(u, {}).setdefault(ported.rsplit("/", 1)[-1], ported)

rows = []
for line in (root / "docs" / "impl-closure-map.tsv").read_text().splitlines():
    if not line.strip() or line.startswith("#") or line.startswith("id\t"):
        continue
    cols = line.split("\t")
    if len(cols) != 8:
        sys.exit(f"error: map row has {len(cols)} columns: {line}")
    rows.append(dict(zip(["id", "cfun", "result", "stmt", "spec", "bridge", "model", "link"], cols)))

bad = 0
def err(msg):
    global bad
    print("error: " + msg, file=sys.stderr); bad = 1

if port_commit != PIN:
    err(f"docs/impl-closure.md records fv-nginx {PIN}, implementations/nginx/units.tsv was imported from {port_commit}")
for f in sorted({r["spec"] for r in rows if r["spec"] != "-"} - model):
    err(f"{f} is in the map but not in implementations/nginx/model/")

decl = re.compile(r"^\s*(?:Lemma|Theorem|Corollary|Definition|Fixpoint)\s+([A-Za-z_][A-Za-z0-9_']*)", re.M)
for r in rows:
    if r["link"] not in ("used", "off", "manual"):
        err(f"{r['id']}: link must be used, off or manual")
    if r["bridge"] == "-":
        if r["link"] != "manual":
            err(f"{r['id']}: no bridge theorem but link {r['link']}")
        continue
    mod, name = r["bridge"].split(".", 1)
    p = ng / "bridge" / f"{mod}.v"
    if not p.exists() or name not in decl.findall(p.read_text()):
        err(f"{r['id']}: {r['bridge']} is not declared in implementations/nginx/bridge/{mod}.v")
    if r["link"] == "used" and name not in USED:
        err(f"{r['id']}: {name} marked used but not in impl-deps.py USED")
    if r["link"] == "off" and name not in UNUSED:
        err(f"{r['id']}: {name} marked off but not in impl-deps.py UNUSED")
    if r["link"] == "manual":
        err(f"{r['id']}: a bridge theorem is named but link is manual")

for r in rows:
    if r["result"] == "-":
        continue
    if r["result"] not in units:
        err(f"{r['id']}: no ported unit {r['result']} in implementations/nginx/units.tsv"); continue
    files = units[r["result"]]
    j = json.loads((ng / "proofs" / r["result"] / "result.json").read_text())
    if not any(t.get("version") == NGINX_VERSION and t.get("source_sha256") == NGINX_SHA for t in j.get("targets", [])):
        err(f"{r['id']}: {r['result']} does not target nginx {NGINX_VERSION} with the pinned sha256")
    names = {s["name"] for s in j.get("statements", [])}
    if r["stmt"] != "-" and r["stmt"] not in names:
        mod, name = r["stmt"].split(".", 1)
        p = ng / files.get(f"{mod}.v", "-")
        if not p.is_file() or name not in decl.findall(p.read_text()):
            err(f"{r['id']}: {r['stmt']} is neither a statement of {r['result']} nor declared in its files")
    if r["spec"] != "-" and files.get(r["spec"]) != f"model/{r['spec']}":
        err(f"{r['id']}: {r['result']} does not stage model/{r['spec']}")

n = {k: sum(1 for r in rows if r["link"] == k) for k in ("used", "off", "manual")}
if not bad:
    print(f"check-impl-closure: {len(rows)} rows ({n['used']} used, {n['off']} off, {n['manual']} manual), "
          f"{len(model)} models, {len(units)} proof units")
sys.exit(bad)
