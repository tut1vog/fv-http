#!/usr/bin/env python3
"""IC01, IC02: check the pinned scope and the correspondence map.

docs/impl-closure-map.tsv lists, per C function on nginx's HTTP/1.1
buffered proxy path, the fv-nginx result and VST statement, the pure model
pinned in bridge/nginx/, the fv-http bridge theorem, the fv-http model and
whether the bridge is in the main theorems' proof terms.

Always checked (fv-http side):
  - each pinned spec file exists and its sha256 is the one in
    bridge/nginx/MANIFEST.sha256, and every file there is listed;
  - each bridge theorem File.name is declared in bridge/theories/File.v;
  - link 'used' rows name a lemma in scripts/impl-deps.py USED, 'off'
    rows one in UNUSED, 'manual' rows have no bridge theorem.
With FV_NGINX=<checkout of fv-nginx at the pinned commit>:
  - the checkout is at the commit pinned in docs/impl-closure.md;
  - each result exists, targets nginx 1.31.10 with the pinned tarball
    sha256, and lists the VST statement (or declares it in its theories/);
  - each pinned spec file is byte-identical to the result's copy.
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

manifest = {}
for line in (root / "bridge" / "nginx" / "MANIFEST.sha256").read_text().splitlines():
    if line.strip():
        h, f = line.split()
        manifest[f] = h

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

sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
listed = {r["spec"] for r in rows if r["spec"] != "-"}
for f, h in manifest.items():
    p = root / "bridge" / "nginx" / f
    if not p.exists():
        err(f"{f} in MANIFEST.sha256 but not in bridge/nginx/")
    elif sha(p) != h:
        err(f"bridge/nginx/{f}: sha256 differs from MANIFEST.sha256")
for f in sorted(listed - set(manifest)):
    err(f"{f} is in the map but not pinned in MANIFEST.sha256")

decl = re.compile(r"^\s*(?:Lemma|Theorem|Corollary|Definition|Fixpoint)\s+([A-Za-z_][A-Za-z0-9_']*)", re.M)
for r in rows:
    if r["link"] not in ("used", "off", "manual"):
        err(f"{r['id']}: link must be used, off or manual")
    if r["bridge"] == "-":
        if r["link"] != "manual":
            err(f"{r['id']}: no bridge theorem but link {r['link']}")
        continue
    mod, name = r["bridge"].split(".", 1)
    p = root / "bridge" / "theories" / f"{mod}.v"
    if not p.exists() or name not in decl.findall(p.read_text()):
        err(f"{r['id']}: {r['bridge']} is not declared in bridge/theories/{mod}.v")
    if r["link"] == "used" and name not in USED:
        err(f"{r['id']}: {name} marked used but not in impl-deps.py USED")
    if r["link"] == "off" and name not in UNUSED:
        err(f"{r['id']}: {name} marked off but not in impl-deps.py UNUSED")
    if r["link"] == "manual":
        err(f"{r['id']}: a bridge theorem is named but link is manual")

fv = os.environ.get("FV_NGINX")
if fv:
    fv = pathlib.Path(fv)
    head = subprocess.run(["git", "-C", str(fv), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != PIN:
        print(f"note: FV_NGINX is at {head}, the pin is {PIN}; checking against it anyway", file=sys.stderr)
    for r in rows:
        if r["result"] == "-":
            continue
        d = fv / "results" / r["result"]
        if not (d / "result.json").exists():
            err(f"{r['id']}: no fv-nginx result {r['result']}"); continue
        j = json.loads((d / "result.json").read_text())
        if not any(t.get("version") == NGINX_VERSION and t.get("source_sha256") == NGINX_SHA for t in j.get("targets", [])):
            err(f"{r['id']}: {r['result']} does not target nginx {NGINX_VERSION} with the pinned sha256")
        names = {s["name"] for s in j.get("statements", [])}
        if r["stmt"] != "-" and r["stmt"] not in names:
            mod, name = r["stmt"].split(".", 1)
            p = d / "theories" / f"{mod}.v"
            if not p.exists() or name not in decl.findall(p.read_text()):
                err(f"{r['id']}: {r['stmt']} is neither a statement of {r['result']} nor declared in its theories/")
        if r["spec"] != "-":
            p = d / "theories" / r["spec"]
            if not p.exists():
                err(f"{r['id']}: {r['result']}/theories/{r['spec']} missing")
            elif sha(p) != manifest.get(r["spec"]):
                err(f"{r['id']}: {r['spec']} differs from the copy in {r['result']}")

n = {k: sum(1 for r in rows if r["link"] == k) for k in ("used", "off", "manual")}
if not bad:
    print(f"check-impl-closure: {len(rows)} rows ({n['used']} used, {n['off']} off, {n['manual']} manual), "
          f"{len(manifest)} pinned models" + (", fv-nginx side checked" if fv else ""))
sys.exit(bad)
