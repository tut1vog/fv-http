#!/usr/bin/env python3
"""SD171: check the v1.0 core-definition release list in docs/smuggling-core-v1.md.

Between <!-- sd-core:interface:begin/end -->, every `Module.name` in the first
column must be a definition of docs/smuggling-candidates-frozen.txt; the
fingerprint line is sha256 over their frozen hashes, in list order, so any
change to a stable definition shows here.  Between <!-- sd-core:theorems:begin/end -->,
every `Module.name` in the first column must be a Theorem, Lemma or Corollary
of theories/Module.v (check-sd checks that each is closed).

  python3 scripts/sd-core.py            print the fingerprint
  python3 scripts/sd-core.py --check D  check document D
"""
import hashlib, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOC = ROOT / "docs/smuggling-core-v1.md"

def block(doc, tag):
    b, e = f"<!-- sd-core:{tag}:begin -->", f"<!-- sd-core:{tag}:end -->"
    return doc[doc.index(b):doc.index(e)]

def names(text):
    return re.findall(r"^\| `(SD[A-Za-z0-9]*\.[A-Za-z0-9_']+)`", text, re.M)

def frozen():
    h, cur = {}, None
    for line in (ROOT / "docs/smuggling-candidates-frozen.txt").read_text().splitlines():
        m = re.match(r"^## (\S+)", line)
        if m: cur = m.group(1)
        elif line.startswith("sha256 ") and cur: h[cur] = line.split()[1]
    return h

def fingerprint(iface):
    fz = frozen()
    missing = [n for n in iface if n not in fz]
    if missing: sys.exit(f"error: not frozen: {', '.join(missing)}")
    return hashlib.sha256("\n".join(f"{n} {fz[n]}" for n in iface).encode()).hexdigest()

def main():
    path = pathlib.Path(sys.argv[2]) if len(sys.argv) == 3 and sys.argv[1] == "--check" else DOC
    doc = path.read_text()
    iface = names(block(doc, "interface"))
    fp = fingerprint(iface)
    if len(sys.argv) != 3:
        print(fp); return
    m = re.search(r"v1\.0 fingerprint: `([0-9a-f]{64})`", doc)
    if not m or m.group(1) != fp: sys.exit(f"error: {path} fingerprint is stale, now {fp}")
    bad = []
    for n in names(block(doc, "theorems")):
        mod, nm = n.split(".", 1)
        src = (ROOT / "theories" / f"{mod}.v")
        if not src.exists() or not re.search(rf"^\s*(Theorem|Lemma|Corollary) {re.escape(nm)}\b", src.read_text(), re.M):
            bad.append(n)
    if bad: sys.exit(f"error: not a result of its module: {', '.join(bad)}")
    print(f"ok: {len(iface)} stable definitions match the v1.0 fingerprint; {len(names(block(doc, 'theorems')))} core theorems found")

main()
