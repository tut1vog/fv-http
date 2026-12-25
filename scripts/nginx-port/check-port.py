#!/usr/bin/env python3
"""Integrity of the nginx port (docs/nginx-port.md), from this repository alone.

1. Every ported file in implementations/nginx/units.tsv exists and has the
   sha256 the fv-nginx file had at the recorded commit; every file under
   model/, proofs/, clight/ and difftest/ is listed there (nothing unrecorded).
2. One authoritative copy of each nginx model: no other .v file in the
   repository has the name of a file in implementations/nginx/model/.
3. Nothing builds against or imports fv-nginx: no build file, script or CI step
   reads an fv-nginx checkout (FV_NGINX) or clones tut1vog/fv-nginx.
usage: scripts/nginx-port/check-port.py"""
import hashlib, os, re, sys

root = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
ng = os.path.join(root, "implementations", "nginx")
err = []

def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()

listed = set()
n = 0
for line in open(os.path.join(ng, "units.tsv")):
    if line.startswith("#") or line.startswith("unit\t"):
        continue
    unit, role, orig, ported, h = line.rstrip("\n").split("\t")
    if ported in ("-",) or role == "replaced":
        continue
    listed.add(ported)
    p = os.path.join(ng, ported)
    n += 1
    if not os.path.exists(p):
        err.append(f"{unit}: {ported} missing")
    elif sha(p) != h:
        err.append(f"{unit}: {ported} differs from fv-nginx {orig}")
# Models no VST unit stages: used by bridge/ and e2e/ only.
BRIDGE_ONLY = {"model/SpecHeadersIn.v", "model/SpecTarget.v", "model/SpecHostCheck.v", "model/SpecPrhCall.v", "model/SpecJoin.v"}
for d in ("model", "proofs", "clight", "difftest"):
    for dp, _, fs in os.walk(os.path.join(ng, d)):
        for f in fs:
            rel = os.path.relpath(os.path.join(dp, f), ng)
            if f == "dune" and d == "model":
                continue
            if rel not in listed | BRIDGE_ONLY:
                err.append(f"{rel}: not in units.tsv")

models = set(os.listdir(os.path.join(ng, "model")))
skip = {os.path.join(ng, x) for x in ("model", "proofs", "_build")}
for dp, dns, fs in os.walk(root):
    dns[:] = [x for x in dns if os.path.join(dp, x) not in skip and x not in (".git", "_build")]
    for f in fs:
        if f.endswith(".v") and f in models:
            err.append(f"{os.path.relpath(os.path.join(dp, f), root)}: second copy of model/{f}")

pat = re.compile(r"FV_NGINX\b|tut1vog/fv-nginx|github\.com/[^ ]*/fv-nginx")
for top in ("scripts", ".github", "implementations", "theories", "common"):
    for dp, dns, fs in os.walk(os.path.join(root, top)):
        dns[:] = [x for x in dns if x != "_build"]
        for f in fs:
            p = os.path.join(dp, f)
            if p == os.path.abspath(__file__) or p.endswith("import.py"):
                continue  # the importer reads a checkout by design; never run in CI
            if f.endswith((".py", ".sh", ".yml", ".yaml", "Makefile", "dune", ".nix")):
                for i, l in enumerate(open(p, errors="replace"), 1):
                    if pat.search(l):
                        err.append(f"{os.path.relpath(p, root)}:{i}: refers to fv-nginx: {l.strip()[:80]}")
base = {}
for line in open(os.path.join(ng, "port-baseline.tsv")):
    if line.startswith("#") or line.startswith("unit\t"):
        continue
    c = line.rstrip("\n").split("\t")
    base[(c[0], c[3])] = c[4]
changed = added = 0
for line in open(os.path.join(ng, "units.tsv")):
    if line.startswith("#") or line.startswith("unit\t"):
        continue
    c = line.rstrip("\n").split("\t")
    if c[3] == "-" or c[1] == "replaced":
        continue
    if (c[0], c[3]) not in base:
        added += 1
    elif base[(c[0], c[3])] != c[4]:
        changed += 1
        print(f"note: {c[0]}: {c[3]} changed since the port")

for e in err:
    print("error:", e)
print(f"since the port: {changed} files changed, {added} added (port-baseline.tsv)")
print(f"{n} ported files checked, {len([m for m in models if m.endswith('.v')])} models, {len(err)} errors")
sys.exit(1 if err else 0)
