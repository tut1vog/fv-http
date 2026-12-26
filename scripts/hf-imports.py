#!/usr/bin/env python3
"""HF principle 3 (docs/hf-i-a-v1.md): the protocol definitions of HF rest on
no security notion, no TD conclusion, no implementation model and no Profile
v1-v3.

The whole import closure of theories/HF*.v, not only the direct imports, has
to lie in ALLOWED, the RFC layer.  A new module is added to ALLOWED by hand,
after reading it.  `--self-test` checks that a module outside is reported
with the path to it.

Exit status: 0 when the closure lies in ALLOWED."""
import glob
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("hs_imports", os.path.join(HERE, "hs-imports.py"))
hs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(hs)

ALLOWED = set("""
Abnf Bytes Grammar Spec Viable Exec Facts Mono Prefix Early Wait Dead Sound Complete Main SpRun
H1Ser RSer FwdSer Response RRole Proxy
Conditional Range Cache CacheMore HpackTables QpackStatic Origin AuditFixes Server ClientReq LastHop SenderRules Client206 Sender
""".split())


def outside(roots, deps):
    """{module outside ALLOWED: the import path that reaches it}, over the closure of roots."""
    seen, bad, todo = set(roots), {}, [(r, [r]) for r in roots]
    while todo:
        m, path = todo.pop()
        for d in deps(m):
            if d in seen:
                continue
            seen.add(d)
            if d not in ALLOWED and d not in roots:
                bad[d] = path + [d]
            else:
                todo.append((d, path + [d]))
    return bad


def read_deps(m):
    with open(f"theories/{m}.v", encoding="utf-8") as f:
        return hs.imports(f.read())


def self_test():
    g = {"HFx": ["Spec"], "Spec": ["SDCore"], "SDCore": []}
    assert outside(["HFx"], g.get) == {"SDCore": ["HFx", "Spec", "SDCore"]}
    assert outside(["HFx"], {"HFx": ["Spec"], "Spec": ["Bytes"], "Bytes": []}.get) == {}
    print("hf-imports: self-test ok")


def main():
    if "--self-test" in sys.argv:
        self_test()
        return 0
    os.chdir(os.path.dirname(HERE))
    roots = sorted(os.path.basename(f)[:-2] for f in glob.glob("theories/HF*.v"))
    bad = outside(roots, read_deps)
    for path in bad.values():
        print("error: outside the RFC layer: " + " -> ".join(path), file=sys.stderr)
    if not bad:
        print(f"hf-imports: the import closure of {' '.join(roots)} is in the RFC layer")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
