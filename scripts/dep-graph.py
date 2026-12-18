#!/usr/bin/env python3
"""Z08: the trusted dependency graph of the final theorems.

Prints, for each file of the chain layer, the FvHttp files it requires
directly, then the size of its transitive closure.  Source-level scan of
`From FvHttp Require` lines, as scripts/free-inputs.py does.
Usage: scripts/dep-graph.py [--mermaid]
"""
import re, sys, pathlib
root = pathlib.Path(__file__).resolve().parent.parent / "theories"
LAYER = ["ChainTrace", "H2Chain", "H3Chain", "SFChain", "CrossOrigin", "XSpec",
         "H2Accept", "H3Bound", "ChainSecure", "H2Run", "H3Run", "Sat", "H2Glue", "StreamTrace", "H2Early", "H2EarlyRun", "H3Early", "H3EarlyRun"]

def deps(name):
    src = (root / f"{name}.v").read_text()
    src = re.sub(r"\(\*.*?\*\)", "", src, flags=re.S)
    out = []
    for m in re.finditer(r"From\s+FvHttp\s+Require(?:\s+(?:Import|Export))?\s+([^.]*)\.", src):
        out += m.group(1).split()
    return sorted(set(out))

def closure(name, seen=None):
    seen = set() if seen is None else seen
    for d in deps(name):
        if d not in seen:
            seen.add(d)
            closure(d, seen)
    return seen

if "--mermaid" in sys.argv:
    print("graph TD")
    for f in LAYER:
        for d in deps(f):
            if d in LAYER:
                print(f"  {f} --> {d}")
else:
    print("| 文件 | 直接依赖（链层内） | 直接依赖（链层外） | 传递闭包大小 |")
    print("| --- | --- | --- | --- |")
    for f in LAYER:
        ds = deps(f)
        inl = [d for d in ds if d in LAYER]
        outl = [d for d in ds if d not in LAYER]
        print(f"| `{f}` | {', '.join(inl) or '—'} | {', '.join(outl)} | {len(closure(f))} |")
