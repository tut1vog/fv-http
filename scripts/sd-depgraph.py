#!/usr/bin/env python3
"""SD151: the dependency graph of the SD branch, file by file.

For every theories/SD*.v (and the support files JointRun.v), the SD
files it requires directly, read off the `From FvHttp Require` lines
(as scripts/dep-graph.py does), its depth in the graph, and its counts
of definitions and results.  Usage:
  scripts/sd-depgraph.py                 print the generated section
  scripts/sd-depgraph.py --check FILE    exit 1 if FILE's section differs
"""
import re, sys, pathlib
root = pathlib.Path(__file__).resolve().parent.parent / "theories"
BEGIN, END = "<!-- sd-depgraph:begin -->", "<!-- sd-depgraph:end -->"
files = sorted(p.stem for p in root.glob("SD*.v")) + ["JointRun"]

def src(name):
    return re.sub(r"\(\*.*?\*\)", "", (root / f"{name}.v").read_text(), flags=re.S)

def deps(name):
    out = []
    for m in re.finditer(r"From\s+FvHttp\s+Require(?:\s+(?:Import|Export))?\s+([^.]*)\.", src(name)):
        out += m.group(1).split()
    return sorted(set(d for d in out if d in files and d != name))

D = {f: deps(f) for f in files}
depth = {}
def dep(f):
    if f not in depth:
        depth[f] = 1 + max((dep(d) for d in D[f]), default=-1)
    return depth[f]

def counts(f):
    s = src(f)
    nd = len(re.findall(r"^\s*(?:Definition|Fixpoint|Inductive|Record)\s", s, flags=re.M))
    nt = len(re.findall(r"^\s*(?:Theorem|Lemma|Corollary)\s", s, flags=re.M))
    return nd, nt

def section():
    lines = [BEGIN, "", "| 文件 | 层 | 定义 | 结论 | 直接依赖的 SD 文件 |", "| --- | --- | --- | --- | --- |"]
    for f in sorted(files, key=lambda f: (dep(f), f)):
        nd, nt = counts(f)
        lines.append(f"| `{f}` | {dep(f)} | {nd} | {nt} | {', '.join(D[f]) or '—'} |")
    lines += ["", END]
    return "\n".join(lines) + "\n"

if len(sys.argv) == 3 and sys.argv[1] == "--check":
    doc = pathlib.Path(sys.argv[2]).read_text()
    cur = doc[doc.index(BEGIN):doc.index(END) + len(END)] + "\n"
    if cur != section():
        sys.exit(f"error: {sys.argv[2]} dependency graph is stale (scripts/sd-depgraph.py)")
    print("ok: SD dependency graph matches")
else:
    sys.stdout.write(section())
