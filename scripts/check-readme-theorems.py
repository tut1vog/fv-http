#!/usr/bin/env python3
"""Checks that every theorem quoted in the ```coq blocks of README.md,
docs/results.md and docs/theorems.md states
what the source states: same name, same hypotheses, same conclusion.

The README writes `Theorem n : forall a b, H -> C.` (or keeps the source's
binders); the source writes `Theorem n a b : H -> C.`.  Binders are
dropped on both sides and the rest is compared with whitespace
normalized.  A README statement that ends in "..." only has to be a
prefix of the source statement.  Run from anywhere; exits 1 on a
mismatch.  (External review F09: README had dropped premises.)
"""
import glob, os, re, sys

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
os.chdir(root)

def norm(s):
    s = " ".join(s.split())
    s = s.replace("( ", "(").replace(" )", ")").replace("(1,1)", "(1, 1)")
    s = s.strip()
    if s.endswith("...") or not s.endswith("."):
        return s
    return s[:-1].strip()

def top_split(s, sep):
    """Index of the first `sep` at bracket depth 0, or -1."""
    d = 0
    i = 0
    while i < len(s):
        c = s[i]
        if c in "([{": d += 1
        elif c in ")]}": d -= 1
        elif d == 0 and s.startswith(sep, i): return i
        i += 1
    return -1

def body_readme(s):
    s = norm(s)
    if s.startswith(":"):
        s = s[1:].strip()
        if s.startswith("forall "):
            k = top_split(s, ",")
            s = s[k + 1:].strip()
        return s
    k = top_split(s, " : ")          # binders kept, as in the source
    return s[k + 3:].strip() if k >= 0 else s

def body_src(s):
    s = norm(s)
    if s.startswith(":"): return s[1:].strip()
    k = top_split(s, " : ")
    return s[k + 3:].strip() if k >= 0 else s

src = {}
for f in glob.glob("theories/*.v") + glob.glob("implementations/nginx/bridge/*.v"):
    t = open(f, encoding="utf-8").read()
    for m in re.finditer(r"^(?:Theorem|Corollary|Lemma)\s+(\w+)(.*?)\bProof\b", t, re.S | re.M):
        src.setdefault(m.group(1), []).append(body_src(m.group(2)))

readme = "\n".join(open(f, encoding="utf-8").read() for f in ("README.md", "docs/results.md", "docs/theorems.md"))
bad = 0
n = 0
for b in re.findall(r"```coq\n(.*?)```", readme, re.S):
    b = re.sub(r"\(\*.*?\*\)", "", b, flags=re.S)
    for m in re.finditer(r"^(?:Theorem|Corollary|Lemma)\s+(\w+)(.*?)(?=^(?:Theorem|Corollary|Lemma)\s|\Z)", b, re.S | re.M):
        n += 1
        name, rd = m.group(1), body_readme(m.group(2))
        cands = src.get(name)
        if not cands:
            print(f"error: README theorem {name} not found in theories/"); bad += 1; continue
        def ok(sv):
            if rd.endswith("..."):
                return sv.startswith(rd[:-3].rstrip())
            return sv == rd
        if not any(ok(sv) for sv in cands):
            print(f"error: README statement of {name} differs from the source\n  README: {rd}\n  source: {cands[0]}")
            bad += 1
print(f"{n} README theorem statements checked, {bad} mismatches")

# Qualified names `Module.name` in the index documents must name something
# that Module.v (theories/ or implementations/nginx/bridge/) defines.
mods = {}
for f in glob.glob("theories/*.v") + glob.glob("implementations/nginx/bridge/*.v"):
    mods[os.path.basename(f)[:-2]] = f
KW = r"(?:Theorem|Lemma|Corollary|Fact|Proposition|Remark|Definition|Fixpoint|Inductive|Record|Class|CoInductive|Variant|Notation|Let)"
idx_bad = 0
idx_n = 0
for doc in ("README.md", "docs/results.md", "docs/theorems.md", "docs/architecture.md", "docs/limitations.md", "docs/theory-guide.md"):
    if not os.path.exists(doc):
        continue
    text = open(doc, encoding="utf-8").read()
    for mod, name in sorted(set(re.findall(r"`([A-Z][A-Za-z0-9]*)\.([A-Za-z_][A-Za-z0-9_']*)`", text))):
        if mod not in mods:
            continue
        idx_n += 1
        t = open(mods[mod], encoding="utf-8").read()
        if not re.search(r"^\s*" + KW + r"\s+" + re.escape(name) + r"\b", t, re.M):
            print(f"error: {doc}: `{mod}.{name}` is not defined in {mods[mod]}")
            idx_bad += 1
print(f"{idx_n} qualified names in index documents checked, {idx_bad} missing")
bad += idx_bad
sys.exit(1 if bad else 0)
