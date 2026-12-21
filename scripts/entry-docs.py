#!/usr/bin/env python3
"""The entry documents are assembled from per-research-line fragments.

docs/results.md and the five entry documents under docs/ have regions

    <!-- BEGIN entry REGION -->
    ...
    <!-- END entry REGION -->

whose text is generated: it is the concatenation, in key order, of the
blocks that the fragment files docs/entry/*.md give for REGION.  A block
is

    <!-- entry REGION KEY -->
    text, up to the next block marker or the end of the file

with its trailing blank lines dropped (leading ones are kept).  KEY is an
integer; blocks with equal keys go in fragment-file name order.  Text in a
fragment file before its first marker is a comment and is ignored.

README.md has no generated region: it is a hand-maintained summary and
changes only when the project's positioning, core contributions or major
conclusions change, never because a research line adds results.
`generate` fails if README.md gains a region or grows past README_MAX
characters, so the home page cannot drift back into a results list.

Each research line owns one fragment file, so two branches that update
different lines touch different files and cannot conflict there.  A pull
request edits only the fragments; the generated regions are rewritten on
main, after the merge, by .github/workflows/entry-docs.yml (docs/ci.md).

A fragment never states a number the machine computes by hand: it writes a
placeholder such as {{ar.evidence}}, and `generate` fills in the value
computed from the registry (VALUES below, from scripts/ar-delta.py).  So
registering evidence changes no fragment, and two branches that each add
evidence do not conflict over a count.

The same holds for the regions that the AR scripts derive from the
registry (DERIVED: the statistics of docs/ar-i.md and ar-ii.md, the
evidence tables of docs/ar-iii.md, the generated parts of docs/ar-final.md
other than the history replay).  `generate` rewrites them too; a pull
request does not commit them, and main regenerates them after the merge.
CI regenerates them in the working tree before the AR checks read them.

Commands (run from anywhere):

  generate [--check]   rewrite the regions from the fragments and the
                       derived regions from the registry; with --check,
                       only report the documents that differ
  check-pr --base REV  fail if the working tree's regions (entry or
                       derived) differ from those at merge-base(REV, HEAD):
                       the change belongs in docs/entry/*.md or the registry
  reset --base REV     put back the regions of merge-base(REV, HEAD),
                       keeping every edit outside them
"""
import argparse, importlib.util, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, ".."))
DOCS = ["docs/results.md", "docs/architecture.md", "docs/theorems.md",
        "docs/limitations.md", "docs/roadmap.md", "docs/theory-guide.md"]
FRAG_DIR = "docs/entry"
README = "README.md"
README_MAX = 5000                     # characters, not bytes

BLOCK = re.compile(r"^<!-- entry ([a-z0-9-]+) (\d+) -->$")
BEGIN = re.compile(r"^<!-- BEGIN entry ([a-z0-9-]+) -->$")
END = re.compile(r"^<!-- END entry ([a-z0-9-]+) -->$")
PLACEHOLDER = re.compile(r"\{\{([a-z]+\.[a-z_]+)\}\}")

# Derived regions: (document, region name, begin marker, end marker).  The
# markers are those the AR scripts write; their text is regenerated, never
# committed by a pull request.
AR_STATS = ("<!-- BEGIN ar-stats (scripts/ar-graph.py write) -->", "<!-- END ar-stats -->")
AR_EVIDENCE = ("<!-- BEGIN ar-evidence (scripts/ar-evidence.py write) -->", "<!-- END ar-evidence -->")
AR_FINAL_DOC = "docs/ar-final.md"
AR_FINAL_PARTS = ["audit", "matrix", "conclusions", "boundary"]   # not "replay": it is written by hand-run ar-final.py write
DERIVED = ([("docs/ar-i.md", "ar-stats", *AR_STATS), ("docs/ar-ii.md", "ar-stats", *AR_STATS),
            ("docs/ar-iii.md", "ar-evidence", *AR_EVIDENCE)]
           + [(AR_FINAL_DOC, f"ar-final:{k}", f"<!-- ar-final:{k} -->", f"<!-- /ar-final:{k} -->") for k in AR_FINAL_PARTS])


class Error(Exception):
    pass


def _load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def values(root):
    """{placeholder: text}: the numbers the fragments may name."""
    return {k: str(v) for k, v in _load("ar_delta", "ar-delta.py").entry_values(root).items()}


def fill(frags, root):
    """Replace {{name}} in the fragments by the computed values."""
    if not any(PLACEHOLDER.search(t) for ts in frags.values() for t in ts):
        return frags
    vals = values(root)

    def sub(m):
        if m.group(1) not in vals:
            raise Error(f"{FRAG_DIR}: unknown placeholder {m.group(0)}; known: " + ", ".join(sorted(vals)))
        return vals[m.group(1)]
    return {r: [PLACEHOLDER.sub(sub, t) for t in ts] for r, ts in frags.items()}


def derived_span(text, begin, end):
    """(start, stop) of the text between the markers, or None."""
    i = text.find(begin)
    j = text.find(end, i + len(begin)) if i >= 0 else -1
    if i < 0 or j < 0:
        return None
    return i + len(begin), j


def derived_texts(text, doc):
    res = {}
    for d, name, b, e in DERIVED:
        if d == doc:
            sp = derived_span(text, b, e)
            if sp:
                res[name] = text[sp[0]:sp[1]]
    return res


def write_derived(root):
    """Rewrite the derived regions in place, in dependency order: the
    AR-FINAL audit reads the registry state the other two summarise."""
    G = _load("ar_graph", "ar-graph.py")
    g = G.Graph(root).build().validate()
    sums = g.summaries()
    region = G.stats_md(g.stats(sums), sums)
    for d in G.STATS_DOCS:
        p = os.path.join(root, d)
        if os.path.exists(p):
            t = open(p, encoding="utf-8").read()
            n = G.replace_region(t, region)
            if n is None:
                raise Error(f"{d}: no ar-stats region")
            if n != t:
                open(p, "w", encoding="utf-8").write(n)
    E = _load("ar_evidence", "ar-evidence.py")
    if os.path.exists(os.path.join(root, E.EXTERNAL)):
        R = E.Registry(root)
        R.check()
        p = R.path(E.REPORT)
        t = open(p, encoding="utf-8").read()
        n = E.replace_region(t, R.region())
        if n is None:
            raise Error(f"{E.REPORT}: no ar-evidence region")
        if n != t:
            open(p, "w", encoding="utf-8").write(n)
    if os.path.exists(os.path.join(root, AR_FINAL_DOC)):
        _load("ar_final", "ar-final.py").write(root, with_replay=False)


def has_derived(root):
    return any(os.path.exists(os.path.join(root, d)) for d, *_ in DERIVED) \
        and os.path.exists(os.path.join(root, "registry/assets.json"))


def read_fragments(root=ROOT):
    """{region: [text, ...]} in output order."""
    d = os.path.join(root, FRAG_DIR)
    blocks = {}
    for name in sorted(os.listdir(d)):
        if not name.endswith(".md"):
            continue
        cur = None
        with open(os.path.join(d, name), encoding="utf-8") as f:
            lines = f.read().split("\n")
        for i, line in enumerate(lines):
            m = BLOCK.match(line)
            if m:
                cur = [m.group(1), int(m.group(2)), name, i, []]
                blocks.setdefault(m.group(1), []).append(cur)
            elif line.startswith("<!-- entry ") or BEGIN.match(line) or END.match(line):
                raise Error(f"{FRAG_DIR}/{name}:{i + 1}: malformed marker: {line}")
            elif cur is not None:
                cur[4].append(line)
    out = {}
    for region, bs in blocks.items():
        bs.sort(key=lambda b: (b[1], b[2], b[3]))
        texts = []
        for b in bs:
            body = b[4]
            while body and body[-1].strip() == "":
                body = body[:-1]
            if not body:
                raise Error(f"{FRAG_DIR}/{b[2]}:{b[3] + 1}: empty block for {region}")
            texts.append("\n".join(body))
        out[region] = texts
    return out


def regions(text, where):
    """[(name, start, end)]: lines[start:end] is the content of the region."""
    lines = text.split("\n")
    res, open_ = [], None
    for i, line in enumerate(lines):
        mb, me = BEGIN.match(line), END.match(line)
        if mb:
            if open_:
                raise Error(f"{where}:{i + 1}: region {mb.group(1)} inside {open_[0]}")
            open_ = (mb.group(1), i + 1)
        elif me:
            if not open_ or open_[0] != me.group(1):
                raise Error(f"{where}:{i + 1}: END {me.group(1)} without its BEGIN")
            res.append((open_[0], open_[1], i))
            open_ = None
    if open_:
        raise Error(f"{where}: region {open_[0]} is not closed")
    return res


def region_texts(text, where):
    lines = text.split("\n")
    return {n: "\n".join(lines[s:e]) for n, s, e in regions(text, where)}


def assemble(text, where, frags, seen):
    lines = text.split("\n")
    out, last = [], 0
    for name, s, e in regions(text, where):
        if name in seen:
            raise Error(f"{where}: region {name} appears twice")
        seen.add(name)
        if name not in frags:
            raise Error(f"{where}: no fragment gives region {name}")
        out += lines[last:s]
        out += "\n".join(frags[name]).split("\n")
        last = e
    out += lines[last:]
    return "\n".join(out)


def check_readme(root=ROOT):
    p = os.path.join(root, README)
    if not os.path.exists(p):
        return
    with open(p, encoding="utf-8") as f:
        text = f.read()
    for line in text.split("\n"):
        if BEGIN.match(line) or END.match(line) or BLOCK.match(line):
            raise Error(f"{README} is maintained by hand and has no generated region; "
                        f"put research results in docs/results.md (via {FRAG_DIR}/)")
    if len(text) > README_MAX:
        raise Error(f"{README} has {len(text)} characters, more than {README_MAX}; "
                    "move detail to docs/results.md or another topic document")


def generate(root=ROOT, check=False):
    check_readme(root)
    frags = fill(read_fragments(root), root)
    seen, new = set(), {}
    for doc in DOCS:
        with open(os.path.join(root, doc), encoding="utf-8") as f:
            old = f.read()
        text = assemble(old, doc, frags, seen)
        if text != old:
            new[doc] = text
    unused = sorted(set(frags) - seen)
    if unused:
        raise Error("fragments name regions no entry document has: " + ", ".join(unused))
    if not check:                     # nothing is written unless everything assembled
        for doc, text in new.items():
            with open(os.path.join(root, doc), "w", encoding="utf-8") as f:
                f.write(text)
    changed = list(new)
    if has_derived(root):
        docs = sorted({d for d, *_ in DERIVED if os.path.exists(os.path.join(root, d))})
        before = {d: open(os.path.join(root, d), encoding="utf-8").read() for d in docs}
        try:
            write_derived(root)
            after = {d: open(os.path.join(root, d), encoding="utf-8").read() for d in docs}
        finally:
            if check:                 # --check leaves the tree as it was
                for d, t in before.items():
                    with open(os.path.join(root, d), "w", encoding="utf-8") as f:
                        f.write(t)
        changed += [d for d in docs if after[d] != before[d] and d not in changed]
    return changed


def git(root, *args):
    return subprocess.run(["git", "-C", root, *args], check=True,
                          capture_output=True, text=True).stdout


def base_texts(root, base):
    mb = git(root, "merge-base", base, "HEAD").strip()
    res = {}
    for doc in DOCS + sorted({d for d, *_ in DERIVED}):
        try:
            res[doc] = git(root, "show", f"{mb}:{doc}")
        except subprocess.CalledProcessError:
            res[doc] = ""
    return mb, res


def check_pr(root, base):
    mb, olds = base_texts(root, base)
    bad = []
    for doc in DOCS:
        old = region_texts(olds[doc], f"{mb[:12]}:{doc}")
        with open(os.path.join(root, doc), encoding="utf-8") as f:
            new = region_texts(f.read(), doc)
        for name, t in new.items():
            if name in old and old[name] != t:
                bad.append(f"{doc}: region {name}")
    for doc in sorted({d for d, *_ in DERIVED}):
        p = os.path.join(root, doc)
        if not os.path.exists(p) or not olds.get(doc):
            continue
        old = derived_texts(olds[doc], doc)
        new = derived_texts(open(p, encoding="utf-8").read(), doc)
        for name, t in new.items():
            if name in old and old[name] != t:
                bad.append(f"{doc}: derived region {name}")
    return bad


def reset(root, base):
    mb, olds = base_texts(root, base)
    changed = []
    for doc in DOCS:
        old = region_texts(olds[doc], f"{mb[:12]}:{doc}")
        p = os.path.join(root, doc)
        with open(p, encoding="utf-8") as f:
            text = f.read()
        lines = text.split("\n")
        out, last = [], 0
        for name, s, e in regions(text, doc):
            out += lines[last:s]
            out += (old[name] if name in old else "\n".join(lines[s:e])).split("\n")
            last = e
        out += lines[last:]
        new = "\n".join(out)
        if new != text:
            changed.append(doc)
            with open(p, "w", encoding="utf-8") as f:
                f.write(new)
    for doc in sorted({d for d, *_ in DERIVED}):
        p = os.path.join(root, doc)
        if not os.path.exists(p) or not olds.get(doc):
            continue
        text = open(p, encoding="utf-8").read()
        new = text
        for d, name, b, e in DERIVED:
            if d != doc:
                continue
            so, sn = derived_span(olds[doc], b, e), derived_span(new, b, e)
            if so and sn:
                new = new[:sn[0]] + olds[doc][so[0]:so[1]] + new[sn[1]:]
        if new != text:
            changed.append(doc)
            with open(p, "w", encoding="utf-8") as f:
                f.write(new)
    return changed


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--root", default=ROOT)
    sub = ap.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate")
    g.add_argument("--check", action="store_true")
    for c in ("check-pr", "reset"):
        sub.add_parser(c).add_argument("--base", required=True)
    a = ap.parse_args(argv)
    try:
        if a.cmd == "generate":
            changed = generate(a.root, a.check)
            for d in changed:
                print(("out of date: " if a.check else "regenerated: ") + d)
            if a.check and changed:
                return 1
            if not changed:
                print("entry documents match docs/entry/")
            return 0
        if a.cmd == "check-pr":
            generate(a.root, check=True)          # the fragments must parse
            bad = check_pr(a.root, a.base)
            for b in bad:
                print(f"error: {b} was edited by hand or committed; it is generated "
                      + ("from the registry" if "derived" in b else f"from {FRAG_DIR}/*.md"))
            if bad:
                print(f"Edit the fragments in {FRAG_DIR}/ or the registry instead and put the regions back with\n"
                      f"  scripts/entry-docs.py reset --base {a.base}\n"
                      "Main regenerates them after the merge (docs/ci.md).")
                return 1
            print("no generated region edited by hand")
            return 0
        for d in reset(a.root, a.base):
            print("reset: " + d)
        return 0
    except Error as e:
        print(f"error: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
