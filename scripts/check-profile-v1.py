#!/usr/bin/env python3
"""Profile v1 freeze (BI01, review H03): checks docs/profile-v1-freeze.txt.

Two parts of the manifest:

- semantic: the Rocq sources the v1 semantics is made of ([spec] and its
  dependencies, the probes and [facc]).  Each is hashed with comments
  removed and layout collapsed by a small Rocq lexer ([scan]): comments
  (nested, with strings inside) become one space, so they never join two
  tokens; layout outside string literals collapses to one space; string
  literals (with their "" escapes) are kept byte for byte.  A comment or
  layout edit is not a semantic change; any edit to a token is.
- interface: the sentence [Definition NAME ... .] of each baseline
  proposition of theories/ProfileV1.v (V1Identification ... V1Limits,
  V1Compatible), cut at the first '.' outside strings and comments that is
  followed by layout (so blank lines inside it and qualified names such as
  [InferResult.decode] do not cut it), normalized the same way.

Regression tests: scripts/test_check_profile_v1.py (BJ02).

A deliberate change runs this script with --update and records, in
docs/profile-v1.md (section "冻结记录"), what changed and which results it
affects.  Run from anywhere; exits 1 on a mismatch.
"""
import hashlib, os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")

MANIFEST = "docs/profile-v1-freeze.txt"
SEMANTIC = ["theories/Bytes.v", "theories/Abnf.v", "theories/Grammar.v", "theories/Spec.v",
            "theories/Viable.v", "theories/Exec.v", "theories/H1Infer.v"]
INTERFACE_FILE = "theories/ProfileV1.v"
INTERFACE = ["V1Identification", "V1Algebra", "V1Coverage", "V1Abstraction", "V1Limits", "V1Compatible"]


def scan(s):
    """Splits Rocq source into ("str", literal) and ("code", text) pieces,
    dropping comments (nested; a quote inside a comment opens a string, as
    in Rocq's lexer).  A comment becomes a space, so it never joins two
    tokens."""
    pieces, buf, i, n = [], [], 0, len(s)

    def read_string(j):
        # s[j] == '"'; returns the index after the closing quote ("" escapes ")
        j += 1
        while j < n:
            if s[j] == '"':
                if j + 1 < n and s[j + 1] == '"':
                    j += 2
                    continue
                return j + 1
            j += 1
        sys.exit("error: unterminated string literal")

    while i < n:
        if s[i] == '"':
            if buf:
                pieces.append(("code", "".join(buf)))
                buf = []
            j = read_string(i)
            pieces.append(("str", s[i:j]))
            i = j
        elif s.startswith("(*", i):
            depth, i = 1, i + 2
            while depth and i < n:
                if s.startswith("(*", i):
                    depth, i = depth + 1, i + 2
                elif s.startswith("*)", i):
                    depth, i = depth - 1, i + 2
                elif s[i] == '"':
                    i = read_string(i)
                else:
                    i += 1
            if depth:
                sys.exit("error: unterminated comment")
            buf.append(" ")
        else:
            buf.append(s[i])
            i += 1
    if buf:
        pieces.append(("code", "".join(buf)))
    return pieces


def normalize(pieces):
    """Collapses layout outside string literals to one space; literals stay
    byte for byte."""
    out = []
    for kind, text in pieces:
        out.append(text if kind == "str" else re.sub(r"\s+", " ", text))
    return "".join(out).strip()


def digest_source(src):
    return hashlib.sha256(normalize(scan(src)).encode()).hexdigest()


def locate(src, name, kinds=("Definition",), where="source"):
    """Finds the one sentence [KIND NAME ...] of live code (BX review P1):
    the source is scanned first, so a definition inside a comment or a
    string literal is never picked; the keyword must start its line (after
    layout).  Returns the sentence, normalized.  Fails when the name is
    defined nowhere or more than once."""
    pieces = scan(src)
    code = "".join(t if k == "code" else " " * len(t) for k, t in pieces)
    pat = re.compile(r"^[ \t]*(?:" + "|".join(kinds) + r") " + re.escape(name) + r"(?![A-Za-z0-9_'])", re.M)
    hits = [m.start() for m in pat.finditer(code)]
    if not hits:
        sys.exit(f"error: {'/'.join(kinds)} {name} not found in {where}")
    if len(hits) > 1:
        sys.exit(f"error: {name} is defined {len(hits)} times in {where}")
    text = "".join(t for _, t in pieces)
    # [code] blanks string literals in place and drops each comment to one
    # space, as [text] does, so offsets agree.
    return definition_from(text, hits[0])


def interface_text(src, name):
    return locate(src, name, ("Definition",), INTERFACE_FILE)


def definition_from(src, start):
    pieces, acc = scan(src[start:]), []
    for kind, text in pieces:
        if kind == "code":
            m = re.search(r"\.(?=\s|$)", text)
            if m:
                acc.append((kind, text[:m.end()]))
                return normalize(acc)
        acc.append((kind, text))
    sys.exit("error: unterminated sentence")


def current():
    rows = []
    for f in SEMANTIC:
        rows.append(("semantic", f, digest_source(open(f).read())))
    src = open(INTERFACE_FILE).read()
    for name in INTERFACE:
        rows.append(("interface", name, hashlib.sha256(interface_text(src, name).encode()).hexdigest()))
    return rows


def main():
    os.chdir(ROOT)
    rows = current()
    if "--update" in sys.argv:
        with open(MANIFEST, "w") as fh:
            fh.write("# Profile v1 freeze: see scripts/check-profile-v1.py and docs/profile-v1.md.\n")
            for kind, name, h in rows:
                fh.write(f"{kind} {name} {h}\n")
        print(f"wrote {MANIFEST}")
        return
    want = {}
    for line in open(MANIFEST):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        kind, name, h = line.split()
        want[(kind, name)] = h
    bad = 0
    for kind, name, h in rows:
        w = want.pop((kind, name), None)
        if w != h:
            bad += 1
            print(f"mismatch: {kind} {name}: manifest {w}, now {h}")
    for kind, name in want:
        bad += 1
        print(f"mismatch: {kind} {name} is in the manifest but no longer checked")
    if bad:
        print(f"{bad} mismatches: Profile v1 changed; if deliberate, run with --update and record it in docs/profile-v1.md")
        sys.exit(1)
    print(f"ok: Profile v1 freeze, {len(rows)} entries ({len(SEMANTIC)} semantic sources, {len(INTERFACE)} interface statements)")


if __name__ == "__main__":
    main()
