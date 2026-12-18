#!/usr/bin/env python3
"""Profile v1 freeze (BI01, review H03): checks docs/profile-v1-freeze.txt.

Two parts of the manifest:

- semantic: the Rocq sources the v1 semantics is made of ([spec] and its
  dependencies, the probes and [facc]).  Each is hashed with comments
  removed and whitespace collapsed, so a comment or layout edit is not a
  semantic change, and any edit to a definition or proof is.
- interface: the text of the baseline propositions of theories/ProfileV1.v
  (V1Identification ... V1Limits, V1Compatible), whitespace collapsed.

A deliberate change runs this script with --update and records, in
docs/profile-v1.md (section "冻结记录"), what changed and which results it
affects.  Run from anywhere; exits 1 on a mismatch.
"""
import hashlib, os, re, sys

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
os.chdir(root)

MANIFEST = "docs/profile-v1-freeze.txt"
SEMANTIC = ["theories/Bytes.v", "theories/Abnf.v", "theories/Grammar.v", "theories/Spec.v",
            "theories/Viable.v", "theories/Exec.v", "theories/H1Infer.v"]
INTERFACE_FILE = "theories/ProfileV1.v"
INTERFACE = ["V1Identification", "V1Algebra", "V1Coverage", "V1Abstraction", "V1Limits", "V1Compatible"]


def strip_comments(s):
    """Removes Rocq comments (nested), keeping string literals."""
    out, i, depth, n = [], 0, 0, len(s)
    while i < n:
        if depth == 0 and s[i] == '"':
            j = i + 1
            while j < n:
                if s[j] == '"':
                    if j + 1 < n and s[j + 1] == '"':
                        j += 2
                        continue
                    break
                j += 1
            out.append(s[i:j + 1])
            i = j + 1
        elif s.startswith("(*", i):
            depth += 1
            i += 2
        elif depth > 0 and s.startswith("*)", i):
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(s[i])
            i += 1
    return "".join(out)


def digest(text):
    return hashlib.sha256(" ".join(text.split()).encode()).hexdigest()


def interface_text(src, name):
    m = re.search(r"^Definition " + name + r"\b.*?(?=\n\s*\n)", src, re.S | re.M)
    if not m:
        sys.exit(f"error: Definition {name} not found in {INTERFACE_FILE}")
    return m.group(0)


def current():
    rows = []
    for f in SEMANTIC:
        rows.append(("semantic", f, digest(strip_comments(open(f).read()))))
    src = strip_comments(open(INTERFACE_FILE).read())
    for name in INTERFACE:
        rows.append(("interface", name, digest(interface_text(src, name))))
    return rows


def main():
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
