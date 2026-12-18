#!/usr/bin/env python3
"""Z04: list the Section variables and hypotheses in the Require closure
of the final theorems' files (docs/trusted-base.md section 7).

Source-level listing, not a Rocq query: it shows every place a free input
can enter.  Section 7 of docs/trusted-base.md says which of them stay
free in the final statements and what constrains them.

Usage: scripts/free-inputs.py [Root ...]   (default: the section 6 files)
"""
import os
import re
import sys

ROOTS = ["XSpec", "SFChain", "H2Run", "H3Run", "CrossOrigin"]
THEORIES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "theories")
REQ = re.compile(r"From FvHttp Require(?: Import| Export)?\s+([^.]*)\.")
VAR = re.compile(r"\s*(Variables?|Hypothes[ie]s|Context)\b")


def deps(name):
    with open(os.path.join(THEORIES, name + ".v")) as f:
        src = f.read()
    return {n for m in REQ.finditer(src) for n in m.group(1).split()
            if os.path.exists(os.path.join(THEORIES, n + ".v"))}


def closure(roots):
    seen, todo = set(), list(roots)
    while todo:
        x = todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend(deps(x))
    return sorted(seen)


def main():
    files = closure(sys.argv[1:] or ROOTS)
    total = 0
    for f in files:
        with open(os.path.join(THEORIES, f + ".v")) as h:
            for i, line in enumerate(h, 1):
                if VAR.match(line):
                    total += 1
                    print(f"{f}.v:{i}: {line.strip()}")
    print(f"# {len(files)} files, {total} declarations", file=sys.stderr)


if __name__ == "__main__":
    main()
