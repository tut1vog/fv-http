#!/usr/bin/env python3
"""HS152: what the HS line's theorems depend on, and what they do not.

Computes the import closure of theories/HS*.v inside the FvHttp project and
checks two things:

  * no module of another research line that is still in flight is in the
    closure (HF*, HI*, H1Joint, SDII*): HS's results must not quietly
    depend on definitions that are not yet on main;
  * every module another line has *changed* under HS (passed with
    --changed) is reported, so the HS report can name it.

Usage:
    python3 scripts/hs-deps.py [--changed Client,CacheMore,...] [--list]

Exit status 1 on a banned module in the closure.
"""

import argparse
import glob
import os
import re
import sys

REQUIRE = re.compile(r"From\s+FvHttp\s+Require\s+(?:Import\s+|Export\s+)?(.*?)\.(?=\s|$)", re.S)

# Lines whose definitions HS must not consume before they land on main.
IN_FLIGHT = re.compile(r"^(HF|HI|H1Joint|SDII)")


def imports(path):
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    mods = []
    for m in REQUIRE.finditer(text):
        mods += m.group(1).split()
    return mods


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--changed", default="",
                    help="comma-separated modules another line has changed")
    ap.add_argument("--list", action="store_true", help="print the closure")
    args = ap.parse_args()

    dep = {}
    for path in glob.glob("theories/*.v"):
        dep[os.path.basename(path)[:-2]] = imports(path)

    roots = sorted(m for m in dep if m.startswith("HS"))
    if not roots:
        print("error: no theories/HS*.v found", file=sys.stderr)
        return 1

    seen, stack = set(), [m for r in roots for m in dep[r]]
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack += dep.get(m, [])
    outside = sorted(m for m in seen if not m.startswith("HS"))

    if args.list:
        for m in outside:
            print(m)

    print("hs-deps: %d HS files, %d modules in the closure outside HS"
          % (len(roots), len(outside)))

    bad = sorted(m for m in outside if IN_FLIGHT.match(m))
    if bad:
        print("error: HS depends on another line's in-flight modules: %s"
              % ", ".join(bad), file=sys.stderr)
        return 1
    print("hs-deps: no in-flight module of another line in the closure")

    changed = [m.strip() for m in args.changed.split(",") if m.strip()]
    if changed:
        hit = sorted(set(changed) & set(outside))
        miss = sorted(set(changed) - set(outside))
        print("hs-deps: changed and in the closure: %s"
              % (", ".join(hit) if hit else "none"))
        print("hs-deps: changed and outside the closure: %s"
              % (", ".join(miss) if miss else "none"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
