#!/usr/bin/env python3
"""HS152: what the HS line's theorems depend on, and what they do not.

Computes the import closure of theories/HS*.v inside the FvHttp project and
reports it.  The only thing it refuses is a dependency on a module that is
not in the baseline commit yet, which is decided by looking at that commit,
not by the module's name (HS-F72): HS may consume another line's
definitions as soon as they land, and nothing about a name says whether
they have.

  * --baseline REV (default origin/main, skipped when the revision is not
    available): every module in the closure must exist in REV's
    theories/.  A module of this branch's own is in the diff under review,
    so it is listed as new, not refused.
  * --changed A,B,...: report which of these modules the closure hits, so
    a report can name the ones another line has touched under HS.

Usage:
    python3 scripts/hs-deps.py [--baseline origin/main] [--changed Client,...] [--list]

Exit status 1 when a module in the closure is missing from the baseline
and is not a file of this working tree.
"""

import argparse
import glob
import os
import re
import subprocess
import sys

REQUIRE = re.compile(r"From\s+FvHttp\s+Require\s+(?:Import\s+|Export\s+)?(.*?)\.(?=\s|$)", re.S)


def imports(path):
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    mods = []
    for m in REQUIRE.finditer(text):
        mods += m.group(1).split()
    return mods


def baseline_modules(rev):
    """The FvHttp modules present in rev, or None when rev is unavailable."""
    try:
        out = subprocess.run(["git", "ls-tree", "-r", "--name-only", rev, "theories/"],
                             capture_output=True, text=True, check=True).stdout
    except (subprocess.CalledProcessError, FileNotFoundError):
        return None
    mods = set()
    for line in out.splitlines():
        if line.endswith(".v"):
            mods.add(os.path.basename(line)[:-2])
    return mods or None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--baseline", default="origin/main",
                    help="commit the closure is compared against")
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

    base = baseline_modules(args.baseline)
    if base is None:
        print("hs-deps: baseline %s unavailable, closure not compared"
              % args.baseline)
    else:
        missing = sorted(m for m in outside if m not in base)
        own = sorted(m for m in missing if m in dep)
        gone = sorted(m for m in missing if m not in dep)
        if gone:
            print("error: closure needs modules that are in neither %s nor this tree: %s"
                  % (args.baseline, ", ".join(gone)), file=sys.stderr)
            return 1
        if own:
            print("hs-deps: new in this branch, not yet in %s: %s"
                  % (args.baseline, ", ".join(own)))
        else:
            print("hs-deps: every module of the closure is in %s" % args.baseline)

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
