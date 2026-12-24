#!/usr/bin/env python3
"""HS152: what the HS line's theorems depend on, and what they do not.

Reports the import closure of theories/HS*.v inside the FvHttp project and
how it differs from a baseline commit.  This is a *report*, not a
guarantee that every dependency has landed (HS-F72-R1): a module that the
working tree has and the baseline does not is listed as new in this
branch, because that is what a branch under review looks like, and nothing
here can tell such a module from one another line is still carrying.  What
it does rule out is a name the project has nowhere.

Decisions are made by looking at the baseline commit, never at a module's
name (HS-F72): HS may consume another line's definitions as soon as they
land, and a name says nothing about whether they have.

  * --baseline REV (default origin/main): each module of the closure is
    checked against REV's theories/.  When REV is unavailable the
    comparison is reported as NOT CHECKED and nothing is refused.
  * --changed A,B,...: report which of these modules the closure hits, so
    a report can name the ones another line has touched under HS.

Usage:
    python3 scripts/hs-deps.py [--baseline origin/main] [--changed Client,...] [--list]

Exit status 1 when a module in the closure is in neither the baseline nor
the working tree.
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
                    help="commit the closure is reported against")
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
        print("hs-deps: baseline %s unavailable: closure NOT CHECKED against it"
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
            print("hs-deps: in this working tree but not in %s, so under review here or still with another line: %s"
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
