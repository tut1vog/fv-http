#!/usr/bin/env python3
"""Which checks a change can affect, among those that need not run every time
(docs/ci.md section 10).

  ar_tests    regression tests of the registry checkers (scripts/ar-*.py),
              of scripts/check-eval.py and of scripts/entry-docs.py
  vst_tests   regression tests of the VST planner and of the audit ledger
  *_tests     regression tests of the checkers of a research line: ev_tests,
              td_tests, tds_tests (TD-Sigma), lr_tests, jd_tests (JD and EB)
  validation  the executables against independent sources and nginx: run
              when validation/, extraction/ or a theory in the Require
              closure of what they extract changed

scripts/pr-check.py uses the tests' scopes, on the author's machine and on
GitHub; ci.yml uses `validation`.  A test's scope is its scripts and the
registries and reports its cases are made from.  Theories are left out: the
checker itself always runs on them, so a renamed theorem fails there.  pull_request: by the files changed since --base.  push (main):
`validation` by the files changed since --base, the tests of the checkers
never: the author ran them.  schedule, manual, release: all.  If the
changed files cannot be determined, all.  `name=true|false` lines go to
$GITHUB_OUTPUT when it is set, and to stdout.

usage: ci-scope.py --event EVENT [--base REV] [--root DIR]
"""
import argparse, fnmatch, glob, os, re, subprocess, sys

REPO = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
CI = [".github/workflows/*", "scripts/ci-scope.py"]
TESTS = CI + ["scripts/pr-check.py", "scripts/verified-base.py"]
PATHS = {                       # fnmatch: * also crosses directories
    "ar_tests": TESTS + ["registry/*", "scripts/ar-*", "scripts/ar_*", "scripts/test_ar_*", "docs/ar-*", "docs/asset-registry.md",
                      "scripts/entry-docs.py", "scripts/test_entry_docs.py",
                      "evidence/eval/*", "docs/eval-*", "scripts/check-eval.py", "scripts/test_check_eval.py"],
    "vst_tests": TESTS + [".github/actions/*", "scripts/vst/*", "scripts/audit-cache.py", "scripts/test_audit_cache.py", "scripts/test_pr_check.py", "flake.*",
                       "implementations/nginx/units.tsv", "implementations/nginx/tools/*", "implementations/nginx/e2e/*.txt"],
    "ev_tests": TESTS + ["evidence/ev/*", "docs/ev-*", "scripts/check-ev.py", "scripts/test_check_ev.py"],
    "td_tests": TESTS + ["evidence/td/*", "docs/td-*", "scripts/check-td.py", "scripts/test_check_td.py"],
    "tds_tests": TESTS + ["evidence/td-sigma/*", "docs/td-sigma-*", "docs/eval-final.md", "evidence/eval/benchmark.json",
                          "scripts/check-td-sigma.py", "scripts/test_check_td_sigma.py"],
    "lr_tests": TESTS + ["evidence/lr/*", "docs/lr-*", "scripts/check_lr.py", "scripts/test_check_lr.py"],
    "jd_tests": TESTS + ["evidence/jd/*", "evidence/eb/*", "evidence/lr/*", "evidence/eval/*", "evidence/td-sigma/c1/*",
                         "docs/jd*", "docs/eb-*", "docs/eval-protocol-*", "docs/phase-2.md",
                         "scripts/check-jd.py", "scripts/check-jdc.py", "scripts/jd_*.py", "scripts/check-eb.py", "scripts/eb_*.py",
                         "scripts/test_check_jd.py", "scripts/test_check_jdc.py", "scripts/test_jd_*.py",
                         "scripts/test_check_eb.py", "scripts/test_eb_*.py"],
    "validation": CI + ["validation/*", "extraction/*", "scripts/check-xcheck.sh", "flake.*", "dune-project", "theories/dune"],
}
NAMES = list(PATHS)


def required(path):
    with open(path, encoding="utf-8") as f:
        s = re.sub(r"\(\*.*?\*\)", "", f.read(), flags=re.S)
    return {w for line in re.findall(r"\bRequire\b[^.]*(?:\.[A-Za-z][A-Za-z0-9_]*)*[^.]*\.", s)
            for w in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", line)}


def extracted_theories(root):
    """theories/*.v that the extracted programs are made from."""
    todo = [f for d in ("validation", "extraction") for f in glob.glob(os.path.join(root, d, "**", "*.v"), recursive=True)]
    if not todo:
        raise OSError("no extraction file found")
    out = set()
    while todo:
        for m in required(todo.pop()):
            rel = f"theories/{m}.v"
            if rel not in out and os.path.isfile(os.path.join(root, rel)):
                out.add(rel); todo.append(os.path.join(root, rel))
    return out


def scope(event, changed, root=REPO):
    if event not in ("pull_request", "push") or changed is None:
        out = dict.fromkeys(NAMES, True)
        return {n: v and n == "validation" for n, v in out.items()} if event == "push" else out
    out = {n: any(fnmatch.fnmatchcase(f, p) for f in changed for p in ps) for n, ps in PATHS.items()}
    if not out["validation"]:
        try:
            out["validation"] = bool(extracted_theories(root) & set(changed))
        except (OSError, UnicodeError):
            out["validation"] = True
    return {n: v and n == "validation" for n, v in out.items()} if event == "push" else out


def changed_files(root, base):
    p = subprocess.run(["git", "-C", root, "diff", "--name-only", "--no-renames", "-z", base, "HEAD"], capture_output=True, text=True)
    return [f for f in p.stdout.split("\0") if f] if base and p.returncode == 0 else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--event", required=True); ap.add_argument("--base", default=""); ap.add_argument("--root", default=REPO)
    a = ap.parse_args()
    ch = changed_files(a.root, a.base) if a.event in ("pull_request", "push") else None
    text = "".join(f"{n}={str(v).lower()}\n" for n, v in scope(a.event, ch, a.root).items())
    print(text, end="")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
