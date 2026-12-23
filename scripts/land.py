#!/usr/bin/env python3
"""The commit that .github/workflows/land.yml checks and then makes main
(docs/ci.md §11).

  land.py candidate --prs "553 554" [--branch B]

Run on a clean checkout of the current main.  Merges the head of each pull
request in turn (merge commits, so that the branches can go on and be landed
again), makes the generated text of the documents, commits it, and pushes the
result to the branch B.  Writes to $GITHUB_OUTPUT:

  sha   the candidate
  base  the main it was made from
  runs  the newest ci.yml run of each head, whose dune cache checks.yml adds

Nothing is pushed when a pull request cannot be landed: it is closed, a
draft, from another repository or not into main; it conflicts; it changes a
generated region (scripts/entry-docs.py check-pr); or it changes a workflow,
which GITHUB_TOKEN may not push: that one is merged by hand, and ci.yml checks
main again after it.
"""
import argparse, json, os, re, subprocess, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class Refused(Exception):
    pass


def git(root, *args, check=True):
    p = subprocess.run(["git", "-C", root, *args], capture_output=True, text=True)
    if check and p.returncode:
        raise Refused(f"git {' '.join(args)}: {p.stderr.strip() or p.stdout.strip()}")
    return p.stdout.strip() if check else p


def api(path):
    p = subprocess.run(["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/{path}"], capture_output=True, text=True)
    if p.returncode:
        raise Refused(f"{path}: {p.stderr.strip()}")
    return json.loads(p.stdout)


def numbers(text):
    """'553, #554' -> [553, 554], in the order given."""
    words = [w.lstrip("#") for w in re.split(r"[\s,]+", text.strip()) if w]
    if not words or not all(re.fullmatch(r"[0-9]+", w) for w in words):
        raise Refused(f"not a list of pull request numbers: {text!r}")
    return list(dict.fromkeys(map(int, words)))


def why_not(pr):
    """Why this pull request cannot be landed as it is, or None."""
    if pr["state"] != "open":
        return "it is not open"
    if pr["draft"]:
        return "it is a draft: mark it ready for review first"
    if pr["base"]["ref"] != "main":
        return f"its base is {pr['base']['ref']}, not main"
    if not pr["head"]["repo"] or pr["head"]["repo"]["full_name"] != pr["base"]["repo"]["full_name"]:
        return "its branch is in another repository"
    return None


def candidate(root, prs, documents):
    """Merge the pull requests onto HEAD; the resulting commit.  documents(base)
    checks and then makes the generated text."""
    base = git(root, "rev-parse", "HEAD")
    for pr in prs:
        n, head = pr["number"], pr["head"]["sha"]
        why = why_not(pr)
        if why:
            raise Refused(f"#{n}: {why}")
        if git(root, "merge-base", "--is-ancestor", head, "HEAD", check=False).returncode == 0:
            print(f"#{n}: already contained")
            continue
        p = git(root, "merge", "--no-ff", "-q", "-m", f"{pr['title']} (#{n})", head, check=False)
        if p.returncode:
            files = git(root, "diff", "--name-only", "--diff-filter=U")
            git(root, "merge", "--abort", check=False)
            raise Refused(f"#{n}: conflicts with main" + (" or the pull requests before it" if pr is not prs[0] else "")
                          + ": merge main into the branch and resolve\n" + (files or p.stderr.strip()))
        print(f"#{n}: merged {head[:12]}")
    if git(root, "rev-parse", "HEAD") == base:
        raise Refused("nothing to land: main contains these pull requests")
    changed = git(root, "diff", "--name-only", base, "HEAD", "--", ".github/workflows")
    if changed:
        raise Refused("GITHUB_TOKEN may not push a change of a workflow: when the pull request's own run has passed, "
                      f"merge it by hand while no landing is running\n{changed}")
    documents(base)
    if git(root, "status", "--porcelain"):
        git(root, "commit", "-qam", "entry docs: regenerate from docs/entry/")
    return base, git(root, "rev-parse", "HEAD")


def documents(base):
    for args in (["check-pr", "--base", base], ["generate"]):
        if subprocess.run([sys.executable, "scripts/entry-docs.py", *args], cwd=REPO).returncode:
            raise Refused(f"scripts/entry-docs.py {args[0]} failed (docs/entry/README.md)")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["candidate"])
    ap.add_argument("--prs", required=True)
    ap.add_argument("--branch", default="landing/candidate")
    a = ap.parse_args()
    try:
        prs = [api(f"pulls/{n}") for n in numbers(a.prs)]
        git(REPO, "fetch", "-q", "origin", *(pr["head"]["sha"] for pr in prs))
        base, sha = candidate(REPO, prs, documents)
        runs = []
        for pr in prs:
            found = api(f"actions/workflows/ci.yml/runs?head_sha={pr['head']['sha']}&event=pull_request&per_page=1")["workflow_runs"]
            runs += [str(r["id"]) for r in found]
        git(REPO, "push", "-q", "--force", "origin", f"{sha}:refs/heads/{a.branch}")
    except Refused as e:
        print(f"::error::{str(e).splitlines()[0]}\n{e}")
        return 1
    out = f"sha={sha}\nbase={base}\nruns={' '.join(runs)}\n"
    print(out, end="")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
