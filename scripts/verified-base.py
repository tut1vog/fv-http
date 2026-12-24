#!/usr/bin/env python3
"""The commit a run of checks.yml may build on: verified-base.py EVENT
(docs/ci.md §8).

Prints the newest commit of main, in the history of HEAD, that passed every
check, or nothing.  scripts/pr-check.py then leaves out the checks whose
inputs are the same there; with nothing printed it runs all of them.

A commit passed when it has the commit status CONTEXT = success.  land.yml
sets it on the commit it makes main; ci.yml on a commit of main that it
checked itself.

Prints nothing, with the reason on stderr, in a full run; when the last full
run of main, which reuses nothing and is started by hand, did not pass its
checks: something was left out wrongly; and when anything cannot be determined.
"""
import json, os, subprocess, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CONTEXT = "checks"
LOOK_BACK = 60                  # commits; a landing makes one per pull request and one for the documents
FULL_EVENTS = ("schedule", "workflow_dispatch", "release")


class Unknown(Exception):
    pass


def api(path):
    p = subprocess.run(["gh", "api", f"repos/{os.environ.get('GITHUB_REPOSITORY', '')}/{path}"], capture_output=True, text=True)
    if p.returncode:
        raise Unknown(f"{path}: {p.stderr.strip()}")
    return json.loads(p.stdout)


def history():
    def git(*a):
        p = subprocess.run(["git", "-C", REPO, *a], capture_output=True, text=True)
        if p.returncode:
            raise Unknown(f"git {' '.join(a)}: {p.stderr.strip()}")
        return p.stdout.split()
    return git("rev-list", "--first-parent", f"-{LOOK_BACK}", *git("merge-base", "origin/main", "HEAD"))


def full_run_failed(api):
    """Why the last full run of main gives no ground to leave anything out, or None.
    land.yml starts ci.yml by hand too, as github-actions[bot], without the checks."""
    runs = api("actions/workflows/ci.yml/runs?event=workflow_dispatch&branch=main&status=completed&per_page=100")["workflow_runs"]
    for r in runs:
        if r["actor"]["login"] == "github-actions[bot]" or r["conclusion"] == "cancelled":
            continue
        bad = [j["name"] for j in api(f"actions/runs/{r['id']}/jobs?per_page=100")["jobs"]
               if j["name"].startswith("checks / ") and j["conclusion"] not in ("success", "skipped")]
        return f"the last full run did not pass: {', '.join(bad)}" if bad else None
    return None


def verified(event, api=api, history=history):
    """(commit or '', reason)"""
    if event in FULL_EVENTS or not event:
        return "", "a full run"
    try:
        why = full_run_failed(api)
        if why:
            return "", why
        for sha in history():
            states = [s["state"] for s in api(f"commits/{sha}/status")["statuses"] if s["context"] == CONTEXT]
            if states == ["success"]:
                return sha, "passed every check"
        return "", f"none of the last {LOOK_BACK} commits of main is marked as checked"
    except (Unknown, ValueError, KeyError, TypeError) as e:
        return "", f"unknown: {e}"


if __name__ == "__main__":
    sha, why = verified(sys.argv[1] if len(sys.argv) > 1 else "")
    print(f"verified base: {sha or 'none, everything runs'} ({why})", file=sys.stderr)
    print(sha)
