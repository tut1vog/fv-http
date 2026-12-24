#!/usr/bin/env python3
"""The commit a run of checks.yml may build on: verified-base.py EVENT
(docs/ci.md §8).

Prints the newest commit of main, in the history of HEAD, that passed every
check, or nothing.  scripts/pr-check.py then leaves out the checks whose
inputs are the same there; with nothing printed it runs all of them.

A commit passed when it has the commit status CONTEXT = success.  land.yml
sets it on the commit it makes main; ci.yml on a commit of main that it
checked itself.

Prints nothing, with the reason on stderr, in a full run; when the last daily
run, which reuses nothing, did not pass its checks or is older than
MAX_AGE_DAYS: what was left out since then rests on it; and when anything
cannot be determined.
"""
import datetime, json, os, subprocess, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CONTEXT = "checks"
MAX_AGE_DAYS = 3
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


def daily_passed(api, now):
    """Why the last finished daily run gives no ground to leave anything out, or None."""
    runs = api("actions/workflows/ci.yml/runs?event=schedule&branch=main&status=completed&per_page=1")["workflow_runs"]
    if not runs:
        return "no daily run"
    age = now - datetime.datetime.fromisoformat(runs[0]["created_at"].replace("Z", "+00:00"))
    if age > datetime.timedelta(days=MAX_AGE_DAYS):
        return f"the last daily run is {age.days} days old"
    jobs = [j for j in api(f"actions/runs/{runs[0]['id']}/jobs?per_page=100")["jobs"] if j["name"].startswith("checks / ")]
    bad = [j["name"] for j in jobs if j["conclusion"] != "success"]
    return None if jobs and not bad else f"the last daily run did not pass: {', '.join(bad) or 'no checks'}"


def verified(event, api=api, history=history, now=None):
    """(commit or '', reason)"""
    if event in FULL_EVENTS or not event:
        return "", "a full run"
    try:
        why = daily_passed(api, now or datetime.datetime.now(datetime.timezone.utc))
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
