#!/usr/bin/env python3
"""CI run records for the proof asset registry (AR-F01; docs/asset-registry.md §4).

A registry status may cite a GitHub Actions job.  A bare reference (URL and
commit) is CI_REFERENCED: it cannot be confirmed offline and never supports
a strong status alone.  A job recorded here is CI_VERIFIED: this script read
it from the GitHub API and stored what the API said (job id, job name,
workflow, commit, conclusion, completion time) together with the object the
job verified: repository paths and the sha256 of their content at the job's
commit.  scripts/ar-check.py then checks, offline, that

  - the cited job is recorded and the citation repeats its name, commit and
    conclusion;
  - the claimed status is the one the conclusion gives (success -> PASSED,
    failure -> FAILED; anything else supports neither);
  - the job's object covers the entry's source file;
  - the object's content now is the content the job checked (FRESH), or
    not (STALE: the result is history and supports no current status).

usage:
  ar-ci.py add JOB_ID --object PATH [--object PATH ...]   record a job
  ar-ci.py add JOB_ID --nginx-unit UNIT                   record an nginx-unit
                     job; its object is what the unit's build reads: the
                     files units.tsv lists for UNIT (roles model, shared,
                     unit, c, extract, meta) and the build tools (docs/ci.md)
  ar-ci.py check                                          query the API again
                                                          for every record
GitHub access: `gh api`, or GITHUB_TOKEN / GH_TOKEN with urllib.
"""
import argparse, datetime, hashlib, json, os, subprocess, sys, urllib.request

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
OUT = "registry/evidence/ci-runs.json"
REPO = "tut1vog/fv-http"


def api(path):
    tok = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
    if tok:
        req = urllib.request.Request("https://api.github.com/" + path,
                                     headers={"Authorization": "Bearer " + tok, "Accept": "application/vnd.github+json"})
        with urllib.request.urlopen(req, timeout=60) as r:
            return json.load(r)
    p = subprocess.run(["gh", "api", path], capture_output=True, text=True)
    if p.returncode != 0:
        sys.exit("error: GitHub API: " + p.stderr.strip())
    return json.loads(p.stdout)


def ensure_commit(commit):
    """Fetch commit from origin when the clone lacks it.  A job may run on a
    pull request's head, which a squash merge leaves unreachable from every
    branch; GitHub still serves it by sha (refs/pull/N/head keeps it)."""
    if subprocess.run(["git", "cat-file", "-e", commit + "^{commit}"], cwd=ROOT,
                      capture_output=True).returncode == 0:
        return
    subprocess.run(["git", "fetch", "-q", "--no-tags", "origin", commit], cwd=ROOT, check=True)


def tree_files(commit, paths):
    """(relpath, sha256) of every file under paths at commit (git)."""
    ensure_commit(commit)
    out = []
    for p in paths:
        ls = subprocess.run(["git", "ls-tree", "-r", "--name-only", commit, "--", p], cwd=ROOT,
                            capture_output=True, text=True, check=True).stdout.split()
        if not ls:
            sys.exit(f"error: {p} does not exist at {commit}")
        for f in ls:
            b = subprocess.run(["git", "show", f"{commit}:{f}"], cwd=ROOT, capture_output=True, check=True).stdout
            out.append((f, hashlib.sha256(b).hexdigest()))
    return sorted(set(out))


NGX = "implementations/nginx"
NGX_TOOLS = ["Makefile", "tools/build-unit.sh", "tools/audit.py", "tools/nginx-src.sh", "tools/nginx-src.sha256"]


def nginx_unit_object(unit):
    paths = []
    with open(os.path.join(ROOT, NGX, "units.tsv"), encoding="utf-8") as f:
        for line in f:
            c = line.rstrip("\n").split("\t")
            if line.startswith("#") or len(c) < 4 or c[0] != unit:
                continue
            if c[1] in ("model", "shared", "unit", "c", "extract", "meta"):
                paths.append(f"{NGX}/{c[3]}")
    if not paths:
        sys.exit(f"error: {unit} has no staged files in {NGX}/units.tsv")
    return sorted(set(paths + [f"{NGX}/{t}" for t in NGX_TOOLS]))


def content_sha(files):
    return hashlib.sha256("".join(f"{f}\t{h}\n" for f, h in files).encode()).hexdigest()


def job_record(job_id):
    j = api(f"repos/{REPO}/actions/jobs/{job_id}")
    return {"job_id": j["id"], "run_id": j["run_id"], "job": j["name"], "workflow": j.get("workflow_name"),
            "commit": j["head_sha"], "status": j["status"], "conclusion": j["conclusion"],
            "completed_at": j.get("completed_at"), "url": j["html_url"]}


def load():
    p = os.path.join(ROOT, OUT)
    if os.path.exists(p):
        with open(p, encoding="utf-8") as f:
            return json.load(f)
    return {"schema": "ar-ci-runs/1",
            "note": "由 scripts/ar-ci.py add 写入：GitHub API 对作业的回答，加上该作业验证的对象（路径与其在作业提交时的内容哈希）。不要手改；scripts/ar-ci.py check 重新查询并比较。",
            "runs": []}


def save(d):
    with open(os.path.join(ROOT, OUT), "w", encoding="utf-8") as f:
        json.dump(d, f, ensure_ascii=False, indent=1)
        f.write("\n")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    a1 = sub.add_parser("add")
    a1.add_argument("job_id", type=int)
    g = a1.add_mutually_exclusive_group(required=True)
    g.add_argument("--object", action="append")
    g.add_argument("--nginx-unit")
    sub.add_parser("check")
    a = ap.parse_args()
    d = load()
    if a.cmd == "add":
        rec = job_record(a.job_id)
        if rec["status"] != "completed":
            sys.exit(f"error: job {a.job_id} is {rec['status']}")
        obj = a.object or nginx_unit_object(a.nginx_unit)
        files = tree_files(rec["commit"], obj)
        rec["object"] = {"paths": sorted(obj), "content_sha256": content_sha(files),
                         "files": [[f, h] for f, h in files]}
        rec["retrieved"] = datetime.date.today().isoformat()
        d["runs"] = [r for r in d["runs"] if r["job_id"] != rec["job_id"]] + [rec]
        d["runs"].sort(key=lambda r: r["job_id"])
        save(d)
        print(f"recorded job {rec['job_id']} ({rec['job']}, {rec['conclusion']}, {rec['commit'][:7]}): "
              f"{len(files)} files")
        return 0
    bad = 0
    for r in d["runs"]:
        now = job_record(r["job_id"])
        for k in ("run_id", "job", "commit", "conclusion", "url"):
            if now[k] != r[k]:
                print(f"error: job {r['job_id']}: {k} is {now[k]!r} on GitHub, recorded {r[k]!r}")
                bad += 1
        files = tree_files(r["commit"], r["object"]["paths"])
        if content_sha(files) != r["object"]["content_sha256"] or [list(x) for x in files] != r["object"]["files"]:
            print(f"error: job {r['job_id']}: the object's content at {r['commit'][:7]} is not the recorded one")
            bad += 1
        head = tree_files("HEAD", r["object"]["paths"])
        if [x[0] for x in head] != [x[0] for x in files]:
            print(f"note: job {r['job_id']}: the object's file list changed since {r['commit'][:7]} (the record is STALE)")
    print(f"{len(d['runs'])} CI run records checked against the GitHub API, {bad} errors")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
