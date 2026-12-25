#!/usr/bin/env python3
"""Incremental VST builds: which proof targets a CI run must build, and why a
target it does not build is still verified (docs/ci.md).

A target is one independently built piece of an implementation's code-level
proofs: each nginx unit of implementations/nginx/units.tsv, haproxy/main and
haproxy/h1, curl/main, and e2e/nginx (the seven nginx units of e2e/units.txt,
the fv-http files of e2e/closure.txt and the composed theorem in one Rocq
kernel, docs/vst-link.md).  Its fingerprint is a sha256 over the content of every
file its build reads: the toolchain (flake.nix, flake.lock and the local files
flake.nix names), the build scripts, and the target's sources (for an nginx
unit, every file units.tsv stages for it, hashed as it is on disk, not as
units.tsv records it).

The ledger is a directory of verified results, one per (target, fingerprint):
LEDGER/<impl>/<slug>/<fingerprint>/{status,meta.json,audit.out,timing.tsv}.  Only a
run on main whose build and audits all passed adds to the trusted ledger, so
an entry says: a trusted run built exactly these inputs and they passed.  A
run that was cancelled or failed adds nothing, so its targets are built again
by the next run.  Pull requests keep a ledger of their own, which main never
reads (GitHub's cache scoping, and a different cache key).

usage:
  vstplan.py list
  vstplan.py inputs TARGET [--root R]       the files and hashes behind a fingerprint
  vstplan.py fp TARGET [--root R]
  vstplan.py plan --mode full|main|pr --ledger L [--pr-ledger L2] [--base-root B] --out DIR
  vstplan.py record-one TARGET --fp FP --results R --ledger L --commit C --run N --event E
  vstplan.py reuse TARGET --ledger L [--ledger L2] --out DIR   (in a build job, before building)
  vstplan.py verdict --impl I --plan DIR --results R --ledger L [--pr-ledger L2] --out DIR
  vstplan.py record --impl I --plan DIR --results R --ledger L --commit SHA --run RUN --event E
"""
import argparse, datetime, hashlib, json, os, re, shutil, subprocess, sys, tempfile

FP_VERSION = "vst-fp-1"
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
IMPLS = ("nginx", "haproxy", "curl", "e2e")
NGX = "implementations/nginx"
NGX_STAGED = {"model", "shared", "unit", "c", "extract", "meta"}
NGX_TOOLS = [f"{NGX}/Makefile", f"{NGX}/tools/build-unit.sh", f"{NGX}/tools/audit.py",
             f"{NGX}/tools/nginx-src.sh", f"{NGX}/tools/nginx-src.sha256"]
E2E_TOOLS = [f"{NGX}/tools/build-e2e.sh", f"{NGX}/tools/check-e2e.py",
             f"{NGX}/tools/build-semantics.sh", f"{NGX}/layers.tsv", "scripts/check-iv-layers.py",
             f"{NGX}/tools/nginx-src.sh", f"{NGX}/tools/nginx-src.sha256"]
DRIVER = ["scripts/vst/build-target.sh", "scripts/vst/time.sh"]
# targets whose ledger entry must carry the audit output
AUDITED = ("nginx", "e2e")
LEDGER_KEEP_DAYS = 60
LEDGER_FORMAT = 1
DECISIONS = {"build", "reuse", "skip", "defer"}
# how far back a push to main looks for the commit that introduced its inputs
DEFER_MAX_BACK = 30


class Uncertain(Exception):
    """The inputs of a target cannot be determined: build it."""


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def _read(path):
    with open(path) as f:
        return f.read()


def _write(path, text):
    with open(path, "w") as f:
        f.write(text)


def slug(target):
    return target.replace("/", "--")


def impl_of(target):
    return target.split("/", 1)[0]


def ngx_rows(root):
    rows = []
    with open(os.path.join(root, NGX, "units.tsv")) as f:
        for line in f:
            line = line.rstrip("\n")
            if not line or line.startswith("#") or line.startswith("unit\t"):
                continue
            rows.append(line)
    return rows


def targets(root=REPO):
    units = sorted({r.split("\t", 1)[0] for r in ngx_rows(root)})
    return [f"nginx/{u}" for u in units] + ["haproxy/main", "haproxy/h1", "curl/main", "e2e/nginx"]


def tracked(root, *dirs):
    try:
        out = subprocess.run(["git", "-C", root, "ls-files", "-z", "--", *dirs],
                             capture_output=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError) as e:
        raise Uncertain(f"git ls-files failed in {root}: {e}")
    files = [p for p in out.decode().split("\0") if p]
    if not files:
        raise Uncertain(f"no tracked files under {' '.join(dirs)}")
    return files


def toolchain(root):
    fl = ["flake.nix", "flake.lock"]
    txt = _read(os.path.join(root, "flake.nix"))
    for m in re.findall(r"(?<![\w./-])\./([\w./-]+)", txt):
        if os.path.isfile(os.path.join(root, m)):
            fl.append(os.path.normpath(m))
    return fl


def fvhttp_models(root, listing, pattern, src="theories"):
    """<src>/X.v for every fv-http model file an implementation copies."""
    txt = _read(os.path.join(root, listing))
    return [f"{src}/{m}.v" for m in re.findall(pattern, txt)]


def _lines(root, path):
    try:
        txt = _read(os.path.join(root, path))
    except OSError as e:
        raise Uncertain(f"cannot read {path}: {e}")
    return [l for l in txt.splitlines() if l.strip() and not l.startswith("#")]


def ngx_unit_inputs(root, name, roles):
    """(files, notes) of one nginx unit: its units.tsv rows, and the staged
    files of the given roles as they are on disk (a mismatch with the sha256
    units.tsv records enters the notes: the build refuses it)."""
    rows = [r for r in ngx_rows(root) if r.split("\t", 1)[0] == name]
    if not rows:
        raise Uncertain(f"{name}: no rows in units.tsv")
    files, notes = [], []
    for r in rows:
        notes.append("row\t" + r)
        c = r.split("\t")
        if len(c) < 5:
            raise Uncertain(f"{name}: malformed units.tsv row {r!r}")
        if c[1] in roles:
            p = os.path.normpath(f"{NGX}/{c[3]}")
            files.append(p)
            fp = os.path.join(root, p)
            if not os.path.isfile(fp) or sha(fp) != c[4]:
                # The build will refuse it; the fingerprint must not match
                # any earlier one.
                notes.append(f"mismatch\t{p}")
    return files, notes


def e2e_inputs(root):
    """e2e/nginx reads: e2e/ itself, every fv-http file e2e/closure.txt lists,
    every model/*.v, and each unit of e2e/units.txt (all its roles: the build
    stages shared, unit, c and extract, and checks model against units.tsv;
    build-e2e.sh reads only these units' rows of units.tsv, which enter the
    notes, so a row of another unit does not change e2e/nginx)."""
    files = E2E_TOOLS + tracked(root, f"{NGX}/e2e", f"{NGX}/model")
    notes = []
    for f in _lines(root, f"{NGX}/e2e/closure.txt"):
        if not (f.startswith("theories/") or f.startswith(f"{NGX}/bridge/")):
            raise Uncertain(f"closure.txt: unexpected {f}")
        files.append(os.path.normpath(f))
    for l in _lines(root, f"{NGX}/e2e/units.txt"):
        c = l.split("\t")
        if len(c) != 2:
            raise Uncertain(f"units.txt: malformed line {l!r}")
        notes.append("e2e-unit\t" + l)
        uf, un = ngx_unit_inputs(root, c[1], NGX_STAGED)
        files += uf; notes += un
    return files, notes


def inputs(target, root=REPO):
    """(files, notes): the repository files a target's build reads; notes are
    extra lines that enter the fingerprint (units.tsv rows, mismatches)."""
    impl, name = target.split("/", 1)
    files, notes = toolchain(root) + DRIVER, []
    if impl == "nginx":
        files += NGX_TOOLS
        uf, notes = ngx_unit_inputs(root, name, NGX_STAGED)
        files += uf
    elif target == "e2e/nginx":
        uf, notes = e2e_inputs(root)
        files += uf
    elif target == "haproxy/main":
        files += [p for p in tracked(root, "implementations/haproxy")
                  if not p.startswith("implementations/haproxy/h1/")]
        files += fvhttp_models(root, "implementations/haproxy/_CoqProject", r"(?m)^_fvhttp/(\w+)\.v")
    elif target == "haproxy/h1":
        files += tracked(root, "implementations/haproxy/h1", "implementations/haproxy/c",
                         "implementations/haproxy/model", "implementations/haproxy/scripts")
        files += fvhttp_models(root, "implementations/haproxy/h1/_CoqProject", r"(?m)^_bridge/(\w+)\.v",
                               "implementations/haproxy/bridge")
        files += fvhttp_models(root, "implementations/haproxy/h1/_CoqProject", r"(?m)^_fvhttp/(\w+)\.v")
    elif target == "curl/main":
        files += tracked(root, "implementations/curl")
        files += fvhttp_models(root, "implementations/curl/Makefile", r"_build/fvhttp/(\w+)\.v")
    else:
        raise Uncertain(f"unknown target {target}")
    return sorted(set(files)), notes


def manifest(target, root=REPO):
    files, notes = inputs(target, root)
    lines = [FP_VERSION, "target\t" + target]
    for p in files:
        full = os.path.join(root, p)
        lines.append(f"file\t{p}\t{sha(full) if os.path.isfile(full) else 'MISSING'}")
    return lines + notes


def fingerprint(target, root=REPO):
    return hashlib.sha256(("\n".join(manifest(target, root)) + "\n").encode()).hexdigest()


def status_ok(target, st):
    """A status line of a passing build of target (build-target.sh): the right
    target, pass, and for an nginx unit its own complete audit line."""
    c = st.rstrip("\n").split("\t")
    if len(c) < 4 or c[1] != "pass":
        return False
    if impl_of(target) == "nginx":
        unit = target.split("/", 1)[1]
        # unit, pass, seconds, nginx/<id>, verdict, statements, closed, extra axioms
        return c[0] == unit and len(c) >= 7 and c[3] == f"nginx/{unit}" and c[4] != ""
    return c[0] == target


def ledger_entry(ledger, target, fp, today=None):
    """The verified entry for (target, fp), or None.  Anything unexpected
    (format, identity, audit, provenance, age) makes it None: build instead."""
    if not ledger or not re.fullmatch(r"[0-9a-f]{64}", fp or ""):
        return None
    d = os.path.join(ledger, impl_of(target), slug(target), fp)
    try:
        st = _read(os.path.join(d, "status"))
        meta = json.loads(_read(os.path.join(d, "meta.json")))
        date = datetime.date.fromisoformat(meta.get("date", ""))
    except (OSError, ValueError, AttributeError, TypeError):
        return None
    today = today or datetime.datetime.now(datetime.timezone.utc).date()
    if not (meta.get("format") == LEDGER_FORMAT and meta.get("fp") == fp and meta.get("target") == target
            and re.fullmatch(r"[0-9a-f]{40}", str(meta.get("commit", "")))
            and str(meta.get("run", "")).strip()):
        return None
    if not status_ok(target, st) or (today - date).days > LEDGER_KEEP_DAYS or date > today:
        return None
    if impl_of(target) in AUDITED and not os.path.isfile(os.path.join(d, "audit.out")):
        return None
    return d


def estimates():
    est = {}
    p = os.path.join(HERE, "durations.tsv")
    if os.path.exists(p):
        for line in _read(p).splitlines(True):
            c = line.rstrip("\n").split("\t")
            if len(c) >= 2 and not line.startswith("#"):
                est[c[0]] = int(c[1])
    return est


def same_inputs_origin(root, fps, max_back=DEFER_MAX_BACK):
    """For a push to main: {target: commit} for each target whose fingerprint
    at the first parent of HEAD equals fps[target]; the commit is the oldest
    first-parent ancestor of a run of consecutive ancestors with these same
    inputs, that is, the commit that introduced them.  A target whose run of
    equal ancestors is not closed within max_back commits (the commit before
    it unknown or equal) is left out: build it."""
    try:
        head = subprocess.run(["git", "-C", root, "rev-parse", "HEAD"], capture_output=True,
                              text=True, check=True).stdout.strip()
        chain = subprocess.run(["git", "-C", root, "rev-list", "--first-parent", f"--max-count={max_back + 2}",
                                head], capture_output=True, text=True, check=True).stdout.split()[1:]
    except (OSError, subprocess.CalledProcessError):
        return {}
    if not chain:
        return {}
    todo = {t: fp for t, fp in fps.items() if fp and fp != "-"}
    oldest, origin = {}, {}
    wt = tempfile.mkdtemp(prefix="vst-chain-")
    try:
        subprocess.run(["git", "-C", root, "worktree", "add", "-q", "--detach", wt, chain[0]],
                       capture_output=True, check=True)
        for i, c in enumerate(chain):
            if not todo:
                break
            if i:
                subprocess.run(["git", "-C", wt, "checkout", "-q", "--detach", c], capture_output=True, check=True)
            for t in list(todo):
                try:
                    same = fingerprint(t, wt) == todo[t]
                except (Uncertain, OSError):
                    same = None             # unknown: cannot tell where these inputs began
                if same:
                    oldest[t] = c
                    continue
                if same is False and t in oldest:
                    origin[t] = oldest[t]
                del todo[t]
    except (OSError, subprocess.CalledProcessError):
        return {}
    finally:
        subprocess.run(["git", "-C", root, "worktree", "remove", "--force", wt], capture_output=True)
        shutil.rmtree(wt, ignore_errors=True)
    return origin


def github_run_in_flight(commit):
    """The id of a ci.yml run on main for commit that has not completed
    (other than this run), or None, also when GitHub cannot be asked."""
    import urllib.request
    repo, token = os.environ.get("GITHUB_REPOSITORY"), os.environ.get("GITHUB_TOKEN")
    api = os.environ.get("GITHUB_API_URL", "https://api.github.com")
    me = os.environ.get("GITHUB_RUN_ID", "")
    if not (repo and token and re.fullmatch(r"[0-9a-f]{40}", commit or "")):
        return None
    req = urllib.request.Request(f"{api}/repos/{repo}/actions/runs?head_sha={commit}&branch=main&per_page=50",
                                 headers={"Authorization": f"Bearer {token}",
                                          "Accept": "application/vnd.github+json"})
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            runs = json.load(r).get("workflow_runs", [])
    except (OSError, ValueError):
        return None
    for run in runs:
        if (run.get("path") == ".github/workflows/ci.yml" and run.get("head_sha") == commit
                and run.get("status") != "completed" and str(run.get("id")) != me):
            return str(run["id"])
    return None


def plan(mode, ledger, pr_ledger=None, base_root=None, root=REPO, in_flight=None):
    """[(target, fp, decision, reason)]; decision is build, reuse, skip (pull
    request: main verifies it) or defer (push to main: a run on main still in
    progress is verifying the same inputs).  in_flight(commit) -> run id or
    None: given, a push to main whose target has the same inputs as the
    commit that introduced them, and whose run there has not finished,
    defers to that run instead of queueing behind it."""
    out = []
    for t in targets(root):
        try:
            fp = fingerprint(t, root)
        except Uncertain as e:
            out.append((t, "-", "build", f"inputs uncertain ({e}): build"))
            continue
        if mode == "full":
            out.append((t, fp, "build", "full build: nothing reused"))
            continue
        if ledger_entry(ledger, t, fp):
            out.append((t, fp, "reuse", "same inputs verified by a trusted run on main"))
            continue
        if mode == "pr":
            if ledger_entry(pr_ledger, t, fp):
                out.append((t, fp, "reuse", "same inputs verified by an earlier run of this pull request"))
                continue
            base = None
            if base_root:
                try:
                    base = fingerprint(t, base_root)
                except (Uncertain, OSError):
                    base = None
            if base == fp:
                out.append((t, fp, "skip", "inputs identical to the pull request's base: main's own run verifies them"))
                continue
            out.append((t, fp, "build", "inputs differ from the base and from every verified result"))
            continue
        out.append((t, fp, "build", "no trusted result for these inputs"))
    if mode == "main" and in_flight is not None:
        want = {t: fp for t, fp, dec, _ in out if dec == "build" and fp != "-"}
        origins = same_inputs_origin(root, want) if want else {}
        runs = {}
        for i, (t, fp, dec, _) in enumerate(out):
            o = origins.get(t) if t in want else None
            if not o:
                continue
            if o not in runs:
                runs[o] = in_flight(o)
            if runs[o]:
                out[i] = (t, fp, "defer", f"inputs identical to {o[:12]}, whose run {runs[o]} on main is still"
                                          " verifying them: not built twice")
    return out


def write_plan(rows, outdir, mode):
    os.makedirs(outdir, exist_ok=True)
    est = estimates()
    with open(os.path.join(outdir, "plan.tsv"), "w") as f:
        f.write(f"# mode {mode}\ntarget\tfingerprint\tdecision\treason\n")
        for r in rows:
            f.write("\t".join(r) + "\n")
    mats = {}
    for impl in IMPLS:
        b = [r[0] for r in rows if impl_of(r[0]) == impl and r[2] == "build"]
        # longest first: GitHub starts matrix jobs in order
        b.sort(key=lambda t: (-est.get(t, 3600), t))
        mats[impl] = [{"target": t, "slug": slug(t), "name": t.split("/", 1)[1]} for t in b]
    _write(os.path.join(outdir, "plan.json"), json.dumps(mats, indent=1))
    return mats


def plan_mode(d):
    first = _read(os.path.join(d, "plan.tsv")).split("\n", 1)[0]
    return first[len("# mode "):] if first.startswith("# mode ") else None


def read_plan(d):
    rows = []
    for line in _read(os.path.join(d, "plan.tsv")).splitlines(True):
        if line.startswith("#") or line.startswith("target\t"):
            continue
        rows.append(tuple(line.rstrip("\n").split("\t", 3)))
    return rows


def result_status(results, target):
    try:
        st = _read(os.path.join(results, slug(target), "status")).strip("\n")
    except OSError:
        return None
    return st


def plan_errors(impl, plandir, root=REPO):
    """Why the plan of impl cannot back a verdict: each target of the checkout
    exactly once, with the fingerprint of the checkout, and only the decisions
    the mode allows (main: no skip; full: build only; defer on main only)."""
    errs = []
    mode = plan_mode(plandir)
    if mode not in ("main", "pr", "full"):
        return [f"plan has no valid mode ({mode!r})"]
    rows = [r for r in read_plan(plandir) if impl_of(r[0]) == impl]
    want = [t for t in targets(root) if impl_of(t) == impl]
    got = [r[0] for r in rows]
    for t in sorted(set(got)):
        if got.count(t) > 1:
            errs.append(f"{t}: planned {got.count(t)} times")
    for t in sorted(set(want) - set(got)):
        errs.append(f"{t}: missing from the plan")
    for t in sorted(set(got) - set(want)):
        errs.append(f"{t}: planned but not a target of this commit")
    allowed = {"full": {"build"}, "main": {"build", "reuse", "defer"}, "pr": {"build", "reuse", "skip"}}[mode]
    for r in rows:
        if len(r) != 4:
            errs.append(f"malformed plan row {r!r}"); continue
        t, fp, dec, _ = r
        if dec not in allowed:
            errs.append(f"{t}: decision {dec!r} not allowed in mode {mode}")
        if dec != "build" or fp != "-":
            try:
                cur = fingerprint(t, root)
            except (Uncertain, OSError) as e:
                errs.append(f"{t}: fingerprint of the checkout unknown ({e})"); continue
            if fp != cur:
                errs.append(f"{t}: planned fingerprint {fp[:12]} is not the checkout's {cur[:12]}")
    return errs


def late_reuse(target, ledger, outdir, root=REPO):
    """ledger: one directory or a list of them (the trusted ledger, and the
    per-target entries trusted runs on main save as soon as a target passes)."""
    for led in ([ledger] if isinstance(ledger, str) or ledger is None else ledger):
        if _late_reuse(target, led, outdir, root):
            return True
    return False


def _late_reuse(target, ledger, outdir, root=REPO):
    """Just before a planned build: if a trusted run verified the same inputs
    since the plan was made (a merge planned while the previous run on main
    was still building), put that result in OUTDIR/<slug>/ instead of
    building, with reused.json naming where it came from.  True if reused."""
    try:
        fp = fingerprint(target, root)
    except (Uncertain, OSError):
        return False
    d = ledger_entry(ledger, target, fp)
    if not d:
        return False
    o = os.path.join(outdir, slug(target))
    if os.path.isdir(o):
        shutil.rmtree(o)
    os.makedirs(o)
    for f in ("status", "audit.out"):
        if os.path.exists(os.path.join(d, f)):
            shutil.copy(os.path.join(d, f), os.path.join(o, f))
    _write(os.path.join(o, "reused.json"), _read(os.path.join(d, "meta.json")))
    m = json.loads(_read(os.path.join(d, "meta.json")))
    print(f"{target}: inputs {fp[:12]} verified by run {m['run']} at {m['commit'][:12]} since this run was planned: not built")
    return True


def record_one(target, fp, results, ledger, commit, run, event, now=None, root=REPO):
    """A trusted run on main whose build of target just passed: write its
    entry at once (LEDGER/<impl>/<slug>/<fp>/, the ledger layout), so a run
    waiting to build the same inputs reuses it without waiting for this
    run's verdict job.  The inputs must not have moved during the build, the
    status line must be this target's and pass, an audited target needs its
    audit.out, and an nginx unit's audit line must agree with fv-nginx's
    (tools/check-audit.py), as the verdict job checks.  Returns the entry
    directory, or None."""
    now = now or datetime.datetime.now(datetime.timezone.utc)
    try:
        if fingerprint(target, root) != fp:
            print(f"{target}: inputs changed during the build: not recorded"); return None
    except (Uncertain, OSError) as e:
        print(f"{target}: inputs uncertain ({e}): not recorded"); return None
    o = os.path.join(results, slug(target))
    st = result_status(results, target)
    if not st or not status_ok(target, st) or os.path.exists(os.path.join(o, "reused.json")):
        print(f"{target}: no passing build of its own: not recorded"); return None
    if impl_of(target) in AUDITED and not os.path.isfile(os.path.join(o, "audit.out")):
        print(f"{target}: no audit.out: not recorded"); return None
    if impl_of(target) == "nginx":
        tmp = os.path.join(o, "SUMMARY.one.tsv")
        _write(tmp, st + "\n")
        p = subprocess.run([sys.executable, os.path.join(root, NGX, "tools/check-audit.py"), tmp],
                           capture_output=True, text=True)
        os.remove(tmp)
        print(p.stdout, end="")
        if p.returncode != 0:
            print(f"{target}: audit differs from fv-nginx's: not recorded"); return None
    d = os.path.join(ledger, impl_of(target), slug(target), fp)
    if os.path.isdir(d):
        shutil.rmtree(d)
    os.makedirs(d)
    for f in ("status", "audit.out", "timing.tsv"):
        if os.path.exists(os.path.join(o, f)):
            shutil.copy(os.path.join(o, f), os.path.join(d, f))
    _write(os.path.join(d, "meta.json"), json.dumps({"format": LEDGER_FORMAT, "target": target, "fp": fp,
           "commit": commit, "run": run, "event": event, "date": now.strftime("%Y-%m-%d")}))
    print(f"{target}: recorded {fp[:12]} for runs waiting on the same inputs")
    return d


def reused_meta(results, target, fp):
    """The provenance of a late reuse in results, if it is one and well formed."""
    o = os.path.join(results, slug(target))
    p = os.path.join(o, "reused.json")
    if not os.path.exists(p):
        return None
    try:
        m = json.loads(_read(p))
    except (OSError, ValueError):
        return {}
    ok = (m.get("format") == LEDGER_FORMAT and m.get("target") == target and m.get("fp") == fp
          and re.fullmatch(r"[0-9a-f]{40}", str(m.get("commit", ""))) and str(m.get("run", "")).strip()
          and (impl_of(target) not in AUDITED or os.path.isfile(os.path.join(o, "audit.out"))))
    return m if ok else {}


def verdict(impl, plandir, results, ledger, pr_ledger, outdir, root=REPO):
    os.makedirs(outdir, exist_ok=True)
    rows = [r for r in read_plan(plandir) if impl_of(r[0]) == impl]
    summary, report, bad = [], [], 0
    timing = []
    errs = plan_errors(impl, plandir, root)
    for e in errs:
        bad += 1; report.append(("(plan)", "-", "-", "FAIL: " + e))
    for r in rows:
        if len(r) != 4:
            continue
        t, fp, dec, reason = r
        if dec == "build":
            st = result_status(results, t)
            if st is None:
                bad += 1; note = "FAIL: built in this run but no result (job failed or was cancelled)"
            elif not status_ok(t, st):
                bad += 1; note = "FAIL: built in this run and failed (or its status line is not this target's)"
            elif reused_meta(results, t, fp) == {}:
                bad += 1; note = "FAIL: reused after planning, but its provenance is not valid"
            elif reused_meta(results, t, fp):
                m = reused_meta(results, t, fp)
                note = (f"reused after planning: same inputs verified by run {m.get('run')} at"
                        f" {m.get('commit', '?')[:12]} ({m.get('event')}, {m.get('date')})")
            else:
                note = "verified in this run"
            if st:
                summary.append(st)
            tf = os.path.join(results, slug(t), "timing.tsv")
            if os.path.exists(tf):
                timing += [f"{t}\t{l}" for l in _read(tf).splitlines() if l]
        elif dec == "reuse":
            d = ledger_entry(ledger, t, fp) or ledger_entry(pr_ledger, t, fp)
            if not d:
                bad += 1; note = "FAIL: planned to reuse, but the ledger entry is gone"
            else:
                m = json.loads(_read(os.path.join(d, "meta.json")))
                summary.append(_read(os.path.join(d, "status")).strip("\n"))
                note = (f"reused: same inputs verified by run {m.get('run')} at {m.get('commit', '?')[:12]}"
                        f" ({m.get('event')}, {m.get('date')})")
        else:
            note = "not built: " + reason
        report.append((t, fp[:12], dec, note))
    with open(os.path.join(outdir, "SUMMARY.tsv"), "w") as f:
        f.write("".join(s + "\n" for s in summary))
    with open(os.path.join(outdir, "timing.tsv"), "w") as f:
        f.write("".join(s + "\n" for s in timing))
    md = [f"### {impl}: {len(rows)} targets", "", "| target | inputs | decision | result |", "|---|---|---|---|"]
    md += [f"| {t} | `{fp}` | {d} | {n} |" for t, fp, d, n in report]
    if timing:
        md += ["", f"Slowest files built in this run ({impl}):", "", "| target | file | seconds |", "|---|---|---|"]
        tm = []
        for l in timing:
            c = l.split("\t")
            try:
                tm.append((float(c[2]), c[0], c[1]))
            except (IndexError, ValueError):
                pass
        for s, t, f in sorted(tm, reverse=True)[:20]:
            md.append(f"| {t} | {os.path.relpath(f, '/') if f.startswith('/') else f} | {s:.0f} |")
    _write(os.path.join(outdir, "report.md"), "\n".join(md) + "\n")
    print("\n".join(md))
    return 1 if bad else 0


def record(impl, plandir, results, ledger, commit, run, event, now=None, root=REPO):
    """Add this run's passing builds of impl to the ledger; drop old entries.
    A plan that cannot back a verdict (plan_errors) records nothing."""
    now = now or datetime.datetime.now(datetime.timezone.utc)
    n = 0
    errs = plan_errors(impl, plandir, root) if os.path.getsize(os.path.join(plandir, "plan.tsv")) else []
    if errs:
        print(f"{impl}: plan not valid, nothing recorded: " + "; ".join(errs))
        return 0
    for t, fp, dec, _ in read_plan(plandir):
        if impl_of(t) != impl or dec != "build" or fp == "-":
            continue
        st = result_status(results, t)
        if not st or not status_ok(t, st):
            continue
        if impl in AUDITED and not os.path.isfile(os.path.join(results, slug(t), "audit.out")):
            continue
        late = reused_meta(results, t, fp)
        if late == {}:
            continue
        d = os.path.join(ledger, impl, slug(t), fp)
        if late and ledger_entry(ledger, t, fp):
            continue                    # already there, with its own provenance
        if os.path.isdir(d):
            shutil.rmtree(d)
        os.makedirs(d)
        for f in ("status", "audit.out", "timing.tsv"):
            src = os.path.join(results, slug(t), f)
            if os.path.exists(src):
                shutil.copy(src, os.path.join(d, f))
        if late:                        # keep the run that verified it, not this one
            _write(os.path.join(d, "meta.json"), json.dumps(late))
        else:
            _write(os.path.join(d, "meta.json"), json.dumps({"format": LEDGER_FORMAT, "target": t, "fp": fp,
                   "commit": commit, "run": run, "event": event, "date": now.strftime("%Y-%m-%d")}))
            n += 1
    # prune entries not written in LEDGER_KEEP_DAYS
    cut = (now - datetime.timedelta(days=LEDGER_KEEP_DAYS)).strftime("%Y-%m-%d")
    top = os.path.join(ledger, impl)
    for s in os.listdir(top) if os.path.isdir(top) else []:
        for fp in os.listdir(os.path.join(top, s)):
            try:
                with open(os.path.join(top, s, fp, "meta.json")) as f:
                    date = json.load(f)["date"]
            except (OSError, ValueError, KeyError):
                date = ""
            if date < cut:
                shutil.rmtree(os.path.join(top, s, fp))
    print(f"{impl}: {n} new ledger entries")
    return n


def main(argv=None):
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("list")
    for c in ("inputs", "fp"):
        p = sub.add_parser(c); p.add_argument("target"); p.add_argument("--root", default=REPO)
    p = sub.add_parser("plan")
    p.add_argument("--mode", choices=["full", "main", "pr"], required=True)
    p.add_argument("--ledger"); p.add_argument("--pr-ledger"); p.add_argument("--base-root")
    p.add_argument("--out", required=True); p.add_argument("--root", default=REPO)
    p.add_argument("--defer-in-flight", action="store_true",
                   help="main: defer a target to a run on main still verifying the same inputs (GitHub API)")
    p = sub.add_parser("reuse")
    p.add_argument("target"); p.add_argument("--ledger", required=True, action="append")
    p.add_argument("--out", required=True)
    p = sub.add_parser("record-one")
    p.add_argument("target")
    for x in ("--fp", "--results", "--ledger", "--commit", "--run", "--event"):
        p.add_argument(x, required=True)
    p = sub.add_parser("verdict")
    for a in ("--impl", "--plan", "--results", "--out"):
        p.add_argument(a, required=True)
    p.add_argument("--ledger"); p.add_argument("--pr-ledger")
    p = sub.add_parser("record")
    for a in ("--impl", "--plan", "--results", "--ledger", "--commit", "--run", "--event"):
        p.add_argument(a, required=True)
    a = ap.parse_args(argv)
    if a.cmd == "list":
        print("\n".join(targets()))
    elif a.cmd == "inputs":
        print("\n".join(manifest(a.target, a.root)))
    elif a.cmd == "fp":
        print(fingerprint(a.target, a.root))
    elif a.cmd == "plan":
        rows = plan(a.mode, a.ledger, a.pr_ledger, a.base_root, a.root,
                    in_flight=github_run_in_flight if a.defer_in_flight and a.mode == "main" else None)
        mats = write_plan(rows, a.out, a.mode)
        for r in rows:
            print(f"{r[2]:6} {r[0]}: {r[3]}")
        gh = os.environ.get("GITHUB_OUTPUT")
        if gh:
            with open(gh, "a") as f:
                for impl in IMPLS:
                    f.write(f"{impl}={json.dumps(mats[impl], separators=(',', ':'))}\n")
    elif a.cmd == "reuse":
        r = late_reuse(a.target, a.ledger, a.out)
        if not r:
            print(f"{a.target}: no trusted result for these inputs yet: build")
        gh = os.environ.get("GITHUB_OUTPUT")
        if gh:
            with open(gh, "a") as f:
                f.write(f"reused={'true' if r else 'false'}\n")
    elif a.cmd == "record-one":
        d = record_one(a.target, a.fp, a.results, a.ledger, a.commit, a.run, a.event)
        gh = os.environ.get("GITHUB_OUTPUT")
        if gh:
            with open(gh, "a") as f:
                f.write(f"recorded={'true' if d else 'false'}\n")
    elif a.cmd == "verdict":
        return verdict(a.impl, a.plan, a.results, a.ledger, a.pr_ledger, a.out)
    elif a.cmd == "record":
        os.makedirs(a.ledger, exist_ok=True)
        record(a.impl, a.plan, a.results, a.ledger, a.commit, a.run, a.event)
    return 0


if __name__ == "__main__":
    sys.exit(main())
