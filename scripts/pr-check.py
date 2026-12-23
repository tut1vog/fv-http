#!/usr/bin/env python3
"""Every check of the repository but the VST builds, nginx-e2e and
`validation`, on the author's machine (docs/ci.md §11).  Run it before a pull
request is merged into main; work saved on a branch needs only the checks of
what it changed.

  python3 scripts/pr-check.py              inside `nix develop`: scripts/build.sh, then every check
  python3 scripts/pr-check.py --full       the same, skipping and reusing nothing
  python3 scripts/pr-check.py GROUP...     only these groups
  python3 scripts/pr-check.py --verify REV was the content of REV checked?
  python3 scripts/pr-check.py --list

A pass of all groups on a clean tree is recorded as an empty commit whose
message names the tree (RECORD).  CI refuses a pull request that does not end
in such a commit, and repeats only the group `static` there;
scripts/hooks/pre-push asks for the record on a push to main, not on other
branches.  CI runs every group once a day.

HEAD must contain the current origin/main.  A failing `block` command fails
the run: the compiler, the axioms, the freezes, the proof audits, the
checkers' own tests.  A failing `report` command (registry, evidence records,
documents) is only shown, but it fails the daily run: fix it in the same pull
request.

Two kinds of command do not always run locally (--full runs them, and so
does CI every day):
  - the checkers' own tests, when no file they test changed since origin/main
    (scripts/ci-scope.py);
  - the audits in AUDIT, when none of their inputs (scripts/audit-cache.py)
    changed since origin/main, or when this machine already passed them for
    the same inputs (ledger in $XDG_CACHE_HOME/fv-http).

One command at a time, the largest taking about 9.5 GB; the checkers' own
tests, which are small, side by side.
"""
import argparse, concurrent.futures, importlib.util, os, re, shlex, subprocess, sys, time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# (level, command[, when]).  when: "local" / "ci" = only there; "ar_tests",
# "vst_tests" = locally only if that scope of scripts/ci-scope.py changed.
GROUPS = {
    # reads the sources and the history only: under a minute, no build, so CI
    # repeats it on every pull request
    "static": [
        ("block", "python3 scripts/check-eval.py --require-history --base {base}"),      # docs/eval-protocol-v2.md §6
        ("block", "python3 scripts/check-ev.py --frozen"),               # the frozen EV evidence (docs/ev-protocol.md)
        ("block", "python3 scripts/check-profile-v1.py"),                # Profile v1, v2 freezes and their scripts' tests
        ("block", "python3 scripts/test_check_profile_v1.py"),
        ("block", "python3 scripts/check-profile-v2.py"),
        ("block", "python3 scripts/test_check_profile_v2.py"),
        ("block", "python3 scripts/test_check_p3_freeze.py"),            # the freeze itself: check-p3.sh
        ("block", "python3 scripts/impl-deps.py"),                       # refinement lemmas on the path of the implementation theorems
        ("block", "python3 scripts/check-impl-closure.py"),              # closure map and pinned scope (docs/impl-closure.md)
        ("block", "python3 implementations/nginx/tools/check-e2e.py --closure"),   # e2e/closure.txt, and syntax Rocq 9.1 lacks (docs/vst-link.md)
        ("block", "python3 scripts/check-iv-layers.py"),                 # the semantics of nginx and HAProxy load no candidate (docs/iv-v8.md, docs/iv-hap-v1.md)
        ("block", "python3 scripts/test_check_iv_layers.py"),
        ("block", "python3 scripts/test_pr_check.py"),
        ("block", "python3 scripts/test_ci_scope.py"),
    ],
    # regression corpus (extracted parser)
    "corpus": [("block", "dune test --force")],
    # no Admitted, no axioms (docs/ci.md §8)
    "axioms": [
        ("block", "python3 scripts/check-axioms.py"),
        ("block", "python3 scripts/test_check_axioms.py"),
        ("block", "scripts/check-assumptions.sh"),
    ],
    # research lines, with their freezes
    "lines-1": [("block", f"scripts/check-{x}.sh") for x in ("sd", "da", "es", "pf", "p3", "mt")],
    "lines-2": [("block", f"scripts/{x}.sh") for x in ("check-inv", "check-il", "check-ip", "check-ps", "pes-audit", "check-iv")] + [
        ("block", "scripts/check-legacy.sh"),                            # docs/legacy-proof-audit.md
        ("block", "scripts/check-e2e.sh"),                         # docs/assurance-e2e.md
        ("block", "python3 scripts/check-indep.py"),               # docs/impl-evidence.md (BK04, BP09)
        ("block", "python3 scripts/check-blind.py"),
    ],
    # docs/impl-evidence.md (BQ08, BR); the first command checks the pruning against exhaustive walks
    "vacuous": [("block", "python3 scripts/test_check_vacuous.py"), ("block", "python3 scripts/check-vacuous.py")],
    # the checkers' own tests
    "self-tests": [
        ("block", "python3 scripts/test_audit_cache.py", "vst_tests"),
        ("block", "python3 scripts/vst/test_vstplan.py", "vst_tests"),
        ("block", "python3 scripts/test_check_eval.py", "ar_tests"),
        ("report", "python3 scripts/test_entry_docs.py", "ar_tests"),
        ("report", "python3 scripts/test_ar_check.py", "ar_tests"),
        ("report", "python3 scripts/test_ar_graph.py", "ar_tests"),
        ("report", "python3 scripts/test_ar_evidence.py", "ar_tests"),
        ("report", "python3 scripts/test_ar_delta.py", "ar_tests"),
        ("report", "python3 scripts/test_ar_final.py", "ar_tests"),
    ],
    # what the registry, the evidence files and the documents say about the
    # proofs
    "records": [
        ("report", "python3 scripts/check-readme-theorems.py"),          # statements quoted in the documents
        ("report", "python3 scripts/check-ev.py"),                       # docs/ev-protocol.md
        ("report", "python3 scripts/test_check_ev.py"),
        ("report", "python3 scripts/check-jd.py"),                       # docs/jd-v1.md
        ("report", "python3 scripts/check-jdc.py"),                      # docs/jd-c-v1.md
        ("report", "python3 scripts/test_check_jdc.py"),                 # docs/jdc-final-v1.md (JDC-F17)
        ("report", "python3 scripts/check-td.py"),                       # docs/td-v1.md
        ("report", "python3 scripts/test_check_td.py"),
        ("report", "python3 scripts/check-td.py --measure"),             # docs/td-ii-a-v1.md, TJ-1
        ("report", "python3 scripts/check_lr.py"),                       # docs/lr-v1.md
        ("report", "python3 scripts/test_check_lr.py"),
        ("report", "python3 scripts/check-eb.py"),                       # docs/eb-v1.md
        ("report", "python3 scripts/test_check_eb.py"),
        ("report", "python3 scripts/eb_pilot.py"),                       # docs/eb-ii-a-v1.md
        ("report", "python3 scripts/test_eb_pilot.py"),
        ("report", "python3 scripts/eb_protocol.py"),                    # docs/eb-ii-b-v1.md
        ("report", "python3 scripts/test_eb_protocol.py"),
        ("report", "python3 scripts/test_jd_eval.py"),
        ("report", "python3 scripts/test_check_jd.py"),             # the projection of the records (JD-F14)
        ("report", "bash scripts/pc-accept.sh"),                         # docs/pc-method.md PC130
        ("report", "python3 scripts/ar-check.py"),                       # docs/asset-registry.md, ar-ii.md, ar-iii.md, ar-iv.md
        ("report", "python3 scripts/ar-graph.py check"),
        ("report", "python3 scripts/ar-evidence.py check"),
        ("report", "python3 scripts/ar-delta.py check"),
        ("report", "python3 scripts/ar-delta.py report --base {base} --gate", "local"),
        ("report", "python3 scripts/ar-final.py check"),
        ("report", "python3 scripts/ar-final.py compat --base {base}", "local"),
        ("report", "python3 scripts/ar-ci.py check"),                    # CI evidence against the GitHub API
        ("report", "python3 scripts/impl-deps-term.py"),                 # docs/assurance-closure.md
        ("report", "python3 scripts/ev-term-deps.py --check"),           # docs/ev-v5.md (EV-F08)
        ("report", "python3 scripts/ar-collect.py --check"),             # Check, Print Assumptions, rocqchk
    ],
}

# Around the groups that read the generated text of the documents: it is made
# as main will make it after the merge, and taken back (docs/ci.md §9).
GENERATED = {"self-tests", "records"}
BEFORE = [("report", "python3 scripts/entry-docs.py check-pr --base {base}", "local"),
          ("report", "python3 scripts/entry-docs.py generate")]
AFTER = [("report", "python3 scripts/entry-docs.py reset --base {base}", "local")]

# Groups whose commands run side by side: Python only, on copies of the repository.
PARALLEL = {"self-tests"}

# The long audits, whose inputs scripts/audit-cache.py lists.  `pes` is the
# comparison inside scripts/pes-audit.sh, which reads AUDIT_SKIP and
# AUDIT_LEDGER itself; the rest of that script always runs.
AUDIT = {"python3 scripts/check-vacuous.py": "vacuous", "python3 scripts/ar-collect.py --check": "ar",
         "scripts/pes-audit.sh": "pes"}


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(REPO, "scripts", file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def git(root, *args):
    p = subprocess.run(["git", "-C", root, *args], capture_output=True, text=True)
    return p.stdout if p.returncode == 0 else None


def changed_files(root, base):
    """The files that differ from base, uncommitted and untracked ones included; None when unknown."""
    a = git(root, "diff", "--name-only", "--no-renames", "-z", base)
    b = git(root, "ls-files", "--others", "--exclude-standard", "-z")
    return None if a is None or b is None else {f for f in (a + b).split("\0") if f}


def unchanged(audit, changed, root=REPO):
    """No input of the audit differs from the base: its result is the base's.
    Unknown changes, an unknown input list and a deleted file count as a change."""
    if changed is None or any(not os.path.exists(os.path.join(root, f)) for f in changed):
        return False
    ac = load("audit_cache", "audit-cache.py")
    try:
        lines = ac.manifest(audit, root)
    except (ac.Uncertain, OSError):
        return False
    inputs = {"scripts/audit-cache.py"}
    for kind, *w in (l.split("\t") for l in lines[1:]):
        if kind == "file":
            inputs.add(w[0])
        elif kind == "vo":
            inputs.add(w[0].removeprefix("_build/default/")[:-1])        # X.vo: X.v
        elif kind == "module":
            inputs.add(f"{w[1]}/{w[0]}.v")
    return not inputs & changed


def local_ledger():
    return os.path.join(os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache"), "fv-http", "audit-ledger")


def ledger_env(root):
    """This machine's own results, for scripts/audit-cache.py; CI never sees them."""
    return {"AUDIT_LEDGER": local_ledger(), "AUDIT_MODE": "reuse", "AUDIT_RECORD": "true", "GITHUB_RUN_ID": "local",
            "GITHUB_RUN_ATTEMPT": "0", "GITHUB_EVENT_NAME": "local", "GITHUB_SHA": (git(root, "rev-parse", "HEAD") or "").strip()}


def plan(group, event, scope=None):
    """[(level, command, reason it is skipped or None)] for this event ('' = local)."""
    out = []
    for level, cmd, *when in GROUPS[group] if isinstance(group, str) else group:
        w = when[0] if when else None
        if w == "local" and event or w == "ci" and not event:
            continue
        skip = w in ("ar_tests", "vst_tests") and not event and scope is not None and not scope[w]
        out.append((level, cmd, "nothing it tests changed" if skip else None))
    return out


def run(groups, event, base, env=None, root=REPO, call=None, full=False):
    """Runs every command, whatever fails.  Returns (blocking failures, reported failures)."""
    env = dict(os.environ if env is None else env)
    if {"axioms", "lines-1", "lines-2"} <= set(groups):
        env.setdefault("CLOSED_BY", "check-axioms")     # scripts/closed-lib.sh: check-axioms.py checks every constant
    def shell(c, e, quiet=False):
        p = subprocess.run(["bash", "-eo", "pipefail", "-c", c], cwd=root, env=e, text=True, errors="replace",
                           **({"stdout": subprocess.PIPE, "stderr": subprocess.STDOUT} if quiet else {}))
        return (p.returncode, p.stdout) if quiet else p.returncode
    local = not event and not full
    changed = changed_files(root, base) if local else None
    scope = load("ci_scope", "ci-scope.py").scope("pull_request", None if changed is None else sorted(changed), root) if local else None
    bad, rep = [], []

    def done(level, shown, rc, t):
        print("::endgroup::" if event else f"   {'ok' if rc == 0 else 'FAILED'} ({t:.0f} s)", flush=True)
        if rc:
            (bad if level == "block" or event else rep).append(shown)
            if event:
                print(f"::error::{shown} failed", flush=True)

    def one(g, level, cmd, shown, e):
        cmd, shown = (c.replace("{base}", shlex.quote(base)) for c in (cmd, shown))
        print(f"::group::{shown}" if event else f"== [{g}] {shown}", flush=True)
        t = time.time()
        done(level, shown, (call or shell)(cmd, e), time.time() - t)

    def group(g):
        jobs = []
        for level, cmd, skip in plan(g, event, scope):
            e, name, shown = env, AUDIT.get(cmd), cmd
            if name and local:
                if unchanged(name, changed, root):
                    if name == "pes":
                        e = dict(env, AUDIT_SKIP="pes")
                    else:
                        skip = "no input changed since origin/main"
                else:
                    e = {**env, **ledger_env(root)}
                    if name != "pes":
                        cmd = f"python3 scripts/audit-cache.py run {name} --ledger {shlex.quote(e['AUDIT_LEDGER'])} --mode reuse --record -- {cmd}"
            if skip:
                print(f"== [{g}] {shown}: skipped, {skip}", flush=True)
                continue
            jobs.append((level, cmd, shown, e))
        if g not in PARALLEL or call:
            for level, cmd, shown, e in jobs:
                one(g, level, cmd, shown, e)
            return

        def timed(j):
            t = time.time()
            return (*shell(j[1], j[3], quiet=True), time.time() - t)
        with concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 2) as pool:
            left = {pool.submit(timed, j): j for j in jobs}
            for f in concurrent.futures.as_completed(left):
                rc, out, t = f.result()
                level, _, shown, _ = left[f]
                print(f"::group::{shown}" if event else f"== [{g}] {shown}")
                if rc or event:
                    print(out, end="")
                done(level, shown, rc, t)

    first = next((g for g in groups if g in GENERATED), None)
    try:
        for g in groups:
            if g == first:
                for level, cmd, _ in plan(BEFORE, event):
                    one("documents", level, cmd, cmd, env)
            group(g)
    finally:
        if first:
            for level, cmd, _ in plan(AFTER, event):
                one("documents", level, cmd, cmd, env)
    return bad, rep


# The record of a pass: a line of the message of an empty commit, so it names
# the tree of the commit that carries it.
RECORD = "Pr-Check: tree {tree} on main {main}"


def verify(rev, root=REPO):
    """Why the content of rev was not checked, or None if it was."""
    msg, tree = git(root, "log", "-1", "--format=%B", rev), git(root, "rev-parse", f"{rev}^{{tree}}")
    if msg is None or tree is None:
        return f"{rev}: no such commit"
    m = re.findall("^" + RECORD.format(tree="([0-9a-f]{40})", main="([0-9a-f]{40})") + "$", msg, re.M)
    if not m:
        return f"{rev[:12]}: its last commit records no pass of scripts/pr-check.py"
    if m[-1][0] != tree.strip():
        return f"{rev[:12]}: the content changed after scripts/pr-check.py passed"
    if git(root, "merge-base", "--is-ancestor", m[-1][1], rev) is None:
        return f"{rev[:12]}: the recorded main {m[-1][1][:12]} is not part of the branch"
    return None


def record(main, root=REPO):
    tree = git(root, "rev-parse", "HEAD^{tree}").strip()
    return git(root, "commit", "--allow-empty", "--no-verify", "-q", "-m",
               "pr-check passed\n\n" + RECORD.format(tree=tree, main=main)) is not None


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("groups", nargs="*", metavar="GROUP")
    ap.add_argument("--full", action="store_true", help="skip and reuse nothing")
    ap.add_argument("--event", default="", help="the GitHub event (CI)")
    ap.add_argument("--base", default="", help="the base commit (default: where HEAD left origin/main)")
    ap.add_argument("--verify", metavar="REV", help="exit 0 if REV records a pass for its content")
    ap.add_argument("--list", action="store_true")
    a = ap.parse_args(argv)
    if a.verify:
        why = verify(a.verify)
        print(f"pr-check: {why or a.verify[:12] + ': checked'}")
        return 1 if why else 0
    if a.list:
        for g, cs in GROUPS.items():
            for c in cs:
                print(f"{g:10} {c[0]:6} {c[1]}{'   (' + c[2] + ')' if c[2:] else ''}")
        return 0
    unknown = [g for g in a.groups if g not in GROUPS]
    if unknown:
        ap.error(f"unknown group: {' '.join(unknown)} (one of {' '.join(GROUPS)})")
    base = a.base
    if not a.event:
        if git(REPO, "fetch", "-q", "origin", "main:refs/remotes/origin/main") is None:
            print("pr-check: could not fetch origin/main; comparing with the copy here")
        base = base or (git(REPO, "merge-base", "origin/main", "HEAD") or "").strip()
        tip = (git(REPO, "rev-parse", "origin/main") or "").strip()
        if not a.groups and base != tip:
            print("pr-check: HEAD does not contain the current origin/main: merge it first, so that the result merged is the one checked")
            return 1
    if not a.groups and subprocess.run(["scripts/build.sh"], cwd=REPO).returncode:
        print("pr-check: the build failed"); return 1
    groups = a.groups or list(GROUPS)
    head = (git(REPO, "rev-parse", "--short=12", "HEAD") or "").strip()
    tree = (git(REPO, "rev-parse", "HEAD^{tree}") or "").strip()
    dirty = "" if a.event or not (git(REPO, "status", "--porcelain") or "").strip() else " with uncommitted changes"
    bad, rep = run(groups, a.event, base or "origin/main", full=a.full)
    lines = [f"- FAILED: `{c}`" for c in bad] + [f"- reported, fails the daily run: `{c}`" for c in rep]
    if not bad:
        lines.append(f"pr-check: {'all' if not a.groups else ' '.join(groups)} passed at {head}{dirty} (main {base[:12]})")
    print("\n".join(lines))
    if not bad and not a.event and not a.groups:
        clean = not (git(REPO, "status", "--porcelain") or "").strip() and (git(REPO, "rev-parse", "HEAD^{tree}") or "").strip() == tree
        if dirty or not clean:
            print("pr-check: not recorded: commit the changes and run it again")
        elif record(base):
            print("pr-check: recorded in a new empty commit: push the branch")
        else:
            print("pr-check: the pass could not be recorded: git commit failed"); return 1
    if a.event and bad and os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            f.write("\n".join(lines) + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
