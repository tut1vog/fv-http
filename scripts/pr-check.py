#!/usr/bin/env python3
"""Every check of the repository but the VST builds, nginx-e2e and
`validation` (docs/ci.md §11).  GitHub runs it: on a pull request that is ready
for review, on the commit a landing is about to make main (land.yml), and every
day.  Nothing has to be run here before a push; what the change touches is
worth running, e.g. one group.

  python3 scripts/pr-check.py GROUP...     only these groups, inside `nix develop`
  python3 scripts/pr-check.py              scripts/build.sh, then every group
  python3 scripts/pr-check.py --full       the same, skipping and reusing nothing
  python3 scripts/pr-check.py --list

On GitHub every failing command fails the run.  Here a failing `report` command
(registry, evidence records, documents) is only shown; a failing `block`
command (the compiler, the axioms, the freezes, the proof audits, the checkers'
own tests) fails the run.

Two kinds of command do not always run here (--full runs them):
  - the checkers' own tests, when no file they test changed since origin/main
    (scripts/ci-scope.py);
  - the audits in AUDIT, when none of their inputs (scripts/audit-cache.py)
    changed since origin/main, or when this machine already passed them for
    the same inputs (ledger in $XDG_CACHE_HOME/fv-http).
The scripts in LINES are left out when nothing that changed can affect them,
and check-axioms.py checks the changed modules and those that rest on them.
On GitHub all this holds too, compared with --verified, a commit of main that
passed every check (scripts/verified-base.py), and without the ledger.  Without one, and in the manual and release
runs, everything runs.

One command at a time, the largest taking about 9.5 GB; the checkers' own
tests, which are small, side by side.
"""
import argparse, ast, concurrent.futures, importlib.util, os, shlex, subprocess, sys, time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# (level, command[, when]).  when: "base" = compares with main, so not in a
# full run; "branch" = also not on a landing, whose commit has the generated
# text; "*_tests" = only if that scope of scripts/ci-scope.py changed (a
# command without a scope always runs).
FULL_EVENTS = ("schedule", "workflow_dispatch", "release")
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
        ("block", "python3 scripts/test_land.py"),
        ("block", "python3 scripts/test_verified_base.py"),
        ("block", "python3 scripts/test_line_scope.py"),
        ("block", "python3 scripts/test_ar_collect.py"),
        ("block", "python3 scripts/ref-conformance.py"),                  # every entry of HF's role list is answered (ref/CONFORMANCE.md)
        ("block", "python3 scripts/hs-imports.py --self-test"),           # docs/hs-v1.md (HS-F04)
    ],
    # regression corpus (extracted parser)
    "corpus": [("block", "dune test --force")],
    # no Admitted, no axioms (docs/ci.md §8)
    "axioms": [
        ("block", "python3 scripts/check-axioms.py{since}"),
        ("block", "python3 scripts/test_check_axioms.py"),
        ("block", "scripts/check-assumptions.sh"),
    ],
    # research lines, with their freezes
    "lines-1": [("block", f"scripts/check-{x}.sh") for x in ("sd", "da", "es", "pf", "p3", "mt")],
    "lines-2": [("block", f"scripts/{x}.sh") for x in ("check-inv", "check-il", "check-ip", "check-ps", "check-hs", "check-hf", "check-hf-viii", "pes-audit", "check-iv", "check-iv-hf", "check-iv-life", "check-iv-xi", "check-delta-i", "check-iv-pair", "check-iv-loans")] + [
        ("block", "scripts/check-legacy.sh"),                            # docs/legacy-proof-audit.md
        ("block", "scripts/check-e2e.sh"),                         # docs/assurance-e2e.md
        ("block", "python3 scripts/check-indep.py"),               # docs/impl-evidence.md (BK04, BP09)
        ("block", "python3 scripts/check-blind.py"),
    ],
    # the reference implementation: proofs, extraction, loopback experiments
    # (ref/README.md); needs curl, Node.js and the QUIC transport library
    "ref": [("block", "scripts/check-ref.sh")],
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
        ("report", "python3 scripts/test_check_ev.py", "ev_tests"),
        ("report", "python3 scripts/check-jd.py"),                       # docs/jd-v1.md
        ("report", "python3 scripts/jd_c1.py"),                          # docs/jd-c1-eval-v1.md
        ("report", "python3 scripts/test_jd_c1.py", "jd_tests"),
        ("report", "python3 scripts/check-jdc.py"),                      # docs/jd-c-v1.md
        ("report", "python3 scripts/test_check_jdc.py", "jd_tests"),                 # docs/jdc-final-v1.md (JDC-F17)
        ("report", "python3 scripts/check-td.py"),                       # docs/td-v1.md
        ("report", "python3 scripts/test_check_td.py", "td_tests"),
        ("report", "python3 scripts/check-td.py --measure"),             # docs/td-ii-a-v1.md, TJ-1
        ("report", "python3 scripts/check-td-sigma.py"),                 # docs/td-sigma-v1.md
        ("report", "python3 scripts/test_check_td_sigma.py", "tds_tests"),
        ("report", "python3 scripts/check_lr.py"),                       # docs/lr-v1.md
        ("report", "python3 scripts/test_check_lr.py", "lr_tests"),
        ("report", "python3 scripts/check-sd-ii.py"),                    # docs/sd-ii-a-v1.md
        ("report", "python3 scripts/test_check_sd_ii.py"),
        ("report", "python3 scripts/check-sd-ii-b.py"),                  # docs/sd-ii-b-v1.md
        ("report", "python3 scripts/test_check_sd_ii_b.py"),
        ("report", "python3 scripts/check-sd-ii-c.py"),                  # docs/sd-ii-c-v1.md
        ("report", "python3 scripts/test_check_sd_ii_c.py"),
        ("report", "python3 scripts/check-sd-ii-d.py"),                  # docs/sd-ii-d-v1.md
        ("report", "python3 scripts/test_check_sd_ii_d.py"),
        ("report", "python3 scripts/check-sd-ii-e.py"),                  # docs/sd-ii-e-v1.md
        ("report", "python3 scripts/test_check_sd_ii_e.py"),
        ("report", "python3 scripts/check-sd-ii-f.py"),                  # docs/sd-ii-f-v1.md
        ("report", "python3 scripts/test_check_sd_ii_f.py"),
        ("report", "python3 scripts/check-sd-ii-g.py"),                  # docs/sd-ii-g-v1.md
        ("report", "python3 scripts/test_check_sd_ii_g.py"),
        ("report", "python3 scripts/check-sd-ii-h.py"),                  # docs/sd-ii-h-v1.md
        ("report", "python3 scripts/test_check_sd_ii_h.py"),
        ("report", "python3 scripts/check-sd-ii-i.py"),                  # docs/sd-ii-i-v1.md
        ("report", "python3 scripts/test_check_sd_ii_i.py"),
        ("report", "python3 scripts/check-sd-ii-j.py"),                  # docs/sd-ii-j-v1.md
        ("report", "python3 scripts/test_check_sd_ii_j.py"),
        ("report", "python3 scripts/check-sd-ii-k.py"),                  # docs/sd-ii-k-v1.md
        ("report", "python3 scripts/test_check_sd_ii_k.py"),
        ("report", "python3 scripts/check-sd-ii-l.py"),                  # docs/sd-ii-l-v1.md
        ("report", "python3 scripts/test_check_sd_ii_l.py"),
        ("report", "python3 scripts/check-sd-ii-m.py"),                  # docs/sd-ii-m-v1.md
        ("report", "python3 scripts/test_check_sd_ii_m.py"),
        ("report", "python3 scripts/check-sd-ii-n.py"),                  # docs/sd-ii-n-v1.md
        ("report", "python3 scripts/test_check_sd_ii_n.py"),
        ("report", "python3 scripts/check-sd-ii-n2.py"),                 # docs/sd-ii-n-v2.md
        ("report", "python3 scripts/test_check_sd_ii_n2.py"),
        ("report", "python3 scripts/check-sd-ii-n3.py"),                 # docs/sd-ii-n-v3.md
        ("report", "python3 scripts/test_check_sd_ii_n3.py"),
        ("report", "python3 scripts/check-sd-ii-o.py"),                  # docs/sd-ii-o-v1.md
        ("report", "python3 scripts/test_check_sd_ii_o.py"),
        ("report", "python3 scripts/check-sd-ii-rc.py"),                 # docs/sd-ii-rc-a.md
        ("report", "python3 scripts/test_check_sd_ii_rc.py"),
        ("report", "python3 scripts/check-sd-ii-rc-b.py"),               # docs/sd-ii-rc-b.md
        ("report", "python3 scripts/test_check_sd_ii_rc_b.py"),
        ("report", "python3 scripts/check-sd-ii-p-i.py"),                # docs/sd-ii-p-i.md
        ("report", "python3 scripts/test_check_sd_ii_p_i.py"),
        ("report", "python3 scripts/check-sd-ii-p-ii.py"),               # docs/sd-ii-p-ii.md
        ("report", "python3 scripts/test_check_sd_ii_p_ii.py"),
        ("report", "python3 scripts/check-sd-ii-p-iii.py"),              # docs/sd-ii-p-iii.md
        ("report", "python3 scripts/test_check_sd_ii_p_iii.py"),
        ("report", "python3 scripts/check-sd-ii-q-i.py"),               # docs/sd-ii-q-i.md
        ("report", "python3 scripts/test_check_sd_ii_q_i.py"),
        ("report", "python3 scripts/check-sd-ii-q-ii.py"),              # docs/sd-ii-q-ii.md
        ("report", "python3 scripts/test_check_sd_ii_q_ii.py"),
        ("report", "python3 scripts/check-sd-ii-r.py"),                 # docs/sd-ii-r-v1.md
        ("report", "python3 scripts/test_check_sd_ii_r.py"),
        ("report", "python3 scripts/check-sd-ii-r2.py"),                # docs/sd-ii-r-v2.md
        ("report", "python3 scripts/test_check_sd_ii_r2.py"),
        ("report", "python3 scripts/check-sd-ii-r3.py"),                # docs/sd-ii-r-v3.md
        ("report", "python3 scripts/test_check_sd_ii_r3.py"),
        ("report", "python3 scripts/check-sd-ii-r4.py"),                # docs/sd-ii-r-v4.md
        ("report", "python3 scripts/test_check_sd_ii_r4.py"),
        ("report", "python3 scripts/check-sd-ii-r5.py"),                # docs/sd-ii-r-v5.md
        ("report", "python3 scripts/test_check_sd_ii_r5.py"),
        ("report", "python3 scripts/check-sd-ii-s1.py"),                # docs/sd-ii-s1.md
        ("report", "python3 scripts/test_check_sd_ii_s1.py"),
        ("report", "python3 scripts/check-sd-ii-s2.py"),                # docs/sd-ii-s2.md
        ("report", "python3 scripts/test_check_sd_ii_s2.py"),
        ("report", "python3 scripts/check-sd-ii-s3.py"),                # docs/sd-ii-s3.md
        ("report", "python3 scripts/test_check_sd_ii_s3.py"),
        ("report", "python3 scripts/check-sd-ii-sfinal.py"),            # docs/sd-ii-sfinal.md
        ("report", "python3 scripts/test_check_sd_ii_sfinal.py"),
        ("report", "python3 scripts/check-sd-ii-tfinal.py"),            # docs/sd-ii-t-final.md
        ("report", "python3 scripts/test_check_sd_ii_tfinal.py"),
        ("report", "python3 scripts/check-sd-ii-u1.py"),                # docs/sd-ii-u1.md
        ("report", "python3 scripts/test_check_sd_ii_u1.py"),
        ("report", "python3 scripts/check-sd-ii-u2.py"),                # docs/sd-ii-u2.md
        ("report", "python3 scripts/test_check_sd_ii_u2.py"),
        ("report", "python3 scripts/check-sd-ii-u3.py"),                # docs/sd-ii-u3.md
        ("report", "python3 scripts/test_check_sd_ii_u3.py"),
        ("report", "python3 scripts/check-sd-ii-v1.py"),                # docs/sd-ii-v1.md
        ("report", "python3 scripts/test_check_sd_ii_v1.py"),
        ("report", "python3 scripts/check-baseline21.py"),              # docs/sd-ii-vi.md F288
        ("report", "python3 scripts/test_check_baseline21.py"),
        ("report", "python3 scripts/check-sd2-xa.py"),                   # docs/sd2-x-a.md
        ("report", "python3 scripts/test_check_sd2_xa.py"),
        ("report", "python3 scripts/check-eb.py"),                       # docs/eb-v1.md
        ("report", "python3 scripts/test_check_eb.py", "jd_tests"),
        ("report", "python3 scripts/eb_pilot.py"),                       # docs/eb-ii-a-v1.md
        ("report", "python3 scripts/test_eb_pilot.py", "jd_tests"),
        ("report", "python3 scripts/eb_protocol.py"),                    # docs/eb-ii-b-v1.md
        ("report", "python3 scripts/test_eb_protocol.py", "jd_tests"),
        ("report", "python3 scripts/eb_freeze.py"),                      # docs/eb-ii-c1-v1.md
        ("report", "python3 scripts/test_eb_freeze.py", "jd_tests"),
        ("report", "python3 scripts/test_jd_eval.py", "jd_tests"),
        ("report", "python3 scripts/test_check_jd.py", "jd_tests"),             # the projection of the records (JD-F14)
        ("report", "bash scripts/pc-accept.sh"),                         # docs/pc-method.md PC130
        ("report", "python3 scripts/ar-check.py"),                       # docs/asset-registry.md, ar-ii.md, ar-iii.md, ar-iv.md
        ("report", "python3 scripts/ar-graph.py check"),
        ("report", "python3 scripts/ar-evidence.py check"),
        ("report", "python3 scripts/ar-delta.py check"),
        ("report", "python3 scripts/ar-delta.py report --base {base} --gate", "base"),
        ("report", "python3 scripts/ar-final.py check"),
        ("report", "python3 scripts/ar-final.py compat --base {base}", "base"),
        ("report", "python3 scripts/ar-ci.py check"),                    # CI evidence against the GitHub API
        ("report", "python3 scripts/impl-deps-term.py"),                 # docs/assurance-closure.md
        ("report", "python3 scripts/ev-term-deps.py --check"),           # docs/ev-v5.md (EV-F08)
    ],
    # the registry's statements asked from Rocq again: Check, Print
    # Assumptions, rocqchk (in parts, side by side)
    "collect": [("report", "python3 scripts/ar-collect.py --check")],
}

# Around the groups that read the generated text of the documents: it is made
# as main will make it after the merge, and taken back (docs/ci.md §9).
GENERATED = {"self-tests", "records"}
BEFORE = [("report", "python3 scripts/entry-docs.py check-pr --base {base}", "branch"),
          ("report", "python3 scripts/entry-docs.py generate")]
AFTER = [("report", "python3 scripts/entry-docs.py reset --base {base}", "branch")]

# Groups whose commands run side by side: Python only, on copies of the repository.
PARALLEL = {"self-tests"}

# The long audits, whose inputs scripts/audit-cache.py lists.  `pes` is the
# comparison inside scripts/pes-audit.sh, which reads AUDIT_SKIP and
# AUDIT_LEDGER itself; the rest of that script always runs.
AUDIT = {"python3 scripts/check-vacuous.py": "vacuous", "python3 scripts/check-indep.py": "indep",
         "python3 scripts/check-blind.py": "blind", "python3 scripts/ar-collect.py --check": "ar",
         "scripts/pes-audit.sh": "pes"}

# A change of what decides here runs every script in LINES and every test.  Not
# one of GROUPS alone, which most stages of a research line make to add their
# checks (known_commands): that runs the commands it adds or changes.
ME = "scripts/pr-check.py"
DECIDE = {ME, "scripts/line_scope.py", "scripts/verified-base.py"}
# The scripts of research lines that take long, left out when nothing that
# changed can affect them (scripts/line_scope.py).  Not check-legacy.sh, which
# reads every theory; pes-audit.sh has its own list (AUDIT).
LINES = {f"scripts/{x}.sh" for x in ("check-sd", "check-es", "check-p3", "check-mt", "check-inv", "check-il", "check-ip", "check-ps",
                                     "check-iv", "check-ref")}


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


def known_commands(root, base):
    """The entries of GROUPS at base, if this file differs from the one there
    in nothing else (comments aside); None if it does, or that is unknown."""
    def parts(text):
        body = ast.parse(text).body
        at = [n for n in body if isinstance(n, ast.Assign) and [getattr(t, "id", "") for t in n.targets] == ["GROUPS"]]
        if len(at) != 1:
            raise ValueError("no single GROUPS")
        return [ast.dump(n) for n in body if n is not at[0]], eval(compile(ast.Expression(at[0].value), ME, "eval"), {"__builtins__": {}})
    try:
        with open(os.path.join(root, ME), encoding="utf-8") as f:
            rest, _ = parts(f.read())
        old, groups = parts(git(root, "show", f"{base}:{ME}") or "")
        return {tuple(c) for cs in groups.values() for c in cs} if rest == old else None
    except Exception:       # whatever the reason: everything runs
        return None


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
        if w in ("base", "branch") and event in FULL_EVENTS or w == "branch" and event == "landing":
            continue
        skip = scope is not None and not scope.get(w, True)
        out.append((level, cmd, "nothing it tests changed" if skip else None))
    return out


def run(groups, event, base, env=None, root=REPO, call=None, full=False, verified=""):
    """Runs every command, whatever fails.  Returns (blocking failures, reported failures)."""
    env = dict(os.environ if env is None else env)
    if {"axioms", "lines-1", "lines-2"} <= set(groups):
        env.setdefault("CLOSED_BY", "check-axioms")     # scripts/closed-lib.sh: check-axioms.py checks every constant
    def shell(c, e, quiet=False):
        p = subprocess.run(["bash", "-eo", "pipefail", "-c", c], cwd=root, env=e, text=True, errors="replace",
                           **({"stdout": subprocess.PIPE, "stderr": subprocess.STDOUT} if quiet else {}))
        return (p.returncode, p.stdout) if quiet else p.returncode
    local = not event and not full
    since = base if local else verified if event and event not in FULL_EVENTS and not full else ""
    changed = changed_files(root, since) if since else None
    known = known_commands(root, since) if changed and ME in changed else None
    if known is not None:
        changed = changed - {ME}
    scope = load("ci_scope", "ci-scope.py").scope("pull_request", None if changed is None else sorted(changed), root) if since else None
    lines = load("line_scope", "line_scope.py") if changed is not None and not changed & DECIDE else None
    same = "no input changed since " + ("origin/main" if local else since[:12])
    bad, rep = [], []

    def done(level, shown, rc, t):
        print("::endgroup::" if event else f"   {'ok' if rc == 0 else 'FAILED'} ({t:.0f} s)", flush=True)
        if rc:
            (bad if level == "block" or event else rep).append(shown)
            if event:
                print(f"::error::{shown} failed", flush=True)

    def one(g, level, cmd, shown, e):
        cmd, shown = (c.replace("{base}", shlex.quote(base)).replace("{since}", f" --since {shlex.quote(since)}" if since else "")
                      for c in (cmd, shown))
        print(f"::group::{shown}" if event else f"== [{g}] {shown}", flush=True)
        t = time.time()
        done(level, shown, (call or shell)(cmd, e), time.time() - t)

    def group(g):
        jobs = []
        for level, cmd, skip in plan(g, event, scope):
            e, name, shown = env, AUDIT.get(cmd), cmd
            if known is not None and not any(c[:2] == (level, cmd) for c in known):
                jobs.append((level, cmd, shown, e))         # new here: no earlier result
                continue
            if name and local:
                if unchanged(name, changed, root):
                    if name == "pes":
                        e = dict(env, AUDIT_SKIP="pes")
                    else:
                        skip = same
                else:
                    e = {**env, **ledger_env(root)}
                    if name != "pes":
                        cmd = f"python3 scripts/audit-cache.py run {name} --ledger {shlex.quote(e['AUDIT_LEDGER'])} --mode reuse --record -- {cmd}"
            elif name and since and unchanged(name, changed, root):
                if name == "pes":
                    e = dict(env, AUDIT_SKIP="pes")
                else:
                    skip = same
            if cmd in LINES and not skip and lines and not lines.affected(root, cmd, changed):
                skip = "nothing that changed can affect it"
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


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("groups", nargs="*", metavar="GROUP")
    ap.add_argument("--full", action="store_true", help="skip and reuse nothing")
    ap.add_argument("--event", default="", help="the GitHub event (CI)")
    ap.add_argument("--base", default="", help="the base commit (default: where HEAD left origin/main)")
    ap.add_argument("--verified", default="", help="a commit that passed every check (CI: scripts/verified-base.py)")
    ap.add_argument("--list", action="store_true")
    a = ap.parse_args(argv)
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
    os.environ.setdefault("DUNE_CACHE", "enabled")      # as scripts/build.sh: the other setting rebuilds everything
    if not a.groups and subprocess.run(["scripts/build.sh"], cwd=REPO).returncode:
        print("pr-check: the build failed"); return 1
    groups = a.groups or list(GROUPS)
    head = (git(REPO, "rev-parse", "--short=12", "HEAD") or "").strip()
    dirty = "" if a.event or not (git(REPO, "status", "--porcelain") or "").strip() else " with uncommitted changes"
    bad, rep = run(groups, a.event, base or "origin/main", full=a.full, verified=a.verified)
    lines = [f"- FAILED: `{c}`" for c in bad] + [f"- reported, fails on GitHub: `{c}`" for c in rep]
    if not bad:
        lines.append(f"pr-check: {'all' if not a.groups else ' '.join(groups)} passed at {head}{dirty} (main {base[:12]})")
    print("\n".join(lines))
    if a.event and bad and os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            f.write("\n".join(lines) + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
