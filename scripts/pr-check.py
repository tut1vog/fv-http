#!/usr/bin/env python3
"""The checks of a pull request, except the VST builds: one list, run by CI
(.github/workflows/ci.yml, one job or step per group) and locally by one
command (docs/ci.md §11).

  python3 scripts/pr-check.py              inside `nix develop`: dune build, then every blocking check
  python3 scripts/pr-check.py --fast       the same without the two slowest (FAST below), left to CI
  python3 scripts/pr-check.py --reports    also the checks that only report
  python3 scripts/pr-check.py GROUP...     only these groups
  python3 scripts/pr-check.py --list

A failing `block` command fails the group: the compiler, the axioms, the
freezes, the proof audits.  A failing `report` command (registry, evidence
records, documents) is shown as a warning on pull requests and on pushes to
main, and fails the daily, manual and release runs.

The command runs one check at a time; the largest takes about 9.5 GB.
Locally the PES freeze and check-vacuous start from scratch (12
and 26 minutes on 4 cores); CI may reuse main's result (docs/ci.md §8).  The VST proofs, nginx-e2e, the
checkers' own tests and `validation` are not here: CI runs them when their
inputs change.
"""
import argparse, importlib.util, os, shlex, subprocess, sys, time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FULL_EVENTS = ("schedule", "workflow_dispatch", "release")

# (level, command[, when]).  when: "pr" = not repeated on a push to main (the
# pull request ran it); "ci" = only in CI, because it rewrites files.
GROUPS = {
    # needs the history: the freeze anchors read it (docs/eval-protocol-v2.md §6)
    "eval": [("block", "python3 scripts/check-eval.py --require-history --base {base}")],
    "quick": [
        ("block", "dune test --force"),                                  # regression corpus (extracted parser)
        ("block", "python3 scripts/check-ev.py --frozen"),               # the frozen EV evidence (docs/ev-protocol.md)
        ("block", "python3 scripts/check-profile-v1.py"),                # Profile v1, v2 freezes and their scripts' tests
        ("block", "python3 scripts/test_check_profile_v1.py"),
        ("block", "python3 scripts/check-profile-v2.py"),
        ("block", "python3 scripts/test_check_profile_v2.py"),
        ("block", "python3 scripts/test_check_p3_freeze.py"),            # the freeze itself: check-p3.sh
        ("block", "python3 scripts/impl-deps.py"),                       # refinement lemmas on the path of the implementation theorems
        ("block", "python3 scripts/check-impl-closure.py"),              # closure map and pinned scope (docs/impl-closure.md)
        ("block", "python3 implementations/nginx/tools/check-e2e.py --closure"),   # e2e/closure.txt is the Require closure (docs/vst-link.md)
    ],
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
        ("block", "scripts/check-e2e.sh", "pr"),                         # docs/assurance-e2e.md
        ("block", "python3 scripts/check-indep.py", "pr"),               # docs/impl-evidence.md (BK04, BP09)
        ("block", "python3 scripts/check-blind.py", "pr"),
    ],
    # docs/impl-evidence.md (BQ08, BR); the first command checks the pruning against exhaustive walks
    "vacuous": [("block", "python3 scripts/test_check_vacuous.py"), ("block", "python3 scripts/check-vacuous.py")],
    # what the registry, the evidence files and the documents say about the proofs
    "records": [
        ("report", "python3 scripts/entry-docs.py generate", "ci"),
        ("report", "python3 scripts/check-readme-theorems.py"),          # statements quoted in the documents
        ("report", "python3 scripts/check-ev.py"),                       # docs/ev-protocol.md
        ("report", "python3 scripts/test_check_ev.py", "pr"),
        ("report", "python3 scripts/check-jd.py"),                       # docs/jd-v1.md
        ("report", "python3 scripts/check-jdc.py"),                      # docs/jd-c-v1.md
        ("report", "python3 scripts/test_jd_eval.py", "pr"),
        ("report", "python3 scripts/test_check_jd.py", "pr"),             # the projection of the records (JD-F14)
        ("report", "bash scripts/pc-accept.sh"),                         # docs/pc-method.md PC130
        ("report", "python3 scripts/impl-deps-term.py", "pr"),           # docs/assurance-closure.md
        ("report", "python3 scripts/ev-term-deps.py --check", "pr"),     # docs/ev-v5.md (EV-F08)
        ("report", "python3 scripts/ar-collect.py --check"),             # Check, Print Assumptions, rocqchk (docs/asset-registry.md)
    ],
}

# --fast (local only): what replaces the two slowest commands
FAST = {"scripts/pes-audit.sh": "", "python3 scripts/check-vacuous.py": "python3 scripts/check-vacuous.py --text-only"}


def audit_cache():
    spec = importlib.util.spec_from_file_location("audit_cache", os.path.join(REPO, "scripts", "audit-cache.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


# the audit of a group whose result CI may reuse (scripts/audit-cache.py, docs/ci.md §8);
# scripts/pes-audit.sh calls audit-cache.py itself
AUDIT = {"vacuous": "vacuous", "records": "ar", "lines-2": "pes"}


def plan(group, event):
    """The (level, command) pairs of a group that run for this event ('' = local)."""
    out = []
    for level, cmd, *when in GROUPS[group]:
        if when == ["pr"] and event == "push" or when == ["ci"] and not event:
            continue
        out.append((level, cmd))
    return out


def wrapped(group, cmd, env):
    """The command, through the ledger when CI gives one and it is the group's audit."""
    name = AUDIT.get(group)
    if env.get("AUDIT_LEDGER") and name and audit_cache().name_of(cmd) == name and cmd != "scripts/pes-audit.sh":
        rec = "--record " if env.get("AUDIT_RECORD") == "true" else ""
        pr = f"--pr-ledger {shlex.quote(env['AUDIT_PR_LEDGER'])} " if env.get("AUDIT_PR_LEDGER") else ""
        return (f"python3 scripts/audit-cache.py run {name} --ledger {shlex.quote(env['AUDIT_LEDGER'])} {pr}"
                f"--mode {env.get('AUDIT_MODE', 'full')} {rec}-- {cmd}")
    return cmd


def run(groups, event, base, env=None, root=REPO, call=None, fast=False):
    """Runs every command, whatever fails.  Returns (blocking failures, reported failures)."""
    env = dict(os.environ if env is None else env)
    if {"axioms", "lines-1", "lines-2"} <= set(groups):
        env.setdefault("CLOSED_BY", "check-axioms")     # scripts/closed-lib.sh: check-axioms.py checks every constant
    call = call or (lambda c: subprocess.run(["bash", "-eo", "pipefail", "-c", c], cwd=root, env=env).returncode)
    gh = bool(event)
    bad, rep = [], []
    for g in groups:
        for level, cmd in plan(g, event):
            if fast and cmd in FAST:
                print(f"== [{g}] {cmd}: left to CI (--fast)", flush=True)
                cmd = FAST[cmd]
                if not cmd:
                    continue
            cmd = cmd.replace("{base}", shlex.quote(base))
            print(f"::group::{cmd}" if gh else f"== [{g}] {cmd}", flush=True)
            t = time.time()
            rc = call(wrapped(g, cmd, env))
            print("::endgroup::" if gh else f"   {'ok' if rc == 0 else 'FAILED'} ({time.time() - t:.0f} s)", flush=True)
            if rc == 0:
                continue
            if level == "block" or event in FULL_EVENTS:
                bad.append(cmd)
                if gh:
                    print(f"::error::{cmd} failed", flush=True)
            else:
                rep.append(cmd)
                if gh:
                    print(f"::warning title=Reported only::{cmd} failed; it does not block (docs/ci.md §11)", flush=True)
    return bad, rep


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("groups", nargs="*", metavar="GROUP")
    ap.add_argument("--reports", action="store_true", help="also the groups that only report")
    ap.add_argument("--fast", action="store_true", help="leave the two slowest checks to CI")
    ap.add_argument("--event", default="", help="the GitHub event (CI)")
    ap.add_argument("--base", default="", help="the base commit, for the EVAL freeze (default: where HEAD left origin/main)")
    ap.add_argument("--list", action="store_true"); ap.add_argument("--audit", metavar="GROUP", choices=list(GROUPS))
    a = ap.parse_args(argv)
    if a.fast and a.event:
        ap.error("--fast is for local runs")
    if a.audit:
        print(AUDIT.get(a.audit, "")); return 0
    if a.list:
        for g, cs in GROUPS.items():
            for c in cs:
                print(f"{g:8} {c[0]:6} {c[1]}{'   (' + c[2] + ')' if c[2:] else ''}")
        return 0
    unknown = [g for g in a.groups if g not in GROUPS]
    if unknown:
        ap.error(f"unknown group: {' '.join(unknown)} (one of {' '.join(GROUPS)})")
    groups = a.groups or [g for g, cs in GROUPS.items() if a.reports or any(c[0] == "block" for c in cs)]
    if not a.groups and subprocess.run(["dune", "build"], cwd=REPO).returncode:
        print("pr-check: dune build failed"); return 1
    base = a.base or subprocess.run(["git", "merge-base", "origin/main", "HEAD"], cwd=REPO, capture_output=True,
                                    text=True).stdout.strip() or "origin/main"
    bad, rep = run(groups, a.event, base, fast=a.fast)
    lines = [f"- FAILED: `{c}`" for c in bad] + [f"- reported, does not block: `{c}`" for c in rep]
    print("\n".join(lines) if lines else f"pr-check: {' '.join(groups)}: all passed" + (f"; left to CI: {', '.join(FAST)}" if a.fast else ""))
    if lines and os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            f.write("\n".join(lines) + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
