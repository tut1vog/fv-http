#!/usr/bin/env python3
"""Tests of scripts/pr-check.py, and that ci.yml runs its groups."""
import contextlib, importlib.util, io, os, re, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("pr_check", os.path.join(HERE, "pr-check.py"))
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)
BLOCK = [g for g in P.GROUPS if g != "records"]


def run(groups, event, failing=(), env=None):
    seen = []
    def call(c):
        seen.append(c)
        return int(any(f in c for f in failing))
    with contextlib.redirect_stdout(io.StringIO()) as out:
        bad, rep = P.run(groups, event, "origin/main", env=env or {}, call=call)
    return bad, rep, seen, out.getvalue()


class Tests(unittest.TestCase):
    def test_every_blocking_failure_blocks_in_every_event(self):
        for g in BLOCK:
            for level, cmd, *when in P.GROUPS[g]:
                self.assertEqual(level, "block", cmd)
                for ev in ("", "pull_request", "schedule") + (() if when else ("push",)):
                    bad, rep, seen, _ = run([g], ev, [cmd.replace("{base}", "origin/main")])
                    self.assertTrue(bad, (cmd, ev))
                    self.assertEqual(len(seen), len(P.plan(g, ev)))         # the others still run

    def test_reports_block_only_full_runs(self):
        for ev, blocks in (("pull_request", False), ("push", False), ("schedule", True), ("release", True), ("workflow_dispatch", True)):
            bad, rep, _, out = run(["records"], ev, ["check-readme-theorems"])
            self.assertEqual((len(bad), len(rep)), (1, 0) if blocks else (0, 1), ev)
            self.assertIn("::error::" if blocks else "::warning ", out)

    def test_freezes_and_axioms_block(self):
        block = " ".join(c[1] for g in BLOCK for c in P.GROUPS[g])
        for x in ["check-axioms.py", "check-assumptions.sh", "check-vacuous.py", "check-ev.py --frozen", "check-eval.py",
                  "check-profile-v1.py", "check-profile-v2.py", "check-legacy.sh", "check-e2e.sh", "pes-audit.sh",
                  "check-impl-closure.py"] + [f"check-{l}.sh" for l in "sd da es pf p3 mt inv il ip ps iv".split()]:
            self.assertIn(x, block)

    def test_when(self):
        self.assertNotIn("scripts/check-e2e.sh", run(["lines-2"], "push")[2])
        self.assertIn("scripts/check-e2e.sh", run(["lines-2"], "pull_request")[2])
        self.assertIn("scripts/check-e2e.sh", run(["lines-2"], "schedule")[2])
        self.assertNotIn("python3 scripts/entry-docs.py generate", run(["records"], "")[2])

    def test_ledger(self):
        env = {"AUDIT_LEDGER": ".l", "AUDIT_MODE": "reuse", "AUDIT_RECORD": "true"}
        self.assertEqual([P.audit_cache().name_of(c) for c in ("python3 scripts/check-vacuous.py", "python3 scripts/ar-collect.py --check", "scripts/pes-audit.sh")],
                         [P.AUDIT[g] for g in ("vacuous", "records", "lines-2")])
        self.assertIn("python3 scripts/audit-cache.py run vacuous --ledger .l --mode reuse --record -- python3 scripts/check-vacuous.py",
                      run(["vacuous"], "push", env=env)[2])
        self.assertIn("python3 scripts/audit-cache.py run vacuous --ledger .l --pr-ledger .p --mode reuse --record -- python3 scripts/check-vacuous.py",
                      run(["vacuous"], "pull_request", env=dict(env, AUDIT_PR_LEDGER=".p"))[2])
        self.assertIn("scripts/pes-audit.sh", run(["lines-2"], "push", env=env)[2])
        self.assertIn("python3 scripts/check-vacuous.py", run(["vacuous"], "")[2])

    def test_fast(self):
        self.assertLessEqual(set(P.FAST), {c[1] for g in BLOCK for c in P.GROUPS[g]})
        seen = []
        with contextlib.redirect_stdout(io.StringIO()):
            P.run(BLOCK, "", "origin/main", env={}, call=lambda c: seen.append(c) or 0, fast=True)
        self.assertEqual(len(seen), sum(len(P.plan(g, "")) for g in BLOCK) - 1)
        self.assertNotIn("scripts/pes-audit.sh", seen)
        self.assertIn("python3 scripts/check-vacuous.py --text-only", seen)
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            P.main(["axioms", "--event", "pull_request", "--fast"])          # never in CI

    def test_commands_exist(self):
        for cs in P.GROUPS.values():
            for c in cs:
                for f in re.findall(r"\S+\.(?:py|sh)\b", c[1]):
                    self.assertTrue(os.path.isfile(os.path.join(P.REPO, f)), f)

    def test_ci_runs_every_group(self):
        with open(os.path.join(P.REPO, ".github/workflows/ci.yml")) as f:
            s = f.read()
        matrix = re.search(r"^        group: \[(.*)\]", s, re.M).group(1).split(", ")
        single = re.findall(r"run: python3 scripts/pr-check\.py ([a-z0-9-]+) ", s)
        self.assertEqual(sorted(matrix + single), sorted(P.GROUPS))


if __name__ == "__main__":
    unittest.main()
