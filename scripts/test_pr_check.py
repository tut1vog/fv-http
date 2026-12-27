#!/usr/bin/env python3
"""Tests of scripts/pr-check.py, and of what ci.yml leaves to it."""
import contextlib, importlib.util, io, os, re, shutil, subprocess, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("pr_check", os.path.join(HERE, "pr-check.py"))
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)
REPORT = {"records", "collect"}                    # the groups with report commands only
EVENTS = ("", "pull_request", "push", "landing") + P.FULL_EVENTS


def run(groups, event, failing=(), changed=None, **kw):
    """P.run with every command replaced by a stub, and this set of changed files."""
    seen = []
    def call(c, e):
        seen.append(c + (" #skip-" + e["AUDIT_SKIP"] if e.get("AUDIT_SKIP") else ""))
        return int(any(f in c for f in failing))
    old = P.changed_files
    P.changed_files = lambda *a: changed
    try:
        with contextlib.redirect_stdout(io.StringIO()) as out:
            bad, rep = P.run(groups, event, "BASE", env={}, call=call, **kw)
    finally:
        P.changed_files = old
    return bad, rep, seen, out.getvalue()


class Tests(unittest.TestCase):
    def test_hf_experiment_changes_run_interop(self):
        command = "scripts/check-hf-viii.sh"
        for path in ("experiments/hf-viii/streams/proxy.py", "theories/HFTrailerRelay.v"):
            bad, _, seen, _ = run(["lines-2"], "pull_request", [command], changed={path})
            self.assertEqual(seen.count(command), 1)
            self.assertTrue(bad)

    def test_a_failure_never_stops_the_others(self):
        for g, cs in P.GROUPS.items():
            for level, cmd, *when in cs:
                for ev in EVENTS:
                    if when == ["base"] and ev in P.FULL_EVENTS:
                        continue
                    bad, rep, seen, _ = run([g], ev, [cmd.replace("{base}", "BASE").replace("{since}", "")])
                    self.assertTrue(bad if level == "block" or ev else rep, (cmd, ev))
                    around = len(P.plan(P.BEFORE, ev)) + len(P.plan(P.AFTER, ev)) if g in P.GENERATED else 0
                    self.assertEqual(len(seen), len(P.plan(g, ev)) + around)

    def test_reports_do_not_fail_a_local_run(self):
        self.assertEqual(tuple(map(len, run(["records"], "", ["check-readme-theorems"])[:2])), (0, 1))

    def test_freezes_and_axioms_block(self):
        block = " ".join(c[1] for cs in P.GROUPS.values() for c in cs if c[0] == "block")
        for x in ["check-axioms.py", "check-assumptions.sh", "check-vacuous.py", "check-ev.py --frozen", "check-eval.py",
                  "check-profile-v1.py", "check-profile-v2.py", "check-legacy.sh", "check-e2e.sh", "pes-audit.sh",
                  "check-impl-closure.py"] + [f"check-{l}.sh" for l in "sd da es pf p3 mt inv il ip ps iv".split()]:
            self.assertIn(x, block)
        for g, cs in P.GROUPS.items():
            self.assertTrue(g in REPORT or any(c[0] == "block" for c in cs), g)

    def test_generated_text_is_made_first_and_taken_back(self):
        for failing in ([], ["ar-check"]):
            seen = run(["corpus", "self-tests", "records"], "", failing)[2]
            i = [k for k, c in enumerate(seen) if "entry-docs.py generate" in c]
            self.assertEqual(len(i), 1)
            self.assertIn("check-pr --base BASE", seen[i[0] - 1])
            self.assertIn("test_", seen[i[0] + 1])
            self.assertIn("entry-docs.py reset --base BASE", seen[-1])
        self.assertFalse([c for c in run(["records"], "schedule")[2] if "--base" in c])     # nothing to compare with
        seen = " ".join(run(["records"], "landing")[2])                 # the commit has the generated text
        self.assertIn("ar-final.py compat --base BASE", seen)
        self.assertNotIn("check-pr", seen)
        self.assertNotIn("reset", seen)
        self.assertFalse([c for c in run(["corpus"], "")[2] if "entry-docs" in c])

    def test_self_tests_follow_the_changed_files(self):
        def tests(changed, **kw):
            return {os.path.basename(c.split()[1]) for c in run(["self-tests"], "", changed=changed, **kw)[2] if "/test_" in c}
        self.assertEqual(tests({"theories/Bytes.v"}), set())
        self.assertIn("test_ar_final.py", tests({"registry/assets.json"}))
        self.assertIn("test_vstplan.py", tests({"scripts/vst/vstplan.py"}))
        every = {os.path.basename(c[1].split()[1]) for c in P.GROUPS["self-tests"]}
        self.assertEqual(tests(None), every)                            # unknown changes
        self.assertEqual(tests({"theories/Bytes.v"}, full=True), every)

    def test_audits_skip_only_unchanged_inputs(self):
        groups = [g for g, cs in P.GROUPS.items() if any(c[1] in P.AUDIT for c in cs)]
        old = P.unchanged
        try:
            P.unchanged = lambda *a: True
            seen = run(groups, "")[2]
            self.assertIn("scripts/pes-audit.sh #skip-pes", seen)       # the rest of the script runs
            self.assertFalse([c for c in seen if c.endswith("check-vacuous.py") or "ar-collect" in c])
            for kw in ({"event": "schedule"}, {"event": "", "full": True}):
                seen = run(groups, **kw)[2]                             # nothing skipped, nothing reused
                self.assertLessEqual(set(P.AUDIT), set(seen))
            P.unchanged = lambda *a: False
            seen = run(groups, "")[2]
            self.assertIn("scripts/pes-audit.sh", seen)
            self.assertTrue([c for c in seen if c.startswith("python3 scripts/audit-cache.py run vacuous ") and c.endswith("-- python3 scripts/check-vacuous.py")])
        finally:
            P.unchanged = old

    def test_on_github_only_against_a_verified_commit(self):
        """Without one, and in a full run, nothing is left out; with one, only tests, audits and LINES."""
        def cmds(event, changed, verified=""):
            return {re.sub(" --since GOOD| #skip-pes", "", c) for c in run(list(P.GROUPS), event, changed=changed, verified=verified)[2]}
        audits = set(P.AUDIT) - {"scripts/pes-audit.sh"}
        old = P.unchanged
        try:
            for same in (True, False):
                P.unchanged = lambda *a: same
                for ev in ("pull_request", "push", "landing"):
                    every = cmds(ev, {"docs/td-v1.md"})                     # no verified commit
                    left = every - cmds(ev, {"docs/td-v1.md"}, "GOOD")
                    self.assertEqual({c for c in left if "/test_" not in c}, P.LINES | (audits if same else set()))
                    self.assertTrue([c for c in left if "/test_check_td_sigma" in c])
                    self.assertFalse(every - cmds(ev, {"scripts/pr-check.py"}, "GOOD") - audits)
                    self.assertFalse((every - cmds(ev, {"flake.lock"}, "GOOD")) & P.LINES)
                    self.assertIn("python3 scripts/check-axioms.py --since GOOD",
                                  run(["axioms"], ev, changed={"docs/td-v1.md"}, verified="GOOD")[2])
                    if not same:
                        self.assertEqual(every, cmds(ev, None, "GOOD"))  # unknown changes
                for ev in P.FULL_EVENTS:
                    self.assertEqual(cmds(ev, {"docs/td-v1.md"}), cmds(ev, {"docs/td-v1.md"}, "GOOD"))
        finally:
            P.unchanged = old

    def test_lines_exist(self):
        self.assertLessEqual(P.LINES, {c[1] for g in ("lines-1", "lines-2", "ref") for c in P.GROUPS[g]})
        self.assertNotIn("scripts/check-legacy.sh", P.LINES)            # reads every theory

    def test_a_scope_that_does_not_exist(self):
        names = set(P.load("ci_scope", "ci-scope.py").NAMES) | {"base", "branch"}
        self.assertLessEqual({w for cs in P.GROUPS.values() for c in cs for w in c[2:]}, names)

    def test_audit_names(self):
        ac = P.load("audit_cache", "audit-cache.py")
        for cmd, name in P.AUDIT.items():
            self.assertEqual(ac.name_of(cmd), name)
            self.assertIn(cmd, [c[1] for cs in P.GROUPS.values() for c in cs])

    def test_unchanged(self):
        with tempfile.TemporaryDirectory() as root:
            for f in ("theories/A.v", "scripts/check-x.py", "docs/a.md"):
                os.makedirs(os.path.dirname(os.path.join(root, f)), exist_ok=True)
                open(os.path.join(root, f), "w").close()
            class Fake:
                Uncertain = ValueError
                manifest = staticmethod(lambda a, r: ["audit x", "file\tscripts/check-x.py\t0", "vo\t_build/default/theories/A.vo\t0"])
            old, P.load = P.load, lambda *a: Fake
            try:
                self.assertTrue(P.unchanged("x", {"docs/a.md"}, root))
                self.assertTrue(P.unchanged("x", set(), root))
                self.assertFalse(P.unchanged("x", {"theories/A.v"}, root))
                self.assertFalse(P.unchanged("x", {"scripts/check-x.py"}, root))
                self.assertFalse(P.unchanged("x", {"theories/Gone.v"}, root))       # deleted
                self.assertFalse(P.unchanged("x", None, root))
                def uncertain(a, r):
                    raise ValueError("no .vo")
                Fake.manifest = staticmethod(uncertain)
                self.assertFalse(P.unchanged("x", {"docs/a.md"}, root))
            finally:
                P.load = old

    def test_changed_files_include_the_working_tree(self):
        with tempfile.TemporaryDirectory() as root:
            def git(*a):
                subprocess.run(["git", "-C", root, "-c", "user.name=t", "-c", "user.email=t@t", *a], check=True, capture_output=True)
            git("init", "-q")
            for f in ("a", "b", "c"):
                open(os.path.join(root, f), "w").close()
            git("add", "."); git("commit", "-qm", "0")
            subprocess.run("echo x > a", shell=True, cwd=root, check=True); git("commit", "-qam", "1")
            subprocess.run("echo x > b; rm c; touch new", shell=True, cwd=root, check=True)
            self.assertEqual(P.changed_files(root, "HEAD~1"), {"a", "b", "c", "new"})
            self.assertIsNone(P.changed_files(root, "nosuch"))

    def test_known_commands(self):
        """A change of GROUPS alone is told from every other change of the script."""
        base = 'import os\nGROUPS = {"a": [("block", "one"), ("block", "two", "ar_tests")]}\nLINES = {"one"}\n'
        with tempfile.TemporaryDirectory() as root:
            def git(*a):
                subprocess.run(["git", "-C", root, "-c", "user.name=t", "-c", "user.email=t@t", *a], check=True, capture_output=True)
            def now(text):
                with open(os.path.join(root, P.ME), "w") as f:
                    f.write(text)
                return P.known_commands(root, "HEAD")
            os.makedirs(os.path.join(root, "scripts"))
            git("init", "-q")
            now(base)
            git("add", "."); git("commit", "-qm", "0")
            old = {("block", "one"), ("block", "two", "ar_tests")}
            self.assertEqual(now(base), old)
            self.assertEqual(now(base.replace('"a": [', '"a": [("report", "new"),  # why\n')), old)
            for text in (base.replace('LINES = {"one"}', "LINES = set()"), base + "GROUPS = {}\n", base.replace("GROUPS", "GROUP"), "(", base + "x = 1\n",
                         base.replace('"one")', '"on" + str(1))')):
                self.assertIsNone(now(text), text)
            now(base)
            self.assertIsNone(P.known_commands(root, "nosuch"))
            with open(os.path.join(P.REPO, P.ME), encoding="utf-8") as f:
                here = f.read()
            now(here)
            git("commit", "-qam", "this script")
            self.assertEqual(now(here.replace("GROUPS = {", "GROUPS = {  # x")), {tuple(c) for cs in P.GROUPS.values() for c in cs})

    def test_a_new_command_runs_and_wakes_no_other(self):
        new = {"python3 scripts/test_check_td_sigma.py", "scripts/check-sd.sh", "python3 scripts/check-vacuous.py"}
        old_known, old_unchanged = P.known_commands, P.unchanged
        P.unchanged = lambda *a: True
        try:
            def cmds(known, changed):
                P.known_commands = lambda *a: known
                return set(run(list(P.GROUPS), "landing", changed=changed, verified="GOOD")[2])
            every = {tuple(c) for cs in P.GROUPS.values() for c in cs}
            quiet = cmds(None, {"docs/td-v1.md"})
            self.assertFalse(new & quiet)
            both = {"docs/td-v1.md", P.ME}
            self.assertEqual(cmds(every, both), quiet)
            self.assertEqual(cmds({c for c in every if c[1] not in new}, both), quiet | new)
            self.assertGreater(len(cmds(None, both)), len(quiet) + 10)      # any other change of the script: every test
        finally:
            P.known_commands, P.unchanged = old_known, old_unchanged

    def test_side_by_side(self):
        """The real runner: every result is reported, the output of a failure is shown."""
        old = P.GROUPS["self-tests"]
        P.GROUPS["self-tests"] = [("block", "echo good"), ("block", "echo why; false"), ("report", "exit 3")]
        before, after, P.BEFORE, P.AFTER = P.BEFORE, P.AFTER, [], []
        try:
            with contextlib.redirect_stdout(io.StringIO()) as out:
                bad, rep = P.run(["self-tests"], "", "HEAD", full=True)
        finally:
            P.GROUPS["self-tests"], P.BEFORE, P.AFTER = old, before, after
        self.assertEqual((bad, rep), (["echo why; false"], ["exit 3"]))
        self.assertIn("why\n", out.getvalue())

    def test_commands_exist(self):
        for cs in P.GROUPS.values():
            for c in cs:
                for f in re.findall(r"\S+\.(?:py|sh)\b", c[1]):
                    self.assertTrue(os.path.isfile(os.path.join(P.REPO, f)), f)

    def test_ci(self):
        """checks.yml runs every group.  ci.yml calls it for a pull request that is ready, a full run and a push that
        no landing made; land.yml for the commit it then pushes, and only pushes when it passed."""
        def jobs(name):
            with open(os.path.join(P.REPO, ".github/workflows", name)) as f:
                s = f.read()
            return dict(zip(*[iter(re.split(r"^  ([\w-]+):\n", s[s.index("\njobs:\n"):], flags=re.M)[1:])] * 2))
        groups = []
        for name, body in jobs("checks.yml").items():
            self.assertIsNone(re.search(r"^    (if|continue-on-error):", body, re.M), name)
            self.assertIn("ref: ${{ inputs.ref }}", body)
            m = re.search(r"^        group: \[(.*)\]", body, re.M)
            groups += m.group(1).replace(",", " ").split() if m else re.findall(r"scripts/pr-check\.py ([a-z0-9-]+) ", body)
        self.assertEqual(sorted(groups), sorted(P.GROUPS))

        with open(os.path.join(P.REPO, ".github/workflows/ci.yml")) as f:
            on = re.search(r"^  pull_request:\n((?:    .*\n)+)", f.read(), re.M).group(1)
        self.assertNotIn("branches", on)            # a pull request stacked on another one is checked too
        ci = jobs("ci.yml")
        self.assertEqual(re.findall(r"scripts/pr-check\.py (\S+)", ci["fast"]), ["static"])
        self.assertIn("uses: ./.github/workflows/checks.yml", ci["checks"])
        self.assertIn("!inputs.before && (github.event_name != 'pull_request' || !github.event.pull_request.draft)\n", ci["checks"])
        for name in ("vst-plan", "scope"):
            self.assertIn("    if: github.event_name != 'pull_request'\n", ci[name])

        land = jobs("land.yml")
        self.assertIn("ref: ${{ needs.candidate.outputs.sha }}", land["checks"])
        self.assertIn("needs: [candidate, checks]\n    if: ${{ !inputs.dry-run }}\n", land["land"])
        self.assertIn('git push origin "$SHA:refs/heads/main"', land["land"])
        self.assertIn("SHA: ${{ needs.candidate.outputs.sha }}", land["land"])


if __name__ == "__main__":
    unittest.main()
