#!/usr/bin/env python3
"""Tests of scripts/pr-check.py, and of what ci.yml leaves to it."""
import contextlib, importlib.util, io, os, re, shutil, subprocess, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("pr_check", os.path.join(HERE, "pr-check.py"))
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)
REPORT = {"records"}                    # the groups with report commands only
FULL_EVENTS = ("schedule", "workflow_dispatch", "release")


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
    def test_a_failure_never_stops_the_others(self):
        for g, cs in P.GROUPS.items():
            for level, cmd, *when in cs:
                for ev in ("",) + FULL_EVENTS:
                    if when == ["local"] and ev:
                        continue
                    bad, rep, seen, _ = run([g], ev, [cmd.replace("{base}", "BASE")])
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

    def test_record(self):
        """A pass counts for exactly the content and the main it was made on."""
        with tempfile.TemporaryDirectory() as root:
            def git(*a):
                return subprocess.run(["git", "-C", root, *a], check=True, capture_output=True, text=True).stdout.strip()
            git("init", "-q", "-b", "x"); git("config", "user.name", "t"); git("config", "user.email", "t@t")
            def commit(name):
                open(os.path.join(root, name), "w").close()
                git("add", name); git("commit", "-qm", name)
                return git("rev-parse", "HEAD")
            main = commit("a")
            commit("b")
            self.assertIn("records no pass", P.verify("HEAD", root))
            self.assertTrue(P.record(main, root))
            self.assertIsNone(P.verify("HEAD", root))
            passed, line = git("rev-parse", "HEAD"), git("log", "-1", "--format=%B").splitlines()[-1]
            commit("c")
            self.assertIn("records no pass", P.verify("HEAD", root))
            git("commit", "-q", "--allow-empty", "-m", line)            # an old record on new content
            self.assertIn("content changed", P.verify("HEAD", root))
            git("checkout", "-q", "--orphan", "other"); other = commit("d")
            git("checkout", "-q", "x")
            git("commit", "-q", "--allow-empty", "-m", P.RECORD.format(tree=git("rev-parse", "HEAD^{tree}"), main=other))
            self.assertIn("not part of the branch", P.verify("HEAD", root))
            self.assertIn("no such commit", P.verify("nosuch", root))

            # the hook: main needs a record, another branch does not; a deletion or a tag is not checked
            os.makedirs(os.path.join(root, "scripts"))
            shutil.copy(os.path.join(HERE, "pr-check.py"), os.path.join(root, "scripts"))
            def hook(sha, ref="refs/heads/main"):
                return subprocess.run([os.path.join(HERE, "hooks/pre-push"), "origin", "url"], cwd=root, capture_output=True,
                                      text=True, input=f"refs/heads/x {sha} {ref} {'0' * 40}\n").returncode
            self.assertEqual([hook(passed), hook(main), hook("0" * 40), hook(main, "refs/tags/v"), hook(main, "refs/heads/x")],
                             [0, 1, 0, 0, 0])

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
        """The full runs run every group.  A pull request runs one job: the group static and the record."""
        with open(os.path.join(P.REPO, ".github/workflows/ci.yml")) as f:
            s = f.read()
        jobs = dict(zip(*[iter(re.split(r"^  ([\w-]+):\n", s[s.index("\njobs:\n"):], flags=re.M)[1:])] * 2))
        fast = jobs.pop("fast")
        self.assertIn("    if: github.event_name == 'pull_request'\n", fast)
        self.assertEqual(re.findall(r"scripts/pr-check\.py (static|--\S+)", fast), ["static", "--verify"])
        groups = []
        for name, body in jobs.items():
            if re.search(r"^    needs:", body, re.M) is None:               # the others need one of these
                self.assertIn("    if: github.event_name != 'pull_request'", body, name)
            if "scripts/pr-check.py" not in re.sub(r"^\s*#.*", "", body, flags=re.M):
                continue
            self.assertIn("    if: github.event_name != 'pull_request' && github.event_name != 'push'\n", body, name)
            m = re.search(r"^        group: \[(.*)\]", body, re.M)
            groups += m.group(1).split(", ") if m else re.findall(r"scripts/pr-check\.py ([a-z0-9-]+) ", body)
        self.assertEqual(sorted(groups), sorted(P.GROUPS))


if __name__ == "__main__":
    unittest.main()
