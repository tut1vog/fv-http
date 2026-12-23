#!/usr/bin/env python3
"""Tests of scripts/land.py, on a small repository."""
import contextlib, importlib.util, io, os, shutil, subprocess, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("land", os.path.join(HERE, "land.py"))
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)


class Tests(unittest.TestCase):
    def setUp(self):
        self.root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.root)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "t")
        self.git("config", "user.email", "t@t")
        self.main = self.commit("a", "1\n")

    def git(self, *a):
        return subprocess.run(["git", "-C", self.root, *a], check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, name, text):
        p = os.path.join(self.root, name)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w") as f:
            f.write(text)
        self.git("add", name)
        self.git("commit", "-qm", name)
        return self.git("rev-parse", "HEAD")

    def pr(self, n, name, text, **kw):
        """A pull request that changes one file, from the first commit of main."""
        self.git("checkout", "-q", "-b", f"b{n}", self.main)
        sha = self.commit(name, text)
        self.git("checkout", "-q", "main")
        repo = {"full_name": "o/r"}
        return {"number": n, "title": f"T{n}", "state": "open", "draft": False, "base": {"ref": "main", "repo": repo},
                "head": {"sha": sha, "repo": repo}, **kw}

    def land(self, *prs, documents=lambda base: None):
        with contextlib.redirect_stdout(io.StringIO()):
            return L.candidate(self.root, prs, documents)

    def refused(self, why, *prs, **kw):
        at = self.git("rev-parse", "main")
        with self.assertRaisesRegex(L.Refused, why):
            self.land(*prs, **kw)
        self.assertEqual(self.git("status", "--porcelain"), "")
        self.git("reset", "-q", "--hard", at)

    def test_several_on_a_main_that_moved(self):
        x, y = self.pr(1, "x", "x\n"), self.pr(2, "y", "y\n")
        moved = self.commit("a", "2\n")
        base, sha = self.land(x, y)
        self.assertEqual(base, moved)
        self.assertEqual(self.git("ls-tree", "--name-only", sha).split(), ["a", "x", "y"])
        self.assertEqual(self.git("show", f"{sha}:a"), "2")
        for c in (base, x["head"]["sha"], y["head"]["sha"]):            # GitHub marks both merged
            self.git("merge-base", "--is-ancestor", c, sha)
        self.assertEqual(self.git("log", "--first-parent", "--format=%s", f"{base}..{sha}").split("\n"), ["T2 (#2)", "T1 (#1)"])

    def test_generated_text_is_part_of_the_commit(self):
        def documents(base):
            with open(os.path.join(self.root, "a"), "w") as f:
                f.write("generated\n")
        base, sha = self.land(self.pr(1, "x", "x\n"), documents=documents)
        self.assertEqual(self.git("show", f"{sha}:a"), "generated")
        self.assertEqual(self.git("status", "--porcelain"), "")

        def bad(base):
            raise L.Refused("check-pr failed")
        self.refused("check-pr failed", self.pr(2, "y", "y\n"), documents=bad)

    def test_a_branch_goes_on_after_it_landed(self):
        x = self.pr(1, "x", "x\n")
        self.land(x)
        self.git("checkout", "-q", "b1")
        x["head"]["sha"] = self.commit("x", "x2\n")
        self.git("checkout", "-q", "main")
        _, sha = self.land(x)
        self.assertEqual(self.git("show", f"{sha}:x"), "x2")

    def test_refused(self):
        x = self.pr(1, "x", "x\n")
        self.refused("#1: it is not open", {**x, "state": "closed"})
        self.refused("#1: it is a draft", {**x, "draft": True})
        self.refused("#1: its base is b2", {**x, "base": {**x["base"], "ref": "b2"}})
        self.refused("#1: its branch is in another", {**x, "head": {**x["head"], "repo": {"full_name": "p/r"}}})
        self.refused("#1: its branch is in another", {**x, "head": {**x["head"], "repo": None}})
        self.refused("#2: conflicts with main or the pull requests before it(.|\n)*\nx$", x, self.pr(2, "x", "other\n"))
        self.refused("may not push a change of a workflow", self.pr(3, ".github/workflows/w.yml", "w\n"))
        self.land(x)
        self.refused("nothing to land", x)

    def test_numbers(self):
        self.assertEqual(L.numbers(" 553, #554  553"), [553, 554])
        for bad in ("", "main", "553;ls", "-1"):
            self.assertRaises(L.Refused, L.numbers, bad)


if __name__ == "__main__":
    unittest.main()
