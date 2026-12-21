#!/usr/bin/env python3
"""Regression tests for scripts/entry-docs.py (docs/entry/README.md)."""
import contextlib, importlib.util, io, os, subprocess, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("entry_docs", os.path.join(HERE, "entry-docs.py"))
ed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ed)

DOC = """# Title

intro
<!-- BEGIN entry lst -->
- stale
<!-- END entry lst -->

tail
"""


class Repo:
    def __init__(self, tmp):
        self.root = tmp
        os.makedirs(os.path.join(tmp, "docs/entry"))
        for d in ed.DOCS:
            self.write(d, "# empty\n")
        self.write("docs/results.md", DOC)
        self.write("README.md", "# hand-written\n")

    def write(self, rel, text):
        p = os.path.join(self.root, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w", encoding="utf-8") as f:
            f.write(text)

    def read(self, rel):
        with open(os.path.join(self.root, rel), encoding="utf-8") as f:
            return f.read()

    def git(self, *a):
        subprocess.run(["git", "-C", self.root, *a], check=True, capture_output=True)

    def commit(self, msg):
        self.git("add", "-A")
        self.git("-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-qm", msg)


def run(*argv):
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        return ed.main(list(argv))


class Generate(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.r = Repo(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def test_order_by_key_then_file(self):
        self.r.write("docs/entry/b.md", "comment\n<!-- entry lst 200 -->\n- b200\n\n<!-- entry lst 100 -->\n- b100\n")
        self.r.write("docs/entry/a.md", "<!-- entry lst 200 -->\n- a200\n  continued\n\n\n")
        self.assertEqual(ed.generate(self.r.root), ["docs/results.md"])
        self.assertEqual(self.r.read("docs/results.md"), DOC.replace("- stale", "- b100\n- a200\n  continued\n- b200"))
        self.assertEqual(ed.generate(self.r.root, check=True), [])

    def test_leading_blank_lines_kept(self):
        self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- one\n<!-- entry lst 2 -->\n\n- two\n")
        ed.generate(self.r.root)
        self.assertIn("- one\n\n- two\n<!-- END", self.r.read("docs/results.md"))

    def test_check_does_not_write(self):
        self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- new\n")
        self.assertEqual(ed.generate(self.r.root, check=True), ["docs/results.md"])
        self.assertEqual(self.r.read("docs/results.md"), DOC)
        self.assertEqual(run("--root", self.r.root, "generate", "--check"), 1)

    def test_errors(self):
        cases = [
            ("<!-- entry lst 1 -->\n- x\n<!-- entry other 1 -->\n- y\n", "no entry document"),
            ("<!-- entry lst x -->\n- x\n", "malformed"),
            ("<!-- entry lst 1 -->\n\n\n<!-- entry lst 2 -->\n- y\n", "empty block"),
        ]
        for text, what in cases:
            with self.subTest(what=what):
                self.r.write("docs/entry/a.md", text)
                with self.assertRaises(ed.Error) as cm:
                    ed.generate(self.r.root)
                self.assertIn(what, str(cm.exception))
                self.assertEqual(self.r.read("docs/results.md"), DOC)

    def test_placeholders_filled_from_the_registry(self):
        old = ed.values
        ed.values = lambda root: {"ar.evidence": "34", "ar.claims": "27"}
        try:
            self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- {{ar.evidence}} 条证据、{{ar.claims}} 条主张\n")
            ed.generate(self.r.root)
            self.assertIn("- 34 条证据、27 条主张\n", self.r.read("docs/results.md"))
            self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- {{ar.nothing}}\n")
            with self.assertRaises(ed.Error):
                ed.generate(self.r.root)
        finally:
            ed.values = old

    def test_no_placeholder_needs_no_registry(self):
        self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- 3 items, {not a placeholder}\n")
        ed.generate(self.r.root)          # the temporary tree has no registry to compute from
        self.assertIn("- 3 items, {not a placeholder}\n", self.r.read("docs/results.md"))

    def test_region_without_fragments(self):
        self.r.write("docs/entry/a.md", "nothing here\n")
        with self.assertRaises(ed.Error):
            ed.generate(self.r.root)

    def test_bad_markers_in_document(self):
        self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- x\n")
        for bad in (DOC.replace("<!-- END entry lst -->\n", ""),
                    DOC.replace("END entry lst", "END entry other"),
                    DOC + "<!-- BEGIN entry lst -->\n<!-- END entry lst -->\n"):
            with self.subTest(bad=bad):
                self.r.write("docs/results.md", bad)
                with self.assertRaises(ed.Error):
                    ed.generate(self.r.root)


class Readme(unittest.TestCase):
    """README.md is written by hand: no generated region, bounded length."""
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.r = Repo(self.tmp.name)
        self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- one\n")

    def tearDown(self):
        self.tmp.cleanup()

    def test_hand_written_readme_passes(self):
        self.assertEqual(ed.generate(self.r.root), ["docs/results.md"])
        self.assertEqual(self.r.read("README.md"), "# hand-written\n")

    def test_region_in_readme_fails(self):
        self.r.write("README.md", DOC)
        with self.assertRaises(ed.Error):
            ed.generate(self.r.root)
        self.assertEqual(self.r.read("docs/results.md"), DOC)   # nothing written

    def test_long_readme_fails(self):
        self.r.write("README.md", "字" * (ed.README_MAX + 1))
        with self.assertRaises(ed.Error):
            ed.generate(self.r.root, check=True)
        self.r.write("README.md", "字" * ed.README_MAX)
        ed.generate(self.r.root, check=True)


class PullRequest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.r = Repo(self.tmp.name)
        self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- one\n")
        ed.generate(self.r.root)
        self.r.git("init", "-q", "-b", "main")
        self.r.git("config", "user.name", "t")              # CI runners have no identity
        self.r.git("config", "user.email", "t@example.invalid")
        self.r.commit("base")

    def tearDown(self):
        self.tmp.cleanup()

    def test_fragment_edit_passes(self):
        self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- one, edited\n")
        self.r.write("docs/results.md", self.r.read("docs/results.md").replace("tail", "tail, edited outside"))
        self.r.commit("pr")
        self.assertEqual(ed.check_pr(self.r.root, "main"), [])

    def test_hand_edit_fails_and_reset_restores(self):
        base = self.r.read("docs/results.md")
        self.r.git("checkout", "-qb", "pr")
        self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- one, edited\n")
        ed.generate(self.r.root)                       # the generated text committed by mistake
        self.r.write("docs/results.md", self.r.read("docs/results.md").replace("tail", "tail, edited outside"))
        self.r.commit("pr")
        self.assertEqual(ed.check_pr(self.r.root, "main"), ["docs/results.md: region lst"])
        self.assertEqual(run("--root", self.r.root, "check-pr", "--base", "main"), 1)
        self.assertEqual(ed.reset(self.r.root, "main"), ["docs/results.md"])
        self.assertEqual(self.r.read("docs/results.md"), base.replace("tail", "tail, edited outside"))
        self.assertEqual(ed.check_pr(self.r.root, "main"), [])

    def test_new_region_is_not_a_hand_edit(self):
        self.r.write("docs/theorems.md", "<!-- BEGIN entry thm -->\n## 1.\n<!-- END entry thm -->\n")
        self.r.write("docs/entry/a.md", "<!-- entry lst 1 -->\n- one\n<!-- entry thm 1 -->\n## 1.\n")
        self.r.commit("new region")
        self.assertEqual(ed.check_pr(self.r.root, "HEAD~1"), [])

    def test_base_after_main_regenerated(self):
        # main merged another line's fragment and regenerated; the PR branched before.
        self.r.git("checkout", "-qb", "pr")
        self.r.write("docs/entry/b.md", "<!-- entry lst 2 -->\n- two\n")
        self.r.commit("pr: line b")
        self.r.git("checkout", "-q", "main")
        self.r.write("docs/entry/c.md", "<!-- entry lst 3 -->\n- three\n")
        self.r.commit("line c")
        ed.generate(self.r.root)
        self.r.commit("regenerate")
        self.r.git("merge", "-q", "--no-edit", "pr")  # no conflict: different files
        self.assertEqual(ed.check_pr(self.r.root, "HEAD^1"), [])
        ed.generate(self.r.root)
        self.assertIn("- one\n- two\n- three\n", self.r.read("docs/results.md"))


    def test_committed_derived_region_fails_and_reset_restores(self):
        b, e = ed.AR_EVIDENCE
        self.r.write("docs/ar-iii.md", f"# AR-III\n\n3 条证据\n{b}\nold table\n{e}\n")
        self.r.commit("report")
        self.r.git("checkout", "-qb", "pr")
        self.r.write("docs/ar-iii.md", f"# AR-III, edited\n\n3 条证据\n{b}\nnew table\n{e}\n")
        self.r.commit("pr")
        self.assertEqual(ed.check_pr(self.r.root, "main"), ["docs/ar-iii.md: derived region ar-evidence"])
        self.assertEqual(ed.reset(self.r.root, "main"), ["docs/ar-iii.md"])
        self.assertEqual(self.r.read("docs/ar-iii.md"), f"# AR-III, edited\n\n3 条证据\n{b}\nold table\n{e}\n")
        self.assertEqual(ed.check_pr(self.r.root, "main"), [])


class Repository(unittest.TestCase):
    def test_entry_documents_parse(self):
        ed.generate(ed.ROOT, check=True)   # raises on malformed fragments or regions

    def test_entry_fragments_name_ar_counts_as_placeholders(self):
        with open(os.path.join(ed.ROOT, ed.FRAG_DIR, "ar.md"), encoding="utf-8") as f:
            t = f.read()
        self.assertIn("{{ar.evidence}} 条证据", t)
        self.assertEqual(set(ed.PLACEHOLDER.findall(t)) - set(ed.values(ed.ROOT)), set())


if __name__ == "__main__":
    unittest.main()
