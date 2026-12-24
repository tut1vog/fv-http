#!/usr/bin/env python3
"""Tests of scripts/line_scope.py: on a small repository, and on this one."""
import importlib.util, os, re, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("line_scope", os.path.join(HERE, "line_scope.py"))
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)

FILES = {
    "scripts/check-a.sh": '# scripts/unrelated.py\n. scripts/lib.sh\nfor f in theories/AA*.v; do :; done\npython3 scripts/freeze.py --check\ngrep x docs/a-v*.md docs/entry.md\n',
    "scripts/lib.sh": "echo\n", "scripts/unrelated.py": "", "scripts/helper.py": "",
    "scripts/freeze.py": '#!/usr/bin/env python3\n"""Not unrelated.py."""\nimport helper\n"""text"""\nfrozen = root / "docs" / "a-freeze.txt"\nother = root.glob("BB*.v")\n',
    "theories/AAone.v": "From FvHttp Require Import Base.\n", "theories/AAtwo.v": "", "theories/BBone.v": "",
    "theories/Base.v": "From FvHttp Require Deep.\n", "theories/Deep.v": "", "theories/Cited.v": "", "theories/Other.v": "From FvHttp Require AAone.\n",
    "docs/a-v1.md": "see `Cited.thm`", "docs/a-freeze.txt": "", "docs/entry.md": "", "docs/b-v1.md": "Other.thm",
    "registry/x.json": "", "flake.lock": "", "Makefile": "",
}


class Small(unittest.TestCase):
    def setUp(self):
        self.t = tempfile.TemporaryDirectory()
        self.addCleanup(self.t.cleanup)
        for f, s in FILES.items():
            p = os.path.join(self.t.name, f)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, "w") as h:
                h.write(s)

    def test_each_file(self):
        hit = set(L.affected(self.t.name, "scripts/check-a.sh", set(FILES)))
        self.assertEqual(set(FILES) - hit, {
            "scripts/unrelated.py",         # only in a comment
            "theories/Other.v",             # rests on the line, not the other way round
            "docs/b-v1.md", "registry/x.json", "Makefile"})

    def test_new_and_deleted_files(self):
        for f in ("theories/Other.v", "docs/b-v1.md"):
            os.remove(os.path.join(self.t.name, f))
            self.assertTrue(L.affected(self.t.name, "scripts/check-a.sh", {f}), f)
        for f, want in (("theories/AAnew.v", True), ("implementations/x/y.c", True), ("theories/New.v", False)):
            p = os.path.join(self.t.name, f)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, "w").close()
            for c in (L.code, L.scripts, L.modules, L.inputs):
                c.cache_clear()
            self.assertEqual(bool(L.affected(self.t.name, "scripts/check-a.sh", {f})), want, f)


class Here(unittest.TestCase):
    def test_what_the_long_scripts_read(self):
        for script, files in {
            "scripts/check-sd.sh": ["theories/SDMsg.v", "theories/Bytes.v", "scripts/sd-freeze.py", "scripts/closed-lib.sh",
                                    "docs/smuggling-core-v1.md", "docs/smuggling-signature-audit.md"],
            "scripts/check-mt.sh": ["theories/MTToy.v", "scripts/mt-indep.py", "docs/mt-v1.md"],
            "scripts/check-inv.sh": ["theories/INVCore.v", "theories/ESWitness.v", "docs/inv-final.md"],
            "scripts/check-es.sh": ["theories/ESFinal.v", "docs/es-v1-freeze.txt", "docs/es-final.md"],
            "scripts/check-il.sh": ["theories/ILCompute.v", "theories/SDMsg.v", "docs/il-v1-freeze.txt"],
            "scripts/check-ps.sh": ["theories/PSH1.v", "docs/ps-v1.md"],
            "scripts/check-iv.sh": ["implementations/haproxy/tools/build-semantics.sh", "implementations/nginx/tools/build-semantics.sh",
                                    "implementations/nginx/bridge/IVNgxCallerRun.v", "implementations/nginx/units.tsv", "flake.lock"],
        }.items():
            for f in files:
                self.assertTrue(os.path.exists(os.path.join(L.REPO, f)), f)
                self.assertTrue(L.affected(L.REPO, script, {f}), (script, f))

    def test_no_script_picks_from_every_theory(self):
        """A pattern theories/*.v is not followed, so a script in LINES that lists every
        theory and then picks some would read files nobody sees.  Use ES*.v, or review it here."""
        spec = importlib.util.spec_from_file_location("pr_check", os.path.join(HERE, "pr-check.py"))
        P = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(P)
        reviewed = {
            "scripts/check-axioms.py",      # --covers: names the scripts list, whose modules they Require
            "scripts/mt-indep.py",          # the names of the modules only, to tell them from the standard library's
            "scripts/check-iv-layers.py",   # names of modules to paths; it reads what its own files Require
        }
        every = re.compile(r"""theories["']?\)?\s*/?\s*(?:\.r?glob\(["']|["']?/)(?:\*\*/)?\*\.v|os\.listdir\([^)]*theories|os\.listdir\(p\)""")
        found = {s for x in P.LINES for s in L.scripts(L.REPO, x) if every.search(L.code(L.REPO, s))}
        self.assertEqual(found, reviewed)

    def test_other_lines(self):
        for f in ("docs/td-v1.md", "evidence/td-sigma/v06.json", "theories/HFMethod.v"):
            self.assertFalse(L.affected(L.REPO, "scripts/check-sd.sh", {f}), f)


if __name__ == "__main__":
    unittest.main()
