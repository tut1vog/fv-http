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


def clear():
    for c in (L.code, L.scripts, L.layers, L.on_layers, L.modules, L.inputs):
        c.cache_clear()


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
            clear()
            self.assertEqual(bool(L.affected(self.t.name, "scripts/check-a.sh", {f})), want, f)

    def test_the_layers(self):
        """What the libraries built on the theories Require counts for a script that names one of them."""
        for f, s in {"scripts/check-l.sh": "dir=implementations/pair\ndune build $dir\n",
                     "implementations/pair/dune": "(coq.theory (name LPair))\n",
                     "implementations/pair/P.v": "From LDelta Require Import D.\n",
                     "implementations/delta/deep/D.v": "From FvHttp Require\n  Import CCone AAone.\n",
                     "theories/CCone.v": "From FvHttp Require CCtwo.\n", "theories/CCtwo.v": "", "theories/CCfree.v": "",
                     "theories/D.v": "", "theories/Says.v": "(* LPair *)"}.items():
            p = os.path.join(self.t.name, f)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, "w") as h:
                h.write(s)
        clear()
        self.addCleanup(clear)
        new = {f"theories/{x}.v" for x in ("AAone", "Base", "Deep", "CCone", "CCtwo", "CCfree", "D", "Says", "Other")}
        self.assertEqual(new - set(L.affected(self.t.name, "scripts/check-l.sh", new)), {"theories/CCfree.v", "theories/Other.v"})
        self.assertEqual({f for f in new if "/CC" in f or "/Says" in f} & set(L.affected(self.t.name, "scripts/check-a.sh", new)), set())
        self.assertTrue(L.affected(self.t.name, "scripts/check-l.sh", {"implementations/delta/deep/D.v"}))


LAYERED = [f"scripts/check-{x}.sh" for x in ("iv-life", "iv-xi", "delta-i", "iv-pair")]


class Here(unittest.TestCase):
    def test_what_the_long_scripts_read(self):
        for script, files in {
            "scripts/check-sd.sh": ["theories/SDMsg.v", "theories/Bytes.v", "scripts/sd-freeze.py", "scripts/closed-lib.sh",
                                    "docs/smuggling-core-v1.md", "docs/smuggling-signature-audit.md"],
            "scripts/check-inv.sh": ["theories/INVCore.v", "theories/ESWitness.v", "docs/inv-final.md"],
            "scripts/check-es.sh": ["theories/ESFinal.v", "docs/es-v1-freeze.txt", "docs/es-final.md"],
            "scripts/check-il.sh": ["theories/ILCompute.v", "theories/SDMsg.v", "docs/il-v1-freeze.txt"],
            "scripts/check-ps.sh": ["theories/PSH1.v", "docs/ps-v1.md"],
            "scripts/check-iv.sh": ["implementations/haproxy/tools/build-semantics.sh", "implementations/nginx/tools/build-semantics.sh",
                                    "implementations/nginx/bridge/IVNgxCallerRun.v", "implementations/nginx/units.tsv", "flake.lock"],
            **{s: ["implementations/lifecycle/HapLife.v", "implementations/delta/DeltaTwo.v", "implementations/models/source/dune",
                   "implementations/pair/ClientRun.v", "implementations/conformance/dune", "implementations/haproxy/bridge/HapHtx.v",
                   "implementations/nginx/bridge/dune", "theories/HSExec.v", "theories/RHccI.v", "theories/HCCv1.v", "theories/Bytes.v",
                   "scripts/closed-lib.sh", "scripts/check-axioms.py", "flake.lock"] for s in LAYERED},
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
            "scripts/check-iv-layers.py",   # names of modules to paths; it reads what its own files Require
        }
        every = re.compile(r"""theories["']?\)?\s*/?\s*(?:\.r?glob\(["']|["']?/)(?:\*\*/)?\*\.v|os\.listdir\([^)]*theories|os\.listdir\(p\)""")
        found = {s for x in P.LINES for s in L.scripts(L.REPO, x) if every.search(L.code(L.REPO, s))}
        self.assertEqual(found, reviewed)

    def test_other_lines(self):
        for f in ("docs/ev-protocol.md", "evidence/ev/controls.json", "theories/HFMethod.v"):
            self.assertFalse(L.affected(L.REPO, "scripts/check-sd.sh", {f}), f)
        for s in LAYERED:
            for f in ("docs/research-goals.md", "docs/entry/README.md", "theories/HFCacheAge.v", "theories/HSBlind.v"):
                self.assertFalse(L.affected(L.REPO, s, {f}), (s, f))

    def test_every_library_is_known(self):
        """A new library under implementations/ belongs in LIBS or LAYERS."""
        rest = {os.path.relpath(d, L.REPO) for d, _, fs in os.walk(os.path.join(L.REPO, "implementations"))
                if "dune" in fs and any(f.endswith(".v") for f in fs)}
        self.assertEqual({d for d in rest if d not in L.LIBS and not d.startswith(L.LAYERS)},
                         {"implementations/nginx/bridge-difftest"})     # an executable, of which a change always counts


if __name__ == "__main__":
    unittest.main()
