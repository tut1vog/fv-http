#!/usr/bin/env python3
"""Tests of scripts/check-axioms.py on a small compiled library: an axiom, an
Admitted proof and a disabled guard check must be reported wherever they
hide, and a clean library must pass.  Needs `rocq` (nix develop)."""
import contextlib, importlib.util, io, os, subprocess, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("check_axioms", os.path.join(HERE, "check-axioms.py"))
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)

CLEAN = """Section S.
  Variable A : Type.
  Hypothesis h : A.
  Lemma in_section : A. Proof. exact h. Qed.
End S.
Module Inner.
  Lemma deep : 1 + 1 = 2. Proof. reflexivity. Qed.
End Inner.
Definition two := 2.
"""
USE = "From FvHttp Require Import A.\nLemma user : True. Proof. pose A.two. exact I. Qed.\n"


def run(mods, *argv):
    """Compile {name: source} as theories/ of a scratch repository and check it."""
    with tempfile.TemporaryDirectory() as root:
        src, out = os.path.join(root, "theories"), os.path.join(root, "_build/default/theories")
        os.makedirs(src); os.makedirs(out)
        for m, text in mods.items():
            for d in (src, out):
                with open(os.path.join(d, m + ".v"), "w") as f:
                    f.write(text)
            subprocess.run(["rocq", "c", "-R", out, "FvHttp", os.path.join(out, m + ".v")], check=True, capture_output=True)
        for i, a in enumerate(argv):
            if a.startswith("Print"):
                p = os.path.join(root, "List.v")
                with open(p, "w") as f:
                    f.write(a)
                argv = (*argv[:i], p, *argv[i + 1:])
        o = io.StringIO()
        with contextlib.redirect_stdout(o), contextlib.redirect_stderr(o):
            rc = C.main(["--root", root, *argv])
        return rc, o.getvalue()


class Axioms(unittest.TestCase):
    def test_clean(self):
        rc, out = run({"A": CLEAN, "B": USE})
        self.assertEqual(rc, 0, out)
        self.assertIn("4 constants", out)       # in_section, Inner.deep, two, user

    def bad(self, text, want):
        rc, out = run({"A": CLEAN + text, "B": USE})
        self.assertEqual(rc, 1, out)
        self.assertIn(want, out)

    def test_axiom(self):
        self.bad("Axiom secret : 1 = 2.\n", "secret")

    def test_admitted(self):
        self.bad("Lemma adm : 3 = 4. Admitted.\n", "adm")

    def test_admitted_in_module(self):
        self.bad("Module M. Lemma adm2 : 3 = 4. Proof. Admitted. End M.\n", "adm2")

    def test_guard_switched_off(self):
        self.bad("Unset Guard Checking.\nFixpoint loop (n : nat) : nat := loop n.\n", "loop")

    def test_library_axiom(self):
        self.bad("From Stdlib Require Import Classical_Prop.\nLemma em (P : Prop) : P \\/ ~ P. Proof. apply classic. Qed.\n", "classic")

    def test_covers(self):
        ok = "Print Assumptions in_section.\nPrint Assumptions Inner.deep.\nPrint Assumptions A.two.\n"
        self.assertEqual(run({"A": CLEAN}, "--covers", ok)[0], 0)
        rc, out = run({"A": CLEAN}, "--covers", ok + "Print Assumptions A.renamed.\n")
        self.assertEqual(rc, 1)
        self.assertIn("A.renamed", out)

    def since(self, change):
        """What --since checks after A <- B, C were committed and `change` (path -> text, None to delete) was made."""
        with tempfile.TemporaryDirectory() as root:
            def git(*a):
                subprocess.run(["git", "-C", root, "-c", "user.name=t", "-c", "user.email=t@t", *a], check=True, capture_output=True)

            def put(files):
                for f, text in files.items():
                    p = os.path.join(root, f)
                    os.makedirs(os.path.dirname(p), exist_ok=True)
                    if text is None:
                        os.remove(p)
                        continue
                    with open(p, "w") as h:
                        h.write(text)
            git("init", "-q")
            put({"theories/A.v": CLEAN, "theories/B.v": USE, "theories/C.v": "Definition c := 1.\n", "docs/x.md": "x\n", "flake.lock": "{}\n"})
            git("add", "-A"); git("commit", "-qm", "base")
            put(change)
            changed = C.changed_since(root, "HEAD")
            self.assertEqual(changed, set(change))
            return C.rest_on(root, changed)

    def test_since_follows_requires(self):
        self.assertEqual(self.since({"theories/A.v": CLEAN + "(* x *)\n"}), {"A", "B"})
        self.assertEqual(self.since({"theories/B.v": USE + "(* x *)\n"}), {"B"})
        self.assertEqual(self.since({"theories/D.v": "From FvHttp Require Import C.\n"}), {"D"})
        self.assertEqual(self.since({"docs/x.md": "y\n"}), set())

    def test_since_checks_everything_when_unsure(self):
        self.assertIsNone(self.since({"flake.lock": "{ }\n"}))
        self.assertIsNone(self.since({"theories/C.v": None}))
        self.assertIsNone(self.since({"theories/dune": "x\n"}))
        with tempfile.TemporaryDirectory() as root:      # no such revision
            self.assertIsNone(C.changed_since(root, "HEAD"))


if __name__ == "__main__":
    unittest.main()
