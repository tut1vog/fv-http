#!/usr/bin/env python3
"""Regression tests for scripts/check-profile-v2.py (BX01).  The lexer is
v1's and is tested by scripts/test_check_profile_v1.py; these cover what v2
adds: sentences of several kinds picked out of files that also hold proofs."""
import importlib.util, os, unittest

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("freeze2", os.path.join(here, "check-profile-v2.py"))
freeze = importlib.util.module_from_spec(spec)
spec.loader.exec_module(freeze)
s = lambda src, name: freeze.sentence(src, "t.v", name)


class Sentence(unittest.TestCase):
    def test_proof_after_definition_ignored(self):
        a = "Definition A := 1.\nLemma l : A = 1.\nProof. reflexivity. Qed.\n"
        b = "Definition A := 1.\nLemma l : A = 1.\nProof. cbn. reflexivity. Qed.\n"
        self.assertEqual(s(a, "A"), s(b, "A"))

    def test_record_and_inductive(self):
        self.assertEqual(s("Record R := mk { f : nat }.\n", "R"), "Record R := mk { f : nat }.")
        self.assertEqual(s("Inductive V := | X | Y.\n", "V"), "Inductive V := | X | Y.")

    def test_prefix_name(self):
        self.assertEqual(s("Definition SLeast := 1.\nDefinition SLe := 2.\n", "SLe"), "Definition SLe := 2.")

    def test_not_a_lemma(self):
        with self.assertRaises(SystemExit):
            s("Lemma A : True.\n", "A")

    def test_comment_inside_ignored(self):
        self.assertEqual(s("Definition A := (* note. *) f x.\n", "A"), "Definition A := f x.")

    def test_token_change_detected(self):
        self.assertNotEqual(s("Definition A := f x.\n", "A"), s("Definition A := f y.\n", "A"))


class LiveCode(unittest.TestCase):
    """BX review P1: a definition in a comment or a string is never frozen."""

    def test_commented_old_definition(self):
        src = "(*\nDefinition A := 1.\n*)\n\nDefinition A := 2.\n"
        self.assertEqual(s(src, "A"), "Definition A := 2.")
        self.assertNotEqual(s(src, "A"), s(src.replace(":= 2", ":= 3"), "A"))

    def test_nested_comment(self):
        src = "(* outer (* inner *)\nDefinition A := 1.\n*)\nDefinition A := 2.\n"
        self.assertEqual(s(src, "A"), "Definition A := 2.")

    def test_definition_in_string(self):
        src = 'Definition t := "\nDefinition A := 1.\n".\nDefinition A := 2.\n'
        self.assertEqual(s(src, "A"), "Definition A := 2.")

    def test_only_in_comment_fails(self):
        with self.assertRaises(SystemExit):
            s("(* Definition A := 1. *)\n", "A")

    def test_duplicate_fails(self):
        with self.assertRaises(SystemExit):
            s("Definition A := 1.\nModule M.\nDefinition A := 2.\nEnd M.\n", "A")

    def test_indented_in_section(self):
        self.assertEqual(s("Section S.\n  Definition A := 1.\nEnd S.\n", "A"), "Definition A := 1.")


class Manifest(unittest.TestCase):
    def test_manifest_matches(self):
        os.chdir(os.path.join(here, ".."))
        want = {}
        for line in open(freeze.MANIFEST):
            if line.strip() and not line.startswith("#"):
                k, n, h = line.split()
                want[(k, n)] = h
        self.assertEqual({(k, n): h for k, n, h in freeze.current()}, want)


if __name__ == "__main__":
    unittest.main()
