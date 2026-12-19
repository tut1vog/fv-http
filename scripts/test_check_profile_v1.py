#!/usr/bin/env python3
"""Regression tests for scripts/check-profile-v1.py (BJ02, review of #234)."""
import importlib.util, os, sys, unittest

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("freeze", os.path.join(here, "check-profile-v1.py"))
freeze = importlib.util.module_from_spec(spec)
spec.loader.exec_module(freeze)
d = freeze.digest_source


class Digest(unittest.TestCase):
    def test_string_spaces_kept(self):
        self.assertNotEqual(d('Definition s := "a b".'), d('Definition s := "a  b".'))
        self.assertNotEqual(d('Definition s := "a\nb".'), d('Definition s := "a b".'))

    def test_string_escape(self):
        self.assertNotEqual(d('Definition s := "a""b".'), d('Definition s := "a" "b".'))
        self.assertEqual(freeze.normalize(freeze.scan('x "a""  b" y')), 'x "a""  b" y')

    def test_layout_outside_strings(self):
        self.assertEqual(d("Definition  x :=\n   1."), d("Definition x := 1."))

    def test_comment_keeps_boundary(self):
        self.assertNotEqual(d("Definition x := a(* c *)b."), d("Definition x := ab."))
        self.assertEqual(d("Definition x := a(* c *)b."), d("Definition x := a b."))

    def test_comment_dropped(self):
        self.assertEqual(d("(* doc *) Definition x := 1."), d("Definition x := 1."))

    def test_nested_comment(self):
        self.assertEqual(d("(* a (* b *) c *) Definition x := 1."), d("Definition x := 1."))

    def test_string_inside_comment(self):
        self.assertEqual(d('(* "*)" *) Definition x := 1.'), d("Definition x := 1."))

    def test_comment_marker_inside_string(self):
        self.assertNotEqual(d('Definition s := "(* x *)".'), d('Definition s := " ".'))

    def test_token_change_detected(self):
        self.assertNotEqual(d("Definition x := 1."), d("Definition x := 2."))


class Interface(unittest.TestCase):
    def test_blank_line_inside(self):
        src = "Definition A : Prop :=\n  True\n\n  /\\ False.\nDefinition B := 0.\n"
        self.assertEqual(freeze.interface_text(src, "A"), "Definition A : Prop := True /\\ False.")

    def test_qualified_name(self):
        src = "Definition A := InferResult.decode x.\nLemma l : True.\n"
        self.assertEqual(freeze.interface_text(src, "A"), "Definition A := InferResult.decode x.")

    def test_dot_in_comment_and_string(self):
        src = 'Definition A := (* end. here *) f ". " x.\n'
        self.assertEqual(freeze.interface_text(src, "A"), 'Definition A := f ". " x.')

    def test_prefix_name(self):
        src = "Definition AB := 1.\nDefinition A := 2.\n"
        self.assertEqual(freeze.interface_text(src, "A"), "Definition A := 2.")


class InterfaceLiveCode(unittest.TestCase):
    """BX review P1, same locator as check-profile-v2.py."""

    def test_commented_old_definition(self):
        src = "(*\nDefinition A := 1.\n*)\n\nDefinition A := 2.\n"
        self.assertEqual(freeze.interface_text(src, "A"), "Definition A := 2.")

    def test_definition_in_string(self):
        src = 'Definition t := "\nDefinition A := 1.\n".\nDefinition A := 2.\n'
        self.assertEqual(freeze.interface_text(src, "A"), "Definition A := 2.")

    def test_duplicate_fails(self):
        with self.assertRaises(SystemExit):
            freeze.interface_text("Definition A := 1.\nDefinition A := 2.\n", "A")


if __name__ == "__main__":
    unittest.main()
