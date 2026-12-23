#!/usr/bin/env python3
"""IV-F28: what the baseline of scripts/check-iv-layers.py sees and what it does not."""
import importlib.util, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("layers", os.path.join(HERE, "check-iv-layers.py"))
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)

SEM = "implementations/toy/sem/A.v"
TOY = L.Impl("toy", "docs/toy.md", {"Toy": ["sem/*.v"]}, {}, ["c/*.c"], lambda f: f.startswith("implementations/toy/"), {"core": "sem"}, [])
CODE = 'From Stdlib Require Import List.\n(** a note *)\nDefinition s := "a  b".\nLemma x : s = s.\nProof. reflexivity. Qed.\n'


class Digest(unittest.TestCase):
    def same(self, a, b):
        self.assertEqual(L.digest_2(a), L.digest_2(b))

    def differ(self, a, b):
        self.assertNotEqual(L.digest_2(a), L.digest_2(b))

    def test_string_content_is_kept(self):
        for a, b in (("a  b", "a b"), ("a\tb", "a b"), ("a\nb", "a b"), (" a", "a"), ("a ", "a"), (" ", "  "), ("", " "),
                     ("(* a *)", ""), ("(* a *)", "(* b *)"), ("a (*", "a  (*")):
            self.differ(f'Definition s := "{a}".', f'Definition s := "{b}".')

    def test_the_old_algorithm_missed_it(self):
        a, b = 'Definition s := "a  b".', 'Definition s := "a b".'
        self.assertEqual(L.digest_1(a), L.digest_1(b))
        self.differ(a, b)

    def test_blanks_and_comments_outside_strings(self):
        self.same('Definition s := "a  b".', '\n  Definition\ts  :=\r\n (* why *) "a  b".  \n\n')
        self.same("Lemma x : a = b.", "Lemma x (* one (* two *) *) : a =\n   b.\n(* the end *)")
        self.same("f x", "f(* *)x")            # a comment separates two words
        self.differ("f x", "fx")
        self.differ("Lemma x : a = b.", "Lemma x : a = c.")

    def test_strings_inside_comments(self):
        self.same('A (* "*)" still a comment *) B', "A B")
        self.same('A (* "(*" *) B', "A B")

    def test_comment_brackets_inside_strings(self):
        # algorithm 1 took the string for the start of a comment and dropped the rest of the file
        a, b = 'Definition s := "(*". Definition t := 1.', 'Definition s := "(*". Definition t := 2.'
        self.assertEqual(L.digest_1(a), L.digest_1(b))
        self.differ(a, b)
        self.assertIn("Definition t := 1.", L.strip_comments(a))

    def test_doubled_quotes(self):
        self.differ('Definition s := "a "" b".', 'Definition s := "a ""  b".')
        self.same('Definition s := "a "" b"  .', 'Definition s := "a "" b" .')
        self.differ('Definition s := "a "" (* b *)".', 'Definition s := "a "" ".')

    def test_blank_next_to_a_string(self):
        self.differ('f "a " b', 'f "a" b')
        self.same('f  "a "  b', 'f "a " b')
        self.differ('f " a"', 'f "a"')


class Baseline(unittest.TestCase):
    def setUp(self):
        self.root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.root)
        self.put(SEM, CODE)
        self.put("implementations/toy/c/a.c", "int f(void) { return 1; }\n")
        self.put(TOY.tsv, "sem/A.v\tsemantics\ttoy\n")
        self.put(TOY.doc, f"{L.BEGIN}\n{L.END}\n")

    def put(self, f, s):
        p = os.path.join(self.root, f)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w", newline="") as h:
            h.write(s)

    def tree(self):
        return L.Tree(self.root, TOY), L.layers(self.root, TOY)[0]

    def base(self):
        return L.read_baseline(self.root, TOY)

    def errors(self):
        return L.check_baseline(*self.tree(), *self.base())

    def record(self, ver):
        old, alg, files = self.base()
        return L.write_baseline(*self.tree(), ver, old, alg, files)

    def write_1(self, ver):
        """The baseline as algorithm 1 wrote it, with no line about an algorithm."""
        now = L.baseline(*self.tree(), "1")
        self.put(TOY.base, f"# version {ver}\n" + "".join(f"{f}\t{l}\t{d}\n" for f, (l, d) in now.items()))

    def test_versions(self):
        self.assertEqual(self.record("1.0"), [])
        self.assertEqual(self.errors(), [])
        self.assertEqual(self.base()[:2], ("1.0", L.ALGORITHM))
        self.put(SEM, CODE.replace("a note", "another  note").replace("Lemma x :", "Lemma  x\n :"))
        self.assertEqual(self.errors(), [])
        self.put(SEM, CODE.replace("a  b", "a b"))
        self.assertIn("changed since the baseline 1.0", self.errors()[0])
        self.assertIn("needs a new number", self.record("1.0")[0])
        self.assertEqual(self.record("1.1"), [])
        self.assertEqual(self.base()[0], "1.1")

    def test_sources_are_hashed_whole(self):
        self.record("1.0")
        self.put("implementations/toy/c/a.c", "int f(void) {  return 1; }\n")
        self.assertIn("a.c", self.errors()[0])
        self.put("implementations/toy/c/b.c", "")
        self.assertEqual(len(self.errors()), 2)

    def test_rehash_keeps_the_version(self):
        self.write_1("1.0")
        self.assertIn("--rehash", self.errors()[0])
        self.assertIn("--rehash first", self.record("1.1")[0])
        t, rows = self.tree()
        ver, alg, old = self.base()
        self.assertEqual(alg, "1")
        self.assertEqual(L.rehash(t, rows, ver, alg, old), [])
        self.assertEqual(self.base()[:2], ("1.0", L.ALGORITHM))
        self.assertEqual(self.errors(), [])

    def test_rehash_refuses_a_changed_file(self):
        self.write_1("1.0")
        self.put(SEM, CODE.replace("reflexivity", "exact eq_refl"))
        self.assertIn("keeps the version", L.rehash(*self.tree(), *self.base())[0])
        self.assertEqual(self.base()[1], "1")

    def test_unknown_algorithm(self):
        self.record("1.0")
        self.put(TOY.base, "# algorithm 9\n# version 1.0\n")
        self.assertIn("unknown algorithm", self.errors()[0])


class Real(unittest.TestCase):
    def test_each_baseline_sees_a_blank_in_a_string(self):
        """A second blank in a string literal of a baseline file is a change (the example of the review: IVNgxSemObs.v)."""
        for impl in L.IMPLS.values():
            t = L.Tree(impl=impl)
            rows, _ = L.layers(impl=impl)
            now, seen = L.baseline(t, rows), 0
            for f in now:
                if not f.endswith(".v"):
                    continue
                s = t.text(f)
                self.assertEqual(L.digest_2(s), now[f][1])
                seg = L.segments(s)
                k = next((i for i, (k, x) in enumerate(seg) if k == "string" and " " in x), None)
                if k is None:
                    continue
                seen += 1
                changed = "".join(x if i != k else x.replace(" ", "  ", 1) for i, (_, x) in enumerate(seg))
                self.assertNotEqual(L.digest_2(changed), now[f][1], f)
                self.assertEqual(L.digest_2("\n" + s.replace("\nProof.", "\n  Proof.") + " (* x *)\n"), now[f][1], f)
            if impl.name == "nginx":
                self.assertGreater(seen, 0)


if __name__ == "__main__":
    unittest.main()
