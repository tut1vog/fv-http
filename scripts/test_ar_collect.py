#!/usr/bin/env python3
"""Tests of how scripts/ar-collect.py puts the parts of a kernel check
together: what a part does not check must not pass, and an axiom must not get
lost.  No toolchain needed; on the real modules, `ar-collect.py --check`
compares the result with the one of a single rocqchk run."""
import importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("ar_collect", os.path.join(HERE, "ar-collect.py"))
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)

LIBS = ["FvHttp.A", "FvHttp.B", "Stdlib.Nat"]


def out(libs, axioms=(), ok=True):
    """What rocqchk -o prints when it checks these libraries."""
    ax = "".join(f"\n    {a}" for a in axioms) if axioms else " <none>"
    return ("".join(f"Checking library: {l}\n  checking cst:{l}.x\n" for l in libs)
            + ("Modules were successfully checked\n" if ok else "Fatal Error: no\n")
            + f"\nCONTEXT SUMMARY\n===============\n\n* Theory: Set is predicative\n  \n* Axioms:{ax}\n  \n")


class Merge(unittest.TestCase):
    def test_all_checked(self):
        r = A.merge_checks([(0, out(["FvHttp.A"])), (0, out(["FvHttp.B", "Stdlib.Nat"]))], LIBS)
        self.assertEqual((r["ok"], r["axioms"], r["checked_modules_total"]), (True, [], 3))
        self.assertEqual(r["summary"], {"Theory": ["Set is predicative"], "Axioms": []})

    def test_a_library_nobody_checked(self):
        self.assertFalse(A.merge_checks([(0, out(["FvHttp.A"])), (0, out(["FvHttp.B"]))], LIBS)["ok"])
        self.assertFalse(A.merge_checks([], [])["ok"])

    def test_a_part_that_fails(self):
        for code, text in ((1, out(["Stdlib.Nat"])), (0, out(["Stdlib.Nat"], ok=False)), (0, "Checking library: Stdlib.Nat\nModules were successfully checked\n")):
            self.assertFalse(A.merge_checks([(0, out(["FvHttp.A", "FvHttp.B"])), (code, text)], LIBS)["ok"], text)

    def test_axioms_count_where_their_library_is_checked(self):
        sealed, real, unknown = "Stdlib.Nat.Private.spec", "FvHttp.B.bad", "Elsewhere.ax"
        r = A.merge_checks([(0, out(["FvHttp.A"], [sealed])), (0, out(["Stdlib.Nat"])), (0, out(["FvHttp.B"], [real, sealed]))], LIBS)
        self.assertEqual(r["axioms"], [real])
        r = A.merge_checks([(0, out(["FvHttp.A"], [unknown])), (0, out(["Stdlib.Nat"], [sealed])), (0, out(["FvHttp.B"]))], LIBS)
        self.assertEqual(r["axioms"], [unknown, sealed])

    def test_library_names(self):
        self.assertEqual(A.library_name(os.path.join(A.ROOT, "_build/default/theories/Bytes.vo")), "FvHttp.Bytes")
        self.assertEqual(A.library_name("/nix/store/x-stdlib/lib/coq/9.3/user-contrib/Stdlib/Lists/List.vo"), "Stdlib.Lists.List")
        self.assertEqual(A.library_name("/nix/store/x-rocq/lib/coq/theories/Init/Logic.vo"), "Corelib.Init.Logic")
        with self.assertRaises(ValueError):
            A.library_name("/tmp/X.vo")


if __name__ == "__main__":
    unittest.main()
