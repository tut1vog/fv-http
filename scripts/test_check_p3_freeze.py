#!/usr/bin/env python3
"""Regression tests for scripts/check-p3-freeze.py (P3-F11): the comparison of a
manifest with the regenerated one, without Rocq.  Every change to an entry,
an entry added, removed or listed twice, and a change outside the entries
must be reported; scripts/check-p3.sh runs the check itself on the sources."""
import importlib.util, os, unittest

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("p3freeze", os.path.join(here, "check-p3-freeze.py"))
fz = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fz)


def manifest(*rows, header="# h"):
    out = [header, ""]
    for k, kind, h, text in rows:
        out += [f"## {k}  [{kind}]", f"sha256 {h}", text, ""]
    return "\n".join(out)


A = ("P3Core.SP", "core", "aa", "Record SP ...")
B = ("P3Stable.PFStable", "closure", "bb", "P3Stable.PFStable = ...")
C = ("PCEvid.Evidence", "external: PC; not frozen", "cc", "PCEvid.Evidence = ...")


class Compare(unittest.TestCase):
    def test_same(self):
        self.assertEqual(fz.compare(manifest(A, B, C), manifest(A, B, C)), [])

    def test_closure_text_changed(self):
        e = fz.compare(manifest(A, B, C), manifest(A, ("P3Stable.PFStable", "closure", "bx", "x"), C))
        self.assertEqual(len(e), 1)
        self.assertIn("P3Stable.PFStable", e[0])

    def test_external_changed(self):
        e = fz.compare(manifest(A, B, C), manifest(A, B, ("PCEvid.Evidence", C[1], "cx", "y")))
        self.assertIn("PCEvid.Evidence", e[0])

    def test_kind_changed(self):
        e = fz.compare(manifest(A, B, C), manifest(A, ("P3Stable.PFStable", "core", "bb", B[3]), C))
        self.assertIn("P3Stable.PFStable", e[0])

    def test_added(self):
        e = fz.compare(manifest(A, C), manifest(A, B, C))
        self.assertIn("not in", e[0])

    def test_removed(self):
        e = fz.compare(manifest(A, B, C), manifest(A, C))
        self.assertIn("no longer", e[0])

    def test_duplicate_in_manifest(self):
        e = fz.compare(manifest(A, B, B, C), manifest(A, B, C))
        self.assertEqual(len(e), 1)
        self.assertIn("more than once", e[0])

    def test_header_changed(self):
        e = fz.compare(manifest(A, B, C, header="# other"), manifest(A, B, C))
        self.assertIn("differs", e[0])

    def test_text_edited_hash_kept(self):
        e = fz.compare(manifest(A, ("P3Stable.PFStable", "closure", "bb", "edited"), C), manifest(A, B, C))
        self.assertIn("differs", e[0])


class Lists(unittest.TestCase):
    def test_duplicate_name_rejected(self):
        with self.assertRaises(SystemExit):
            fz.names({"P3Core": "SP Run SP"})

    def test_names_qualified(self):
        self.assertEqual(fz.names({"P3Core": "SP Run"}), ["P3Core.SP", "P3Core.Run"])

    def test_core_lists_disjoint(self):
        self.assertFalse(set(fz.names(fz.CORE)) & set(fz.names(fz.STATEMENTS)))

    def test_internal_and_stdlib(self):
        self.assertTrue(fz.INTERNAL.match("P3Stable.PFStable"))
        self.assertFalse(fz.INTERNAL.match("PCEvid.Evidence"))
        self.assertTrue(fz.STDLIB.match("List.combine"))
        self.assertEqual(fz.mentioned("@P3Core.sp_st Bytes.bytes (List.map f)"), {"P3Core.sp_st", "Bytes.bytes"})


if __name__ == "__main__":
    unittest.main()
