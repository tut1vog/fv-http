#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-tfinal.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-tfinal.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC) + tuple(C.FILES.values())


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in set(FILES):
            os.makedirs(os.path.dirname(os.path.join(self.d, f)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, f), os.path.join(self.d, f))

    def tearDown(self): shutil.rmtree(self.d)

    def bad(self, needle, fn):
        p = os.path.join(self.d, C.J)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check(self.d)
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_anchor(self): self.bad("anchor is not", lambda x: x["anchor"].update(defined="0" * 40))
    def test_merge(self): self.bad("merge commit", lambda x: x["anchor"].update(merge="1" * 40))
    def test_frozen_file(self):
        with open(os.path.join(self.d, "theories/XTwo.v"), "a") as h: h.write("\n")
        self.assertIn("frozen file changed: theories/XTwo.v", C.check(self.d))
    def test_entry(self): self.bad("XTwo.Nothing not defined", lambda x: x["entry"]["two_hop"].append("XTwo.Nothing"))
    def test_baseline(self): self.bad("baseline", lambda x: x["baseline"].update(strict=15))
    def test_limit(self): self.bad("limit T-FINAL-L9", lambda x: x["limits"].append("T-FINAL-L9"))


if __name__ == "__main__":
    unittest.main()
