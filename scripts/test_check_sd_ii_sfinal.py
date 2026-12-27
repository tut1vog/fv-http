#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-sfinal.py: the report passes, each seeded defect is reported."""
import importlib.util, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-sfinal.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.DOC, C.J) + tuple(f"theories/{m}.v" for m in C.MODS)


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in FILES:
            os.makedirs(os.path.dirname(os.path.join(self.d, f)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, f), os.path.join(self.d, f))

    def tearDown(self): shutil.rmtree(self.d)

    def doc(self, a, b):
        p = os.path.join(self.d, C.DOC)
        s = open(p, encoding="utf-8").read(); self.assertIn(a, s)
        open(p, "w", encoding="utf-8").write(s.replace(a, b, 1))
        return C.check(self.d)

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_row(self): self.assertTrue(any("HCC v1 严格 is not" in m for m in self.doc("| HCC v1 严格 | 14 | 9 |", "| HCC v1 严格 | 15 | 9 |")))
    def test_cause(self): self.assertTrue(any("PH-06 without its cause" in m for m in self.doc("没有逐字陈述（S3-3） | 证据缺失 |", "没有逐字陈述（S3-3） | 未知 |")))
    def test_theorem(self): self.assertIn("SFinal.nothing not defined", self.doc("`SFinal.class_split`", "`SFinal.nothing`"))
    def test_open(self): self.assertIn("SF-1 still open", self.doc("| PH-54 | DONE |", "| PH-54 | OPEN |"))
    def test_overlap(self): self.assertIn("report: overlap with SD 1.0", self.doc("HCC v1 严格 7 项、条件 8 项", "HCC v1 严格 9 项、条件 6 项"))


if __name__ == "__main__":
    unittest.main()
