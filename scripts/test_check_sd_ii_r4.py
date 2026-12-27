#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-r4.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-r4.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.R3) + tuple(C.FILES.values())


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in FILES:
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

    def row(self, x, k, c): return next(r for r in x[k] if r["case"] == c)

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_theorem(self): self.bad("RHop4.nothing not defined", lambda x: x["theorems"].append("RHop4.nothing"))
    def test_f166(self): self.bad("F166 fo: verdict", lambda x: self.row(x, "f166", "fo").update(verdict="Gap"))
    def test_f169(self): self.bad("F169 own_100: verdict", lambda x: self.row(x, "f169", "own_100").update(verdict="Viol"))
    def test_f169_set(self): self.bad("F169 rows", lambda x: x["f169"].pop())
    def test_f170(self): self.bad("F170 partial_missing: verdict", lambda x: self.row(x, "f170", "partial_missing").update(verdict="Viol"))
    def test_pending(self): self.bad("F169 pending: verdict", lambda x: self.row(x, "f169", "pending").update(verdict="Viol"))
    def test_coarse(self): self.bad("coarse case is not a gap", lambda x: self.row(x, "core", "coarse").update(verdict="Safe"))
    def test_408(self): self.bad("408 idle: verdict", lambda x: self.row(x, "resolve", "idle").update(verdict="Viol"))
    def test_normal(self): self.bad("normal retry: judged", lambda x: self.row(x, "normal", "retry").update(verdict="Gap"))
    def test_counts(self): self.bad("counts", lambda x: x["counts"].update(concrete=9))
    def test_freeze(self): self.bad("ready to freeze", lambda x: x.update(freeze_ready=True))
    def test_frozen(self): self.bad("HCC marked frozen", lambda x: x.update(hcc_frozen=True))


if __name__ == "__main__":
    unittest.main()
