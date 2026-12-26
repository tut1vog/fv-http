#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-r2.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-r2.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC, C.EV) + tuple(C.FILES.values())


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

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_verdict(self): self.bad("verdict", lambda x: x.update(verdict="result_C"))
    def test_answer(self): self.bad("does not match result B", lambda x: x["answer"].update(per_hop_sufficient=True))
    def test_theorem(self): self.bad("RHop2.nothing not defined", lambda x: x["theorems"].append("RHop2.nothing"))
    def test_result_a(self): self.bad("no witness that per-hop", lambda x: x.update(result_a=[]))
    def test_units(self): self.bad("eight of the review", lambda x: x["units"].pop())
    def test_gain(self): self.bad("PH-23: gain", lambda x: next(u for u in x["units"] if u["id"] == "PH-23").update(gain="big"))
    def test_fact(self): self.bad("fact F-999", lambda x: next(u for u in x["units"] if u["id"] == "PH-23")["facts"].append("F-999"))
    def test_strict(self): self.bad("strict correspondences added", lambda x: x.update(strict_new=1))
    def test_frozen(self): self.bad("HCC marked frozen", lambda x: x.update(hcc_frozen=True))
    def test_limit(self): self.bad("R-II-99", lambda x: x["limits"].append({"id": "R-II-99", "status": "OPEN"}))


if __name__ == "__main__":
    unittest.main()
