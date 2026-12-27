#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-r5.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-r5.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.DOC) + tuple(C.FILES.values())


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
    def unit(self, x, i): return next(u for u in x["units"] if u["id"] == i)

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_theorem(self): self.bad("RHop5.nothing not defined", lambda x: x["theorems"].append("RHop5.nothing"))
    def test_plain(self): self.bad("resolve5 plain_unread: verdict", lambda x: self.row(x, "resolve5", "plain_unread").update(verdict="Safe"))
    def test_f175(self): self.bad("f175 only_100: verdict", lambda x: self.row(x, "f175", "only_100").update(verdict="Safe"))
    def test_bare(self): self.bad("response bare: verdict", lambda x: self.row(x, "response", "bare").update(verdict="Safe"))
    def test_quote(self): self.bad("fields quote: result", lambda x: self.row(x, "fields", "quote").update(result="same"))
    def test_normal(self): self.bad("normal reval: judged", lambda x: self.row(x, "normal", "reval").update(verdict="Viol"))
    def test_chain_unit(self): self.bad("PH-05: full chain without", lambda x: self.unit(x, "PH-05").update(full_chain="RHist5.ph01_viol5"))
    def test_chain_strict(self): self.bad("PH-23: full chain on a unit that is not strict", lambda x: self.unit(x, "PH-23").update(strict=False))
    def test_counts(self): self.bad("counts", lambda x: x["counts"].update(full_chain=4))
    def test_freeze(self):
        def f(x):
            next(l for l in x["limits"] if l["id"] == "R-V-2").update(status="OPEN")
        self.bad("blocking limit open", f)
    def test_race(self): self.bad("race idle_crosses: verdict", lambda x: self.row(x, "race", "idle_crosses").update(verdict="Viol"))
    def test_integ(self): self.bad("integrated field_value: verdict", lambda x: self.row(x, "integrated", "field_value").update(verdict="Safe"))
    def test_final(self): self.bad("final own_100: verdict", lambda x: self.row(x, "final", "own_100").update(verdict="Viol"))
    def test_final_entry(self): self.bad("witness not on HCCv1", lambda x: self.row(x, "final", "ph39").update(witness="RFreeze5.ph39_5"))
    def test_entry(self): self.bad("entry is not HCCv1", lambda x: x["entry"]["names"].pop())
    def test_history(self): self.bad("history new_strict_non_boundary", lambda x: x["history"].update(new_strict_non_boundary=1))
    def test_frozen(self): self.bad("HCC marked frozen without", lambda x: x["ruling"].update(reviewed_commit="0" * 40))
    def test_limit(self): self.bad("R-V-99 not mentioned", lambda x: x["limits"].append({"id": "R-V-99", "status": "OPEN"}))


if __name__ == "__main__":
    unittest.main()
