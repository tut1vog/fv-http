#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-s2.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-s2.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
FILES = (C.J, C.S1, C.DOC, C.EV) + tuple(C.FILES.values()) + tuple(f"theories/{m}.v" for m in C.FROZEN)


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

    def unit(self, x, i): return next(u for u in x["units"] if u["id"] == i)

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_anchor(self): self.bad("anchor differs", lambda x: x["anchor"].update(merge="0" * 40))
    def test_frozen_file(self):
        with open(os.path.join(self.d, "theories/RCore5.v"), "a") as h: h.write("\n")
        self.assertIn("frozen file changed: theories/RCore5.v", C.check(self.d))
    def test_working(self): self.bad("not the working set", lambda x: x["units"].pop(0))
    def test_dup(self): self.bad("not the working set", lambda x: x["kept"]["strict"].append("PH-05"))
    def test_fact(self): self.bad("PH-05: a fact is not", lambda x: self.unit(x, "PH-05")["facts"].append("F-999"))
    def test_derivation(self): self.bad("SHist2.nothing not defined", lambda x: self.unit(x, "PH-03").update(derivation="SHist2.nothing"))
    def test_strict(self): self.bad("PH-54: strict without", lambda x: self.unit(x, "PH-54").update(level="strict"))
    def test_varnish(self): self.bad("PH-33-Varnish: strict without", lambda x: self.unit(x, "PH-33-Varnish").update(level="strict"))
    def test_approved(self): self.bad("approved strict", lambda x: x["approved"]["strict"].remove("PH-10"))
    def test_hf(self): self.bad("HF must not change", lambda x: x["hf_empty_host"].update(hf_changed=True))
    def test_premise(self): self.bad("PH-54: conditional without", lambda x: self.unit(x, "PH-54").pop("premise"))
    def test_control(self): self.bad("PH-06: no targeted control", lambda x: self.unit(x, "PH-06").pop("control"))
    def test_counts(self): self.bad("counts", lambda x: x["counts"].update(conditional=9))
    def test_stats(self): self.bad("statistics", lambda x: x["statistics"].update(on_hcc_v1=19))
    def test_limit(self): self.bad("S2-9 not mentioned", lambda x: x["limits"].append({"id": "S2-9", "status": "OPEN"}))


if __name__ == "__main__":
    unittest.main()
