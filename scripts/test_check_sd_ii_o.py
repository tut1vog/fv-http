#!/usr/bin/env python3
"""Regression tests of scripts/check-sd-ii-o.py: the register passes, each seeded defect is reported."""
import importlib.util, json, os, shutil, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
s = importlib.util.spec_from_file_location("c", os.path.join(HERE, "check-sd-ii-o.py"))
C = importlib.util.module_from_spec(s); s.loader.exec_module(C)
J = "evidence/sd-ii-o/events.json"
J2 = "evidence/sd-ii-o/round2.json"
FILES = (J, C.DOC, "evidence/sd-ii-m/core.json", J2, C.DOC2, C.J3, C.DOC3, C.J4, C.DOC4, C.J5, C.DOC5)


class T(unittest.TestCase):
    def setUp(self):
        self.d = tempfile.mkdtemp()
        for f in FILES:
            os.makedirs(os.path.dirname(os.path.join(self.d, f)), exist_ok=True)
            shutil.copy(os.path.join(ROOT, f), os.path.join(self.d, f))
        os.makedirs(os.path.join(self.d, "theories"))
        for f in os.listdir(os.path.join(ROOT, "theories")):
            if f.endswith(".v"): os.symlink(os.path.join(ROOT, "theories", f), os.path.join(self.d, "theories", f))

    def tearDown(self): shutil.rmtree(self.d)

    def bad(self, needle, fn):
        p = os.path.join(self.d, J)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check(self.d)
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def test_pass(self): self.assertEqual(C.check(self.d), [])
    def test_entries(self): self.bad("four of HF", lambda x: x["entries"].pop())
    def test_controls(self): self.bad("four the review", lambda x: x["controls"].pop())
    def test_verdict(self): self.bad("idle_408: no verdict", lambda x: x["controls"][3].update(verdict=""))
    def test_regression(self): self.bad("strict and conditional", lambda x: x["regression"]["units"].pop())
    def test_level(self): self.bad("PH-42: level", lambda x: x["regression"]["units"][4].update(level="historical"))
    def test_reason(self): self.bad("PH-42: not migrated", lambda x: x["regression"]["units"][4].pop("reason"))
    def test_obligation(self): self.bad("O-O1-9", lambda x: x["obligations"].append({"id": "O-O1-9", "task": "SD352", "text": "t"}))
    def test_question(self): self.bad("question hs", lambda x: x["questions"].update(hs=""))
    def test_declared(self): self.bad("is not declared", lambda x: x["representation"]["theorems"].append("SOEvent.nothing"))
    def test_task(self): self.bad("SD356: status", lambda x: x["tasks"].update(SD356="SOON"))
    def test_proof_level(self): self.bad("early_close: proof level", lambda x: x["controls"][2].pop("not_proved"))
    def test_408_scope(self): self.bad("not limited", lambda x: x["responses"]["judgment"].update(verdict="ALLOWED"))
    def test_mathematical(self): self.bad("PH-40: migration not marked", lambda x: x["regression"]["units"][3].pop("hf_correspondence"))
    def test_finding(self): self.bad("SOCtl.nothing is not declared", lambda x: x["findings"][0]["theorems"].append("SOCtl.nothing"))

    def bad2(self, needle, fn):
        p = os.path.join(self.d, J2)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check2(self.d)
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def test_pass2(self): self.assertEqual(C.check2(self.d), [])
    def test_declared2(self): self.bad2("SORead.nothing is not declared", lambda x: x["responses"]["source"].append("SORead.nothing"))
    def test_obligation2(self): self.bad2("O-O2-9", lambda x: x["obligations"].append({"id": "O-O2-9", "task": "SD353", "status": "OPEN", "text": "t"}))
    def test_task2(self): self.bad2("SD354: status", lambda x: x["tasks"].update(SD354="SOON"))

    def bad3(self, needle, fn):
        p = os.path.join(self.d, C.J3)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check3(self.d)
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def bad4(self, needle, fn):
        p = os.path.join(self.d, C.J4)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check4(self.d)
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def bad5(self, needle, fn):
        p = os.path.join(self.d, C.J5)
        with open(p, encoding="utf-8") as h: x = json.load(h)
        fn(x)
        with open(p, "w", encoding="utf-8") as h: json.dump(x, h, ensure_ascii=False)
        e = C.check5(self.d)
        self.assertTrue(any(needle in m for m in e), f"{needle!r} not in {e}")

    def test_pass5(self): self.assertEqual(C.check5(self.d), [])
    def test_domain5(self): self.bad5("Keeps in the domain", lambda x: x["candidate"].update(domain="HFConn.JRun with Keeps"))
    def test_blocking5(self): self.bad5("blocking not stated", lambda x: x["obligations"][0].pop("blocking"))
    def test_undecided5(self): self.bad5("candidate undecided missing", lambda x: x["candidate"].update(undecided=[]))

    def test_pass4(self): self.assertEqual(C.check4(self.d), [])
    def test_declared4(self): self.bad4("SONs.nothing is not declared", lambda x: x["records"]["count"].append("SONs.nothing"))
    def test_steady4(self): self.bad4("Steady among the premises", lambda x: x["theorem"]["premises"].append("Steady"))
    def test_main4(self): self.bad4("main guarantee", lambda x: x["theorem"].update(main="SONs.jrunk_rv"))
    def test_body4(self): self.bad4("verdict on BodyAgrees missing", lambda x: x["verdict"].pop("BodyAgrees"))

    def test_pass3(self): self.assertEqual(C.check3(self.d), [])
    def test_declared3(self): self.bad3("SOResp.nothing is not declared", lambda x: x["candidate"]["controls"].append("SOResp.nothing"))
    def test_priority3(self): self.bad3("priority", lambda x: x["obligations"][0].pop("priority"))
    def test_strengthened3(self): self.bad3("strengthened: holds missing", lambda x: x["strengthened"].pop("holds"))
    def test_verdict3(self): self.bad3("verdict on InstAttribV missing", lambda x: x.pop("verdict"))
    def test_question3(self): self.bad3("question hs", lambda x: x["questions"].update(hs=""))

if __name__ == "__main__":
    unittest.main()
