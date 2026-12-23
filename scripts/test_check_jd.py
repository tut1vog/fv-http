#!/usr/bin/env python3
"""Tests of scripts/check-jd.py: the projection of jd_eval's records onto JDDomain (JD-F10, JD-F14),
and the consistency of the decisions on OQ-10 to OQ-14 (JD-D08)."""
import copy, importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("check_jd", os.path.join(HERE, "check-jd.py"))
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)


def run(w, r):
    return C.lift({"w": w, "r": r, "assoc": []})


class Projection(unittest.TestCase):
    def test_lift(self):
        """The record is shifted to 0; the next start is the consumption end."""
        self.assertEqual(run([[5, 15], [15, 25]], [[5, 9], [11, 25]]), ([(0, 10), (10, 20)], [(0, 4, 6), (6, 20, 20)]))

    def test_exact(self):
        """JD-F14: a gap refutes Exact; the last message at the end of what was written settles it (m <= c <= wend)."""
        w = [[0, 10], [10, 20]]
        self.assertIs(C.exact_of(*run(w, [[0, 10], [10, 20]])), True)       # last message reaches the end
        self.assertIs(C.exact_of(*run(w, [[0, 10], [12, 20]])), False)      # a gap
        self.assertIs(C.exact_of(*run(w, [[0, 10], [10, 15]])), None)       # consumption end of the last not recorded
        self.assertIs(C.exact_of(*run(w, [])), True)                        # nothing read
        self.assertIs(C.exact_of(*run(w, [[0, 4]])), None)

    def test_legal_and_targets(self):
        w = [[0, 10], [10, 20]]
        x = run(w, [[0, 4], [4, 10], [10, 20]])
        self.assertTrue(C.legal(*x))
        self.assertEqual((C.qcross(*x), C.qend(*x)), (True, True))
        x = run(w, [[0, 10], [12, 20]])
        self.assertEqual((C.qcross(*x), C.qend(*x)), (True, False))

    def test_no_writes(self):
        """JDC-F04: the record that writes nothing lifts to Ex [] [], legal, neither target (JDDomain.no_writes, none_read)."""
        x = run([], [])
        self.assertEqual(x, ([], []))
        self.assertTrue(C.legal(*x))
        self.assertEqual((C.qcross(*x), C.qend(*x), C.exact_of(*x)), (False, False, True))
        self.assertFalse(C.legal([], [(0, 4, 4)]))

    def test_rehearsal(self):
        """The counts the review computed independently: 177 settled (all hold), 61 unsettled."""
        n, exact, bad = C.projection(C.load(C.D + "rehearsal/suite.json"))
        self.assertEqual((n, bad), (238, []))
        self.assertEqual((exact[True], exact[False], exact[None]), (177, 0, 61))


class Decisions(unittest.TestCase):
    """JD-D08: a decision is the same in JD, in the JDC registry and contract, and in the EB trace."""

    def setUp(self):
        self.x = [C.load(C.D + "open-questions.json")["questions"], C.load(C.D + "requirements.json")["requirements"],
                  C.load(C.REG), C.load(C.EBREQ)]
        self.texts = {}

    def read(self, p):
        if p in self.texts:
            return self.texts[p]
        if not os.path.isfile(C.path(p)):
            return None
        with open(C.path(p), encoding="utf-8") as f:
            return f.read()

    def errors(self, change=None):
        x = copy.deepcopy(self.x)
        if change:
            change(*x)
        return "\n".join(C.decisions(*x, self.read))

    def test_tree(self):
        self.assertEqual(self.errors(), "")

    def test_mutations(self):
        q = lambda o, i: next(x for x in o if x["id"] == i)
        r = lambda l, i: next(x for x in l["requirements"] if x["id"] == i) if isinstance(l, dict) else next(x for x in l if x["id"] == i)
        for word, f in (
                ("only a decided question", lambda o, rq, g, e: q(o, "OQ-12").pop("decision")),
                ("only a decided question", lambda o, rq, g, e: q(o, "OQ-01").update(decision={"option": "A"})),
                ("not a requirement", lambda o, rq, g, e: q(o, "OQ-14")["decision"]["rules"].append("RQ-99")),
                ("refer back", lambda o, rq, g, e: r(rq, "RQ-27")["refs"].remove("OQ-14")),
                ("not traced by EB", lambda o, rq, g, e: e["requirements"].remove(r(e, "RQ-25"))),
                ("still pending in the EB trace", lambda o, rq, g, e: r(e, "OQ-13").update(status="PENDING")),
                ("the conflict is not resolved", lambda o, rq, g, e: r(e, "CF-02")["resolution"].update(state="REFERRED")),
                ("rule of ET-VERDICT", lambda o, rq, g, e: r(rq, "RQ-03").update(statement="解释集合由评价方派生。")),
                ("the two tasks", lambda o, rq, g, e: g["explanation_interface"]["tasks"].pop()),
                ("four evidence classes", lambda o, rq, g, e: g["evidence_classes"][1].pop("subset_of")),
                ("five conditions", lambda o, rq, g, e: g["conditional_admission"].reverse()),
                ("G-SAME", lambda o, rq, g, e: next(x for x in g["grades"] if x["id"] == "G-SAME").update(note="同源")),
                ("its title", lambda o, rq, g, e: g["contract"].update(version="jdc-contract/1.3")),
                ("kept in the history", lambda o, rq, g, e: g["contract"]["history"].pop()),
                ("pending in JD", lambda o, rq, g, e: (q(o, "OQ-10").update(status="待裁决"), q(o, "OQ-10").pop("decision")))):
            with self.subTest(word):
                self.assertIn(word, self.errors(f))

    def test_record(self):
        """The decision must be in the record: an empty record is refused."""
        self.texts[C.DECDOC] = ""
        self.assertIn("not recorded", self.errors())
        self.texts[C.DECDOC] = None
        self.texts["docs/jdc-contract-v1.1.md"] = "# 候选评价契约 jdc-contract/1.2"
        self.assertIn("not the text of jdc-contract/1.1", self.errors())


class LRFeedback(unittest.TestCase):
    """LR-III-A's advice to JD is registered once, with LR's ruling, on JD's own objects."""

    def errors(self, change=None):
        sysm, lr = C.load(C.SYS), [C.load(r) for r in C.LRDEC]
        with open(C.path(C.SYSDOC), encoding="utf-8") as f:
            text = f.read()
        if change:
            change(sysm, lr)
        bad = []
        return "\n".join(C.lr_feedback(sysm, lr, text, lambda who, r: bad.append(r) if not r.startswith(("LRAbs.", "LRHet.", "LRComp.", "LRExpl.")) else None) + bad)

    def test_tree(self):
        self.assertEqual(self.errors(), "")

    def test_mutations(self):
        e = lambda s, i: next(x for x in s["lr_feedback"]["entries"] if x["id"] == i)
        for word, f in (("LR addresses", lambda s, l: s["lr_feedback"]["entries"].pop()),
                        ("LR records", lambda s, l: e(s, "LE-08").update(ruling="ACCEPTED")),
                        ("not JD's", lambda s, l: e(s, "LE-07")["affects"].append("TO-05")),
                        ("a scope", lambda s, l: e(s, "LE-06").update(scope="")),
                        ("the five regions", lambda s, l: s["gain_criterion"]["regions"].pop()),
                        ("non-empty family", lambda s, l: s["gain_criterion"].pop("nonempty"))):
            with self.subTest(word):
                self.assertIn(word, self.errors(f))


if __name__ == "__main__":
    unittest.main()
