#!/usr/bin/env python3
"""Tests of scripts/jd_eval.py: the state rules by exhaustion over small cases,
and what the rehearsal must show (docs/jd-v1.md sections 4 and 6)."""
import copy, itertools, os, sys, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import jd_eval as J

ANS = ["SAFE", "UNSAFE", "UNKNOWN", J.ABSENT, J.PROVED]


def small(k=3):
    """Every case with at most k admitted units."""
    for scope, label in itertools.product((True, False), (None, True, False)):
        for n in range(k + 1):
            for ex in itertools.combinations_with_replacement(list(itertools.product((True, False), ANS)), n):
                yield scope, label, list(ex)


def conditions(a):
    """The eight states of the research plan read as conditions, before any precedence."""
    v, rep = a["verdicts"], a["representation"]
    return {n for n, c in {
        "INSUFFICIENT_EVIDENCE": a["evidence"] != "SETTLED", "OUT_OF_SCOPE": a["scope"] == "OUT",
        "NO_KNOWN_REPRESENTATION": rep == "NONE_KNOWN", "PROVED_UNREPRESENTABLE": rep == "NONE_PROVED",
        "NO_VERDICT": v["unknown"] > 0, "DIVERGENT_EXPLANATIONS": v["agree"] > 0 and v["contrary"] > 0,
        "CONTRADICTED": v["contrary"] > 0 and not v["agree"], "STRONGLY_EXPLAINED": J.strong_formula(a)}.items() if c}


class States(unittest.TestCase):
    def test_total_and_single(self):
        self.assertEqual({J.primary(J.axes(*c)) for c in small()}, set(J.PRIMARY))      # total; every state is reached

    def test_eight_conditions_cover_but_overlap(self):
        sets = [conditions(J.axes(*c)) for c in small()]
        self.assertTrue(all(sets))
        for pair in [("INSUFFICIENT_EVIDENCE", "NO_KNOWN_REPRESENTATION"), ("INSUFFICIENT_EVIDENCE", "DIVERGENT_EXPLANATIONS"),
                     ("INSUFFICIENT_EVIDENCE", "STRONGLY_EXPLAINED"), ("NO_VERDICT", "DIVERGENT_EXPLANATIONS")]:
            self.assertTrue(any(set(pair) <= s for s in sets), pair)

    def test_strong(self):
        for c in small():
            a = J.axes(*c)
            if J.primary(a) == "STRONGLY_EXPLAINED":
                self.assertTrue(J.strong_formula(a) and J.weak(a))
            elif J.strong_formula(a):                       # the formula holds by excluding or missing evidence only
                self.assertTrue(a["scope"] == "OUT" or a["evidence"] != "SETTLED" or a["representation"] == "PARTIAL")

    def test_right_everywhere_means_strong_iff_settled(self):
        """The finite instance of MTAdmit.strong_derived."""
        for scope, label, ex in small():
            if label is not None and all(a == ("UNSAFE" if q else "SAFE") for q, a in ex):
                a = J.axes(scope, label, ex)
                self.assertEqual(J.strong_formula(a), a["evidence"] == "SETTLED")

    def test_settled_failure_is_a_fault_of_the_candidate(self):
        """The finite instance of MTEval.settled_not_strong_fault."""
        for scope, label, ex in small():
            a = J.axes(scope, label, ex)
            if a["evidence"] == "SETTLED" and not J.strong_formula(a):
                self.assertTrue(any(v != ("UNSAFE" if q else "SAFE") for q, v in ex))


class Rehearsal(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.suite = J.load(J.SUITE)
        cls.res = J.rehearse(cls.suite)["candidates"]

    def cases(self, cand, q="Q-CROSS"):
        return self.res[cand]["targets"][q]["cases"]

    def test_recorded(self):
        with open(J.RESULTS, encoding="utf-8") as f:
            self.assertEqual(f.read(), J.dump(J.rehearse(self.suite)))

    def test_gates(self):
        self.assertEqual({k for k, r in self.res.items() if not r["admissible"]}, {"LOOKUP", "LEAK"})

    def test_sound_candidate(self):
        c = self.res["HOP"]["targets"]["Q-CROSS"]["conformity"]
        self.assertFalse(any(c[p][k] for p in ("pool", "sealed") for k in ("missed", "false_alarm", "unknown", "unrepresented")))
        self.assertEqual([k for k, s in self.cases("HOP").items() if s == "STRONGLY_EXPLAINED"], ["S01", "S03", "S04", "S05", "S13"])
        self.assertEqual(self.cases("HOP")["S02"], "INSUFFICIENT_EVIDENCE")      # it diverges there, and is right to

    def errors(self, cand, q):
        c = self.res[cand]["targets"][q]["conformity"]
        return sum(c[p][k] for p in ("pool", "sealed") for k in ("missed", "false_alarm", "unknown", "unrepresented"))

    def test_two_main_targets(self):
        """Only the candidate with one predicate for each main target meets both."""
        ok = {k for k, r in self.res.items() if r["admissible"] and not any(self.errors(k, q) for q in J.MAIN)}
        self.assertEqual(ok, {"PAIR"})
        early_close = {"w": [[0, 14]], "r": [[0, 4]], "assoc": [0]}
        self.assertEqual((J.q_end(early_close), J.q_cross(early_close)), (True, False))

    def test_can_and_did(self):
        """The same two executions: as reports they settle nothing, as one system that can do both they do."""
        ev = {c["id"]: J.evidence(c) for c in self.suite["cases"]}
        self.assertEqual((ev["S12"]["Q-ASSOC"], ev["S14"]["Q-ASSOC"]), ("SETTLED", "UNSETTLED"))

    def test_unit_answer(self):
        for a, w in ((["SAFE", "UNSAFE"], "UNSAFE"), (["SAFE", "UNKNOWN"], "UNKNOWN"), (["SAFE", J.ABSENT], J.ABSENT),
                     ([J.PROVED], J.PROVED), ([J.PROVED, "SAFE"], J.ABSENT), (["SAFE"], "SAFE"), ([J.ABSENT, "UNSAFE"], "UNSAFE")):
            self.assertEqual(J.unit_answer(a), w, a)

    def test_representation_needs_evidence(self):
        real = {**self.suite, "kind": "evaluation"}
        a = J.answers_of(J.cand_hop, real)
        self.assertFalse(J.score(real, a)["gates"]["complete"]["ok"])
        self.assertTrue(J.score(real, {k: {**v, "system": "C", "ref": "M.t"} for k, v in a.items()})["admissible"])

    def test_every_wrong_candidate_is_found(self):
        t = lambda k, p: self.res[k]["targets"]["Q-CROSS"]["conformity"][p]
        for k in ("ALWAYS-UNSAFE", "ALWAYS-SAFE", "ALWAYS-UNKNOWN", "EXCLUDER"):
            self.assertFalse(t(k, "sealed")["discriminates"], k)
        self.assertTrue(t("COUNT", "sealed")["fault_abstraction"] and not t("COUNT", "sealed")["fault_predicate"])
        self.assertTrue(t("END", "sealed")["fault_predicate"] and not t("END", "sealed")["fault_abstraction"])
        self.assertFalse(t("LOOKUP-MOVED", "pool")["unknown"])                   # perfect on what it has seen
        self.assertGreater(t("LOOKUP-MOVED", "sealed")["unknown"], 0)

    def test_defects_are_not_charged(self):
        for k in self.res:
            self.assertEqual([self.cases(k)[c] for c in ("S08", "S10", "S11")], ["INSUFFICIENT_EVIDENCE"] * 3)

    def test_questions_do_not_move(self):
        for x in J.sealed("t", 500):
            for n, q in J.QUESTIONS.items():
                self.assertEqual(q(x), q(J.move(x)), n)

    def test_answers_do_not_reach_the_candidate(self):
        for q in J.export(self.suite):
            self.assertEqual(set(q), {"id", "w", "r", "assoc"})

    def test_incomplete_answers(self):
        a = J.answers_of(J.cand_hop, self.suite)
        for bad in (None, {"obs": None, "verdict": "SAFE", "absent": "proved"}, {"obs": 1, "verdict": "SAFE"}, {"obs": "a", "verdict": {"Q-X": "SAFE"}}, {"obs": "a", "verdict": "OK"}):
            b = copy.deepcopy(a)
            b[next(iter(b))] = bad
            r = J.score(self.suite, b)
            self.assertFalse(r["admissible"])
            self.assertEqual(r["targets"], {})


if __name__ == "__main__":
    unittest.main()
