#!/usr/bin/env python3
"""Tests of scripts/jd_eval.py: the state rules by exhaustion over small cases,
and what the rehearsal must show (docs/jd-v1.md sections 4 and 6)."""
import contextlib, copy, io, itertools, json, os, sys, tempfile, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import jd_eval as J

UNITS = [(q, a, full) for q in (True, False, None) for a, full in
         [("SAFE", True), ("UNSAFE", True), ("UNSAFE", False), ("UNKNOWN", True), ("UNKNOWN", False), (J.ABSENT, False), (J.PROVED, False)]]


def small(k=3):
    """Every case with at most k admitted units."""
    for scope, label in itertools.product((True, False), (None, True, False)):
        for n in range(k + 1):
            for ex in itertools.combinations_with_replacement(UNITS, n):
                yield scope, label, list(ex)


def conditions(a):
    """The states of the research plan read as conditions, before any precedence."""
    v, rep = a["verdicts"], a["representation"]
    return {n for n, c in {
        "INSUFFICIENT_EVIDENCE": a["evidence"] != "SETTLED", "OUT_OF_SCOPE": a["scope"] == "OUT",
        "NO_KNOWN_REPRESENTATION": rep == "NONE_KNOWN", "PROVED_UNREPRESENTABLE": rep == "NONE_PROVED",
        "NO_VERDICT": v["unknown"] > 0, "DIVERGENT_EXPLANATIONS": v["agree"] > 0 and v["contrary"] > 0,
        "CONTRADICTED": v["contrary"] > 0 and not v["agree"], "STRONGLY_EXPLAINED": J.strong_formula(a)}.items() if c}


RIGHT = {True: "UNSAFE", False: "SAFE"}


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
            if label is not None and all(q is not None and full and a == RIGHT[q] for q, a, full in ex):
                a = J.axes(scope, label, ex)
                self.assertEqual(J.strong_formula(a), a["evidence"] == "SETTLED")

    def test_settled_failure_is_a_fault_of_the_candidate(self):
        """The finite instance of MTEval.settled_not_strong_fault."""
        for scope, label, ex in small():
            a = J.axes(scope, label, ex)
            if a["evidence"] == "SETTLED" and not J.strong_formula(a):
                self.assertTrue(any(v != RIGHT[q] for q, v, _ in ex))

    def test_strong_needs_every_run_represented(self):
        for c in small():
            if J.primary(J.axes(*c)) == "STRONGLY_EXPLAINED":
                self.assertTrue(all(full for _, _, full in c[2]) and None not in {q for q, _, _ in c[2]})


class Rehearsal(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.suite = J.load(J.SUITE)
        cls.res = J.rehearse(cls.suite)["candidates"]

    def target(self, cand, q="Q-CROSS"):
        return self.res[cand].get("targets", self.res[cand].get("diagnostics"))[q]

    def cases(self, cand, q="Q-CROSS"):
        return self.target(cand, q)["cases"]

    def test_recorded(self):
        with open(J.RESULTS, encoding="utf-8") as f:
            self.assertEqual(f.read(), J.dump(J.rehearse(self.suite)))

    def test_gates(self):
        """A candidate that fails a gate has diagnostics and no score (docs/phase-2.md section 4)."""
        bad = {k for k, r in self.res.items() if r["status"] != "ADMITTED"}
        self.assertEqual(bad, {"LOOKUP", "LEAK"})
        for k, r in self.res.items():
            self.assertEqual(("targets" in r, "diagnostics" in r), (k not in bad, k in bad), k)

    def test_sound_candidate(self):
        c = self.target("HOP")["conformity"]
        self.assertFalse(any(c[p][k] for p in ("pool", "sealed") for k in ("missed", "false_alarm", "unknown", "unrepresented")))
        self.assertEqual([k for k, s in self.cases("HOP").items() if s == "STRONGLY_EXPLAINED"], ["S01", "S03", "S04", "S05", "S13", "S16", "S17"])
        self.assertEqual(self.cases("HOP")["S02"], "INSUFFICIENT_EVIDENCE")      # it diverges there, and is right to

    def errors(self, cand, q):
        c = self.target(cand, q)["conformity"]
        return sum(c[p][k] for p in ("pool", "sealed") for k in ("missed", "false_alarm", "unknown", "unrepresented"))

    def test_two_main_targets(self):
        """Only the candidate with one predicate for each main target meets both."""
        ok = {k for k, r in self.res.items() if r["status"] == "ADMITTED" and not any(self.errors(k, q) for q in J.MAIN)}
        self.assertEqual(ok, {"PAIR"})
        early_close = {"w": [[0, 14]], "r": [[0, 4]], "assoc": [0]}
        self.assertEqual((J.q_end(early_close), J.q_cross(early_close)), (True, False))

    def test_can_and_did(self):
        """The same two executions: as reports they settle nothing, as one system that can do both they do."""
        ev = {c["id"]: J.evidence(c) for c in self.suite["cases"]}
        self.assertEqual((ev["S12"]["Q-ASSOC"], ev["S14"]["Q-ASSOC"]), ("SETTLED", "UNSETTLED"))

    def test_unit_answer(self):
        """The verdict and the cover are kept apart: one unsafe run settles the first only."""
        for a, w in ((["SAFE", "UNSAFE"], ("UNSAFE", True)), (["SAFE", "UNKNOWN"], ("UNKNOWN", True)), (["SAFE", J.ABSENT], ("UNKNOWN", False)),
                     ([J.PROVED], (J.PROVED, False)), ([J.PROVED, J.ABSENT], (J.ABSENT, False)), ([J.PROVED, "SAFE"], ("UNKNOWN", False)),
                     (["SAFE"], ("SAFE", True)), ([J.ABSENT, "UNSAFE"], ("UNSAFE", False))):
            self.assertEqual(J.unit_answer(a), w, a)
        self.assertRaises(ValueError, J.unit_answer, [])

    def test_a_witness_does_not_hide_missing_representations(self):
        """S13: one system, runs that violate and one that does not; EXCLUDER represents the former only."""
        self.assertEqual(self.cases("EXCLUDER")["S13"], "PARTIALLY_REPRESENTED")
        self.assertIn("S13", self.target("EXCLUDER")["strong_formula_only"])
        full = J.score(self.suite, J.answers_of(J.cand_excluder, self.suite))["targets"]["Q-CROSS"]["cases"]
        u = next(c for c in full if c["case"] == "S13")["units"][0]
        self.assertEqual((u["answer"], u["represented"], u["runs"], u["runs_complete"]["basis"]), ("UNSAFE", 2, 3, "construction"))

    def test_incomplete_runs_settle_only_the_positive(self):
        ev = {c["id"]: J.evidence(c) for c in self.suite["cases"]}
        self.assertEqual([ev[c]["Q-CROSS"] for c in ("S15", "S16", "S17")], ["RUNS_INCOMPLETE", "SETTLED", "SETTLED"])
        self.assertEqual(self.target("HOP")["figures"]["strong_runs_incomplete"], 1)

    def test_representation_needs_evidence(self):
        real = {**self.suite, "kind": "evaluation"}
        a = J.answers_of(J.cand_hop, real)
        self.assertEqual(J.score(real, a)["status"], "REFUSED")
        a = {k: {**v, "system": "C", "ref": "M.t"} for k, v in a["answers"].items()}
        self.assertEqual(J.score(real, {"answers": a})["status"], "ADMITTED")

    def test_every_wrong_candidate_is_found(self):
        t = lambda k, p: self.target(k)["conformity"][p]
        for k in ("ALWAYS-UNSAFE", "ALWAYS-SAFE", "ALWAYS-UNKNOWN", "EXCLUDER"):
            self.assertFalse(t(k, "sealed")["discriminates"], k)
        self.assertTrue(t("COUNT", "sealed")["wrong_merged"] and not t("COUNT", "sealed")["wrong_separated"])
        self.assertTrue(t("END", "sealed")["wrong_separated"] and not t("END", "sealed")["wrong_merged"])
        self.assertFalse(t("LOOKUP-MOVED", "pool")["unknown"])                   # perfect on what it has seen
        self.assertGreater(t("LOOKUP-MOVED", "sealed")["unknown"], 0)

    def test_a_sample_does_not_prove_sufficiency(self):
        """JD-F01.  Only a merged pair decides the cause by itself."""
        cause = lambda k, **s: J.score(self.suite, {**J.answers_of(J.CANDIDATES[k], self.suite), **s})["targets"]["Q-CROSS"]["conformity"]["cause"]
        self.assertEqual([cause("HOP"), cause("COUNT"), cause("END")], [None, "OBSERVATION_INSUFFICIENT", "UNDETERMINED"])
        claim = {"sufficient": {"Q-CROSS": "M.t"}}
        self.assertEqual([cause("HOP", **claim), cause("COUNT", **claim), cause("END", **claim)], [None, "SUFFICIENCY_CLAIM_REFUTED", "PREDICATE"])

    def test_the_sample_can_miss_a_merge(self):
        """An observation that merges two executions of the domain, on a sample where it merges none."""
        big = lambda x: x["w"][-1][1] - x["w"][0][0] > 10 ** 6
        cand = lambda x, _: ("*", "SAFE") if big(x) else J.cand_end(x, _)
        self.assertEqual(J.score(self.suite, J.answers_of(cand, self.suite))["targets"]["Q-CROSS"]["conformity"]["merged_observations"], 0)
        a = {"w": [[0, 10 ** 7]], "r": [[0, 10 ** 7]]}
        b = {"w": [[0, 10 ** 7]], "r": [[0, 4], [4, 10 ** 7]]}
        self.assertEqual((cand(a, None)[0], J.q_cross(a)), (cand(b, None)[0], not J.q_cross(b)))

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

class Refusals(unittest.TestCase):
    """JD-F02, JD-F03: every malformed input is refused with its reason, none raises."""
    def setUp(self):
        self.suite = copy.deepcopy(J.load(J.SUITE))
        self.sub = J.answers_of(J.cand_hop, self.suite)

    def refused(self, part, word):
        r = J.score(self.suite, self.sub)
        self.assertEqual((r["status"], r.get("part")), ("REFUSED", part), word)
        self.assertTrue(any(word in x for x in r["reasons"]), (word, r["reasons"]))
        self.assertFalse({"targets", "diagnostics"} & set(r))

    def test_empty_unit(self):
        """The case the review reproduced: one unit, no run, a negative label, no answer."""
        self.suite["cases"] = [{"id": "E", "scope": True, "premises": [], "labels": {"Q-CROSS": False}, "units": [{"id": "u", "runs": [], "holds": {}}]}]
        self.sub = {"answers": {}}
        self.refused("suite", "no execution, and no proof")
        self.suite["cases"][0]["units"][0]["unreachable"] = {"ref": "M.t"}
        self.assertEqual(J.evidence(self.suite["cases"][0]), {"Q-CROSS": "NO_UNIT"})      # not SETTLED, not SAFE

    def test_no_writes(self):
        """JDC-F04: as in JDDomain, an execution that writes nothing is in the domain; it reads nothing
        (JDDomain.no_writes) and no question holds of it (JDDomain.none_read). This is one execution with
        no message, not a system with no execution (a unit with no run, test_empty_unit)."""
        x = {"w": [], "r": [], "assoc": []}
        self.assertEqual(J.check_run(x), [])
        self.assertEqual({k: q(x) for k, q in J.QUESTIONS.items()}, dict.fromkeys(J.QUESTIONS, False))
        self.assertEqual(J.check_run({**x, "r": [[0, 4]]}), ["r reads where nothing was written"])
        self.assertEqual(J.check_run({**x, "assoc": [0]}), ["assoc names a message that was not written"])
        self.assertEqual(J.check_run(J.move(x)), [])

    def test_label_facts(self):
        """JD-F09: label_facts of the wrong type is refused, not a TypeError."""
        for v in (None, {"a": 1}, [{}], ["f", "f"], "f"):
            self.suite["cases"][0]["label_facts"] = v
            self.refused("suite", "label_facts is not a list of distinct names")

    def test_types(self):
        """JD-F09: any value of a wrong type, anywhere in the first case or in an answer, is refused without raising."""
        bad = [None, {}, "x", 1, True, [], [None], [{}], [[]]]

        def paths(x, p=()):
            yield p
            if isinstance(x, dict):
                for k, v in x.items():
                    yield from paths(v, p + (k,))
            elif isinstance(x, list):
                for i, v in enumerate(x[:2]):
                    yield from paths(v, p + (i,))

        def put(x, p, v):
            x = copy.deepcopy(x)
            y = x
            for k in p[:-1]:
                y = y[k]
            y[p[-1]] = v
            return x
        for p in [("cases", 0) + q for q in paths(self.suite["cases"][0]) if q]:
            for v in bad:
                J.check_suite(put(self.suite, p, v))
        k = next(iter(self.sub["answers"]))
        for p in [("answers", k) + q for q in paths(self.sub["answers"][k]) if q]:
            for v in bad:
                self.assertIn(J.score(self.suite, put(self.sub, p, v))["status"], ("REFUSED", "NOT_ADMITTED", "ADMITTED"))

    def test_suite(self):
        C = lambda s: s["cases"][0]
        U = lambda s: C(s)["units"][0]
        X = lambda s: U(s)["runs"][0]
        for word, f in (
                ("id S02 is used 2 times", lambda s: C(s).update(id="S02")),
                ("id swallow is used 2 times", lambda s: U(s).update(id="swallow")),
                ("id split is used 2 times", lambda s: U(s)["runs"].append(copy.deepcopy(X(s)))),
                ("list of objects with an id", lambda s: C(s).pop("units")),
                ("list of objects with an id", lambda s: U(s).pop("runs")),
                ("scope", lambda s: C(s).pop("scope")), ("scope", lambda s: C(s).update(scope=1)),
                ("labels", lambda s: C(s).update(labels={"Q-CROSS": "yes"})), ("labels", lambda s: C(s).update(labels={"Q-X": True})),
                ("not registered", lambda s: C(s)["premises"].append("p99")), ("holds", lambda s: U(s)["holds"].pop("p1")),
                ("ground of the label", lambda s: C(s).update(label_facts=["p1"])),
                ("complete", lambda s: U(s).update(complete={"basis": "guess"})), ("complete", lambda s: U(s).update(complete={"basis": "theorem"})),
                ("unreachable", lambda s: U(s).update(unreachable={"ref": "M.t"})),
                ("a report is one execution", lambda s: U(s)["runs"].append({**X(s), "id": "other"})),
                ("r is not a list", lambda s: X(s).pop("r")), ("w is not a list", lambda s: X(s).update(w=[[0, "9"]])),
                ("w is not a list", lambda s: X(s).update(w=[[0, True]])), ("reversed", lambda s: X(s).update(r=[[0, 0]])),
                ("overlaps", lambda s: X(s).update(r=[[0, 6], [4, 9]])), ("gap", lambda s: X(s).update(w=[[0, 4], [6, 20]])),
                ("ends after w", lambda s: X(s).update(r=[[0, 21]])), ("reads where nothing was written", lambda s: X(s).update(w=[])),
                ("not written", lambda s: X(s).update(assoc=[5])), ("assoc repeats", lambda s: X(s).update(assoc=[0, 0]))):
            with self.subTest(word):
                self.suite = copy.deepcopy(J.load(J.SUITE))
                f(self.suite)
                self.refused("suite", word)

    def test_submission(self):
        good, first = copy.deepcopy(self.sub), next(iter(self.sub["answers"]))
        for word, bad in (("no answer", None), ("not an object", 3), ("no obs", {"verdict": "SAFE"}), ("obs is neither", {"obs": 1, "verdict": "SAFE"}),
                          ("verdict", {"obs": "a"}), ("verdict", {"obs": "a", "verdict": "OK"}), ("verdict", {"obs": "a", "verdict": {"Q-X": "SAFE"}}),
                          ("verdict", {"obs": "a", "verdict": {"Q-END": ["SAFE"]}}), ("verdict", {"obs": "a", "verdict": ["SAFE"]}),
                          ("without ref", {"obs": None, "verdict": "SAFE", "absent": "proved"}),
                          ("has an observation", {"obs": "a", "verdict": "SAFE", "absent": "proved", "ref": "M.t"})):
            with self.subTest(word):
                self.sub = copy.deepcopy(good)
                self.sub["answers"][first] = bad
                self.refused("submission", word)
        for word, bad in (("not an object with answers", {}), ("sufficient", {**good, "sufficient": {"Q-X": "M.t"}}),
                          ("no question that was asked", {"answers": {**good["answers"], "extra": {"obs": None, "verdict": "SAFE"}}})):
            self.sub = bad
            self.refused("submission", word)

    def test_repeated_key(self):
        """json keeps the last of two equal keys; the loader refuses them."""
        self.assertRaises(ValueError, json.loads, '{"a": 1, "a": 2}', object_pairs_hook=J.distinct)

    def test_command_line(self):
        with tempfile.TemporaryDirectory() as d:
            f = os.path.join(d, "answers.json")
            for text, code, status in ((json.dumps(self.sub), 0, "ADMITTED"), ('{"answers": {}, "answers": {}}', 1, "REFUSED"), ("{", 1, "REFUSED")):
                with open(f, "w", encoding="utf-8") as g:
                    g.write(text)
                with contextlib.redirect_stdout(io.StringIO()) as out:
                    self.assertEqual(J.main(["score", J.SUITE, f]), code)
                self.assertEqual(json.loads(out.getvalue())["status"], status)


if __name__ == "__main__":
    unittest.main()
