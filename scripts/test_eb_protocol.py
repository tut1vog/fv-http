#!/usr/bin/env python3
"""Tests of scripts/eb_protocol.py: the rules of review against every small case."""
import itertools, json, os, sys, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eb_protocol as E

P = E.load(E.DIR + "protocol.json")
YES = [{"id": "r", "w": [[0, 10], [10, 20]], "r": [[0, 4], [4, 10]], "assoc": []}]
NO = [{"id": "r", "w": [[0, 10], [10, 20]], "r": [[0, 10], [10, 20]], "assoc": []}]


def system(f, c, q):
    return {"id": f"{f}{c}{q}", "holds": {"F": f}, "c": c, "complete": {"basis": "construction"}, "runs": YES if q else NO}


KINDS = [system(*x) for x in itertools.product((True, False), repeat=3)]
WORLDS = [list(w) for n in range(len(KINDS) + 1) for w in itertools.combinations(KINDS, n)]          # every set of systems, up to equal ones


def ask(world):
    return E.entailments(["F"], True, world, "Q-CROSS", False)


class Entailment(unittest.TestCase):
    def test_laws(self):
        for w in WORLDS:
            a = ask(w)
            if a["F=>Q"] == "YES":                       # an unconditional explanation is one under every satisfiable condition
                self.assertIn(a["F&C=>Q"], ("YES", "EMPTY"))
            if a["F&C=>Q"] == "YES" and a["F=>C"] == "YES":          # both burdens together give the unconditional one
                self.assertEqual(a["F=>Q"], "YES")

    def test_no_burden_replaces_another(self):
        seen = {tuple(ask(w).values()) for w in WORLDS}
        for want in [("NO", "YES", "NO"), ("NO", "NO", "YES"), ("YES", "YES", "NO"), ("NO", "EMPTY", "NO")]:
            self.assertIn(want, seen)

    def test_the_two_claims_have_different_burdens(self):
        """Two witnesses refute sufficiency whatever is missing from the list; agreement
        of the list shows nothing unless the list covers the world."""
        misled = 0
        for w in WORLDS:
            for n in range(len(w) + 1):
                for listed in itertools.combinations(w, n):
                    part, all_ = ask(list(listed))["F=>Q"], ask(w)["F=>Q"]
                    if len({E.J.truth(s, E.J.QUESTIONS["Q-CROSS"]) for s in listed if s["holds"]["F"]}) == 2:
                        self.assertEqual(all_, "NO")
                    misled += part == "YES" and all_ == "NO"
        self.assertGreater(misled, 0)


STATES = [(None, "NONE", None)] + [(True, k, s) for k in ("SUFFICIENT", "INSUFFICIENT") for s in ("JUDGEMENT", "REVIEWED", "DISPUTED")] + [(True, "NONE", None)]


class Interval(unittest.TestCase):
    def test_joint_bounds_are_sound(self):
        """If every reviewed claim of either coder is right about that coder's own
        premises, the number of conclusions sufficient for both is at least the
        lower bound, and the number sufficient for one at most the upper."""
        for rows in itertools.product(itertools.product(STATES, repeat=2), repeat=2):
            lo, hi, both, either = E.joint(rows)
            self.assertTrue(0 <= lo <= hi <= either and both <= either)
            can = lambda r: [False] if r[0] is None or r[1:] == ("INSUFFICIENT", "REVIEWED") else [True] if r[1:] == ("SUFFICIENT", "REVIEWED") else [True, False]
            for truth in itertools.product(*[itertools.product(can(a), can(b)) for a, b in rows]):
                self.assertLessEqual(lo, sum(a and b for a, b in truth))
                self.assertGreaterEqual(hi, sum(a or b for a, b in truth))

    def test_review_and_disagreement_are_opposite(self):
        steps = [[l, h, 3] for h in range(4) for l in range(h + 1)]
        for a, b in itertools.product(steps, repeat=2):
            self.assertEqual(E.legal(a, b, "REVIEW"), E.legal(b, a, "DISAGREEMENT"))
            if E.legal(a, b, "REVIEW") and E.legal(a, b, "DISAGREEMENT"):
                self.assertEqual(a, b)


class Material(unittest.TestCase):
    def test_salt_hides_the_order(self):
        a, b = E.order(b"one" * 8), E.order(b"two" * 8)
        self.assertEqual(sorted(a), sorted(b))
        self.assertNotEqual(a, b)

    def test_the_package_has_every_quotation_and_nothing_else(self):
        p, M = E.package(b"synthetic", 2), E.pilot.material()
        got = sorted(q["quote"] for i in p["items"] for q in i["quotations"])
        self.assertEqual(got, sorted(f["quote"] for i in E.order(b"synthetic") for f in M[i]["pool"]))
        self.assertEqual(E.leaks(p, E.withheld()), [])

    def test_segmentation_does_not_group(self):
        p = E.package(b"synthetic", 1)
        self.assertNotIn("items", p)
        self.assertEqual(E.leaks(p, E.withheld()), [])

    def test_guide_leak_is_found(self):
        self.assertEqual(E.guide_leaks("例如 EU-39 与 Varnish"), ["EU-39", "Varnish"])

    def test_the_guide_has_every_value_a_coder_needs(self):
        text = E.read_guide()
        for v in list(P["certainty"]) + list(P["reasons"]):
            self.assertIn(f"`{v}`", text)


class Agreement(unittest.TestCase):
    def test_exact_interval(self):
        self.assertEqual(E.binom_ci(0, 0), None)
        self.assertEqual(E.binom_ci(10, 10), [0.692, 1.0])
        self.assertEqual(E.binom_ci(0, 10), [0.0, 0.308])
        self.assertEqual(E.binom_ci(5, 10), [0.187, 0.813])

    def test_kappa(self):
        self.assertIsNone(E.compare([(1, 1)] * 4)["kappa"])          # one category: agreement says nothing beyond chance
        self.assertEqual(E.compare([(1, 1), (0, 0)])["kappa"], 1.0)
        self.assertEqual(E.compare([(1, 0), (0, 1)])["kappa"], -1.0)

    def test_real_coding_agrees_with_itself(self):
        for c in E.codings().values():
            v = E.view(c)
            a = E.agreement(P, v, v)
            self.assertEqual((a["FACT"]["only_first"], a["UNIT"]["only_first"]), (0, 0))
            for q in E.eb.TARGETS:
                self.assertEqual(a["CONCLUSION"][q]["n"], a["CONCLUSION"][q]["agree"])

    def test_a_missing_unit_widens_the_bounds(self):
        v = E.view(E.codings()["main"])
        w = {**v, "units": [u for u in v["units"] if u["id"] != "EU-39"]}
        a = E.agreement(P, v, w)
        self.assertEqual(a["UNIT"]["only_first"], 1)
        self.assertEqual(a["BOUNDS"]["Q-END"], [0, 3, 2, 3])


class Real(unittest.TestCase):
    def test_nothing_is_reviewed_yet(self):
        for c in E.codings().values():
            self.assertTrue(all(E.state(c, x) == "JUDGEMENT" for x in c.l["claims"]))

    def test_any_change_of_the_material_voids_the_layer(self):
        b, l = E.load(E.PARTS["main"]), E.load(E.DIR + "layer-main.json")
        b = json.loads(json.dumps(b))
        b["raw"]["facts"][10]["statement"] += "。"
        self.assertEqual({e for e, _ in E.check_layer(P, E.Coding(b, l))}, {"LAYER"})


if __name__ == "__main__":
    unittest.main()
