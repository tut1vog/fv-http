#!/usr/bin/env python3
"""Tests of scripts/eb_protocol.py: the rules of review against every small case."""
import copy, itertools, json, os, random, sys, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eb_protocol as E

P = E.PROTOCOL
YES = [{"id": "r", "w": [[0, 10], [10, 20]], "r": [[0, 4], [4, 10]], "assoc": []}]
NO = [{"id": "r", "w": [[0, 10], [10, 20]], "r": [[0, 10], [10, 20]], "assoc": []}]


def system(f, c, q):
    return {"id": f"{f}{c}{q}", "holds": {"F": f}, "c": c, "complete": {"basis": "construction"}, "runs": YES if q else NO}


KINDS = [system(*x) for x in itertools.product((True, False), repeat=3)]
WORLDS = [list(w) for n in range(len(KINDS) + 1) for w in itertools.combinations(KINDS, n)]          # every set of systems, up to equal ones


def ask(world, want=True):
    return E.entailments(["F"], want, world, "Q-CROSS", False)


class Entailment(unittest.TestCase):
    def test_laws(self):
        for w in WORLDS:
            a = ask(w)
            if a["F=>Q"] == "YES":                       # an unconditional explanation is one under every satisfiable condition
                self.assertIn(a["F&C=>Q"], ("YES", "EMPTY"))
            if a["F&C=>Q"] == "YES" and a["F=>C"] == "YES":          # both burdens together give the unconditional one
                self.assertEqual(a["F=>Q"], "YES")

    def test_unknown_is_exactly_what_the_missing_executions_could_change(self):
        """A system without a violation whose executions are not all listed may turn
        out either way.  An answer is given if and only if it is the same however
        all of them turn out; so incompleteness alone never refutes (EB-F11)."""
        seen = set()
        for w in WORLDS:
            quiet = [i for i, s in enumerate(w) if s["runs"] is NO]
            for n in range(len(quiet) + 1):
                for open_ in itertools.combinations(quiet, n):
                    part = [{k: v for k, v in s.items() if k != "complete"} if i in open_ else s for i, s in enumerate(w)]
                    ends = [[{**s, "runs": YES} if i in more else s for i, s in enumerate(w)] for m in range(n + 1) for more in itertools.combinations(open_, m)]
                    for want in (True, False):
                        got, all_ = ask(part, want), [ask(e, want) for e in ends]
                        for k, v in got.items():
                            could = {a[k] for a in all_}
                            self.assertEqual(v, could.pop() if len(could) == 1 else "UNKNOWN")
                            seen.add((want, v))
        self.assertEqual(len(seen), 8)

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
        for v in list(P["certainty"]) + [r for r in P["reasons"] if r != "EXC_STATED"]:          # that one is for coders who had excerpts only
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

    def shuffled(self, v, rnd):
        out = {k: rnd.sample(x, len(x)) for k, x in v.items()}
        out["units"] = [{**u, "facts": rnd.sample(sorted(u["facts"]), len(u["facts"]))} for u in out["units"]]
        return out

    def pairs_of_codings(self):
        """Codings that differ, with facts and units that cannot be told apart."""
        a = E.view(E.codings()["main"])
        b, d = copy.deepcopy(a), copy.deepcopy(a)
        for i, f in enumerate(b["facts"]):
            f["certainty"], f["about"] = ("GENERALISED" if i % 3 == 0 else f["certainty"]), ("ORDER" if i % 7 == 0 else f["about"])
        b["units"] = b["units"][1:]
        d["facts"] += [{**f, "id": f["id"] + "x", "asserts": not f["asserts"], "about": "ORDER"} for f in d["facts"][::4]]     # one quotation, two readings
        d["units"] += [{**u, "id": u["id"] + "x", "scope": not u["scope"]} for u in d["units"][::5]]                           # two units on the same facts
        return [(a, b), (a, d), (b, d), (d, d)]

    def test_the_order_of_the_records_does_not_matter(self):
        rnd = random.Random(12)
        for a, b in self.pairs_of_codings():
            want = E.agreement(P, a, b)
            for _ in range(3):
                self.assertEqual(E.agreement(P, self.shuffled(a, rnd), self.shuffled(b, rnd)), want)

    def test_the_two_codings_are_exchangeable(self):
        def swap(x):
            if isinstance(x, dict):
                name = {"first": "second", "second": "first", "only_first": "only_second", "only_second": "only_first"}
                return {name.get(k, k): swap(v) for k, v in x.items()}
            return x
        for a, b in self.pairs_of_codings():
            self.assertEqual(E.agreement(P, b, a), swap(E.agreement(P, a, b)))

    def test_what_is_compared_does_not_decide_the_matching(self):
        """The defect of EB-F12: two facts of one quotation, listed in either order."""
        f = lambda i, about: {"id": i, "at": "S", "quote": "the reader keeps the rest of the message", "certainty": "DIRECT", "about": about, "asserts": True}
        u = lambda i, fs, v: {"id": i, "facts": set(fs), "scope": True, "value": dict.fromkeys(E.eb.TARGETS, v), "claim": dict.fromkeys(E.eb.TARGETS, ("NONE", None)), "reason": dict.fromkeys(E.eb.TARGETS)}
        a = {"facts": [f("1", "FRAMING"), f("2", "ORDER")], "units": [u("U", "12", True), u("V", "12", None)]}
        for b in (a, {"facts": a["facts"][::-1], "units": a["units"][::-1]}):
            r = E.agreement(P, a, b)
            self.assertEqual(r["FACT"]["AMBIGUOUS_ALIGNMENT"], {"groups": 1, "first": 2, "second": 2, "pairs": 2})
            self.assertEqual((r["FACT"]["about"]["n"], r["FACT"]["about"]["range"], r["FACT"]["certainty"]["range"]), (0, [0.0, 1.0], [1.0, 1.0]))
            self.assertEqual(r["UNIT"]["AMBIGUOUS_ALIGNMENT"], {"groups": 1, "first": 2, "second": 2})
            self.assertEqual((r["CONCLUSION"]["Q-END"]["n"], r["CONCLUSION"]["Q-END"]["range"]), (0, [0.0, 1.0]))
            self.assertEqual(r["BOUNDS"]["Q-END"], [0, 2, 0, 2])

    def test_the_largest_matching_is_counted_not_assumed(self):
        """Against every subset of the pairs: all graphs of 3 and 3 records, sparse
        and lopsided ones of up to 4 and 2 (EB-F15)."""
        for n, m in [(3, 3), (4, 2), (2, 4), (1, 3)]:
            cells = list(itertools.product(range(n), range(m)))
            for k in range(1, len(cells) + 1):
                for part in itertools.combinations(cells, k):
                    fit = [set(x) for z in range(1, min(n, m) + 1) for x in itertools.combinations(part, z) if len({i for i, _ in x}) == len({j for _, j in x}) == z]
                    top = max(map(len, fit))
                    self.assertEqual(E.largest(part), top)
                    self.assertEqual(sorted(map(sorted, E.matchings(part))), sorted(sorted(x) for x in fit if len(x) == top))

    def crowd(self, n, m, joined):
        """Facts of one source; a pair is a candidate if and only if joined says so, all with one similarity."""
        pair = [(i, j) for i in range(n) for j in range(m) if joined(i, j)]
        side = lambda k, size: {"facts": [{"id": f"{k}{i}", "at": "S", "quote": str(i), "certainty": "DIRECT", "about": "ORDER", "asserts": i % 2 == 0} for i in range(size)], "units": []}
        return side("a", n), side("b", m), pair

    def compared(self, a, b, pair):
        linked = {frozenset((f"a{i}", f"b{j}")) for i, j in pair}
        was = E.align
        E.align = lambda x, y: E.tiers({(i, j): 1 for i, f in enumerate(x) for j, g in enumerate(y) if frozenset((f["id"], g["id"])) in linked})
        try:
            return E.agreement(P, a, b)["FACT"]
        finally:
            E.align = was

    def test_a_large_sparse_group_has_no_invented_partners(self):
        """The case of the review: 7 and 7 records, every pair through one record of
        either side, so at most two can be matched, not seven."""
        star = lambda i, j: i == 0 or j == 0
        for n, m, joined, want in [(7, 7, star, 2), (9, 4, star, 2), (7, 7, lambda i, j: True, 7), (8, 7, lambda i, j: i < 2 or j < 1, 3), (12, 12, lambda i, j: abs(i - j) < 2, 12)]:
            a, b, pair = self.crowd(n, m, joined)
            got = self.compared(a, b, pair)
            self.assertEqual((got["AMBIGUOUS_ALIGNMENT"]["pairs"], got["extraction"]), (want, E.rate(2 * want, n + m)))
            rnd = random.Random(15)
            for x, y in [(self.shuffled(a, rnd), self.shuffled(b, rnd)), (b, a)]:
                other = self.compared(x, y, pair)
                for k in ("extraction", "asserts"):
                    self.assertEqual(other[k], got[k])
        a, b, pair = self.crowd(7, 7, lambda i, j: True)
        self.assertIsNone(self.compared(a, b, pair)["asserts"]["range"])           # 5040 matchings: the range is not known, the number is
        a, b, pair = self.crowd(7, 7, star)
        self.assertEqual(self.compared(a, b, pair)["asserts"]["range"], [0.0, 1.0])

    def test_a_missing_unit_widens_the_bounds(self):
        v = E.view(E.codings()["main"])
        w = {**v, "units": [u for u in v["units"] if u["id"] != "EU-39"]}
        a = E.agreement(P, v, w)
        self.assertEqual(a["UNIT"]["only_first"], 1)
        self.assertEqual(a["BOUNDS"]["Q-END"], [0, 3, 2, 3])


def places(x, at=()):
    """Every place of a JSON value, with what is there."""
    yield at, x
    for k, v in x.items() if isinstance(x, dict) else enumerate(x) if isinstance(x, list) else []:
        yield from places(v, at + (k,))


class Form(unittest.TestCase):
    def test_a_value_of_another_type_is_an_error_not_a_crash(self):
        """Every place of the layer, given a value of each other type (EB-F13)."""
        b, l = E.load(E.PARTS["main"]), E.load(E.DIR + "layer-main.json")
        some, n = set(list(l["facts"])[:5]), 0
        for at, old in list(places(l)):
            if not at or at[0] == "facts" and len(at) > 1 and at[1] not in some:
                continue
            for new in ("false", 1, True, [], {}, None, 1.5):
                if type(new) is type(old):
                    continue
                x = l
                for k in at[:-1]:
                    x = x[k]
                x[at[-1]] = new
                if not E.checked(P, b, l)[1]:                      # a field that may be empty or a text
                    self.assertTrue(at[-1] in ("note", "otherwise", "rule", "condition", "argument") and type(new) in (str, type(None)), (at, new))
                x[at[-1]] = old
                n += 1
        self.assertGreater(n, 1000)


class Basis(unittest.TestCase):
    def test_a_change_of_the_rules_of_review_voids_it_and_another_rule_does_not(self):
        c = E.codings()["main"]
        was = [E.against(c, x) for x in c.l["claims"]]
        keep = dict(E.PROTOCOL)
        try:
            E.PROTOCOL["agreement"] = {}
            self.assertEqual([E.against(c, x) for x in c.l["claims"]], was)
            E.PROTOCOL["duties"] = {}
            self.assertFalse(set(was) & {E.against(c, x) for x in c.l["claims"]})
        finally:
            E.PROTOCOL.update(keep)

    def test_every_source_under_a_claim_counts_and_only_those(self):
        """Each source of the trial encoding gets a new version (EB-F10)."""
        c, l = E.codings()["main"], E.load(E.DIR + "layer-main.json")
        for n, s in enumerate(c.b["raw"]["sources"]):
            b = copy.deepcopy(c.b)
            b["raw"]["sources"][n]["text_sha256"] = "1" * 64
            d = E.Coding(b, l)
            for x in c.l["claims"]:
                u = c.units[x["unit"]]
                fs = c.closure(u["premises"] + u["conclusions"][x["target"]]["basis"])
                if s["id"] in {c.ids["report"][c.facts[f]["report"]]["source"] for f in fs if c.facts[f]["report"]}:
                    self.assertNotEqual(E.against(d, x), E.against(c, x))
        changed = lambda i: sum(E.against(E.Coding({**c.b, "raw": {**c.b["raw"], "sources": [{**s, "text_sha256": "1" * 64} if s["id"] == i else s for s in c.b["raw"]["sources"]]}}, l), x) != E.against(c, x) for x in c.l["claims"])
        self.assertIn(0, {changed(s["id"]) for s in c.b["raw"]["sources"]})


class Real(unittest.TestCase):
    def test_only_the_evidence_on_execution_changed_the_denominators(self):
        """EB-F14: round 2 is kept as it is, and every difference from it is listed."""
        c, r2 = E.codings()["main"], E.load(E.pilot.DIR + "results.json")["counts"]["main"]
        gone = {(x["unit"], x["target"]) for x in c.l["changes"]}
        self.assertEqual(gone, {("EU-43", "Q-CROSS"), ("EU-08", "Q-CROSS")})
        for q in E.eb.TARGETS:
            before = {i for i, u in c.units.items() if u["scope"]["in"] and u["conclusions"][q]["value"] in E.WANT}
            self.assertEqual({(i, q) for i in before if c.concluded(c.units[i], q) is None}, {g for g in gone if g[1] == q})
        self.assertEqual({q: E.bounds(c)[q][2] for q in E.eb.TARGETS}, {"Q-CROSS": 3, "Q-END": 3})
        self.assertEqual(c.b["statistics"], r2)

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
