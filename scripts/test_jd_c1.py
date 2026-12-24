#!/usr/bin/env python3
"""Tests of scripts/jd_c1.py, on synthetic units."""
import copy, json, os, sys, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import jd_c1 as C

SALT = "a" * 40


def rec(i, *aliases, cwe="CWE-444", **k):
    return dict({"id": i, "aliases": list(aliases), "database_specific": {"cwe_ids": [cwe]}}, **k)


def unit(i, scope="IN", component=None, reason=None):
    return {"unit": f"U{i:02}", "key": f"K{i}", "component": component or f"c{i}", "scope": scope, "scope_reason": reason,
            "facts": ["f"], "target": "q", "strata": {"devtype": "none"}}


def row(i, m=None, **k):
    el = {x: "DEFAULT" for x in C.ELEMENTS}
    r = {"unit": f"U{i:02}", "outcome": "INSTANTIATED", "elements": el, "missing": [], "primary_cause": None, "M": m,
         "E": "INSUFFICIENT", "theorems": ["T.t"]}
    if m is None:
        r.update(outcome="UNDERDETERMINED", missing=["COMPONENT"], primary_cause="CATALOGUE", E=None, theorems=[],
                 elements=dict(el, **{"IR-2": "OPEN"}))
    if m == "M0":
        r["uncovered"] = "RESTATEMENT"
    return dict(r, **k)


UNITS = [unit(1), unit(2, "OUT", reason="RESPONSE"), unit(3), unit(4, component="c1"), unit(5)]
ROWS = [row(1, "M3"), row(3), row(4, "M0"), row(5)]


class Frame(unittest.TestCase):
    def test_aliases_join_and_exclusion_drops_the_group(self):
        frame, dropped = C.make_frame([rec("B", "CVE-1"), rec("A", "CVE-1"), rec("D", "CVE-2")], ["CVE-2"])
        self.assertEqual(([e["records"] for e in frame], dropped), ([["A", "B"]], 1))

    def test_inclusion(self):
        rule = {"cwe": "CWE-444"}
        self.assertTrue(C.matching(rec("A"), rule))
        self.assertFalse(C.matching(rec("A", withdrawn="2026"), rule))
        self.assertFalse(C.matching(rec("A", cwe="CWE-20"), rule))

    def test_draw_depends_on_the_salt_not_the_order(self):
        frame = [{"key": str(i)} for i in range(50)]
        self.assertEqual(C.draw(frame, SALT, 9), C.draw(frame[::-1], SALT, 9))
        self.assertNotEqual(C.draw(frame, SALT, 9), C.draw(frame, "b" * 40, 9))


class Draw(unittest.TestCase):
    def setUp(self):
        self.pre = {"draw": {"n": 2}}
        self.man = {"status": "FROZEN", "baseline": {"commit": SALT}}
        self.d = {"salt": SALT, "keys": ["x", "y"]}

    def test_good(self):
        self.assertEqual(C.check_draw(self.pre, self.d, self.man), [])

    def test_not_frozen_or_other_salt(self):
        self.assertTrue(C.check_draw(self.pre, self.d, dict(self.man, status="APPROVED")))
        self.assertTrue(C.check_draw(self.pre, dict(self.d, salt="b" * 40), self.man))

    def test_dropped_unit(self):
        self.assertTrue(C.check_draw(self.pre, dict(self.d, keys=["x"]), self.man))


class Statistics(unittest.TestCase):
    def test_underdetermined_stays_in_n(self):
        s = C.stats(UNITS, ROWS)["primary"]
        self.assertEqual((s["N"], s["I"], s["M"], s["UNDERDETERMINED"]), (4, 2, 1, 2))
        self.assertEqual((s["I/N"]["value"], s["M/I"]["value"], s["M/N"]["value"]), (0.5, 0.5, 0.25))

    def test_no_instance(self):
        self.assertIsNone(C.three([row(1), row(2)])["M/I"]["value"])

    def test_disputed_counts_only_in_the_sensitivity(self):
        s = C.stats(UNITS, [ROWS[0], row(3, disputed=True, primary_cause="DISPUTED"), *ROWS[2:]])
        self.assertEqual((s["primary"]["I"], s["disputed_as_instantiated"]["I"]), (2, 3))

    def test_one_per_component(self):
        self.assertEqual(C.stats(UNITS, ROWS)["one_per_component"]["N"], 3)

    def test_interval(self):
        self.assertEqual(C.interval(0, 10), [0.0, 0.308])
        self.assertEqual(C.interval(5, 10), [0.187, 0.813])
        self.assertEqual(C.interval(10, 10), [0.692, 1.0])


class Assessments(unittest.TestCase):
    pre = C.load("preregistration.json")

    def bad(self, i, **k):
        rows = copy.deepcopy(ROWS)
        rows[i].update(k)
        self.assertTrue(C.check_assess(self.pre, UNITS, rows), k)

    def test_good(self):
        self.assertEqual(C.check_assess(self.pre, UNITS, ROWS), [])

    def test_defects(self):
        self.bad(0, elements=dict(ROWS[0]["elements"], **{"IR-1": "OPEN"}))
        self.bad(0, theorems=[])
        self.bad(1, missing=[])
        self.bad(1, primary_cause=None)
        self.bad(1, M="M2")
        self.bad(1, missing=["OTHER"])
        self.bad(2, uncovered=None)
        self.assertTrue(C.check_assess(self.pre, UNITS, ROWS[:-1]))      # a hard unit left out

    def test_scope(self):
        d = {"keys": [u["key"] for u in UNITS]}
        self.assertEqual(C.check_units(self.pre, d, UNITS), [])
        self.assertTrue(C.check_units(self.pre, d, UNITS[:-1]))
        self.assertTrue(C.check_units(self.pre, d, [*UNITS[:-1], unit(5, "OUT", reason="HARD")]))


class Registered(unittest.TestCase):
    def test_repository(self):
        self.assertEqual(C.check(), [])

    def test_missing_section(self):
        pre = C.load("preregistration.json")
        del pre["scope"]
        self.assertTrue(C.check_pre(pre))


if __name__ == "__main__":
    unittest.main()
