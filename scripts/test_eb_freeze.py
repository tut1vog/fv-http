#!/usr/bin/env python3
"""Tests of scripts/eb_bundle.py and scripts/eb_freeze.py: format 3 loses no check of the
earlier formats, and the registered analysis cannot be moved by what is left out."""
import copy, os, random, sys, unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eb_freeze as F

B, E, eb = F.B, F.E, F.eb


def coding():
    return eb.edited(F.synthetic()[0], F.load(F.DIR + "rehearsal.json")["spec"]["first"])


def places(x, at=()):
    yield at, x
    for k, v in x.items() if isinstance(x, dict) else enumerate(x) if isinstance(x, list) else []:
        yield from places(v, at + (k,))


def put(x, at, new):
    for k in at[:-1]:
        x = x[k]
    x[at[-1]] = new


class Migration(unittest.TestCase):
    def pairs(self):
        """(model, bundle, layer) of round 3, as its own program builds them."""
        M = E.load(E.DIR + "models.json")
        base = E.load(M["base"])
        base["raw"]["claims"] = []
        for m in M["models"]:
            if m["kind"] == "layer" and not m.get("after") and not m.get("bundle_after"):
                b, l = eb.edited(base, m.get("bundle", [])), eb.edited(M["layer"], m["edits"])
                if m["id"] != "x-version":
                    l["material"] = E.digest(b["raw"])
                yield m, b, l

    def test_no_defect_of_round_3_disappears(self):
        """A layer with an error has one in format 3, or cannot be written in it."""
        gone = []
        for m, b, l in self.pairs():
            reviewed = any(x["reviews"] for x in l["claims"])
            try:
                new = B.up(b, l)
            except (KeyError, StopIteration, TypeError, AttributeError):
                self.assertTrue(m["expect"]["codes"], m["id"])
                continue
            c, errs = B.check(new)
            if m["expect"]["codes"] and not errs:
                gone.append(m["id"])
            elif not m["expect"]["codes"] and not reviewed:                    # a review is of the older rules, so it does not carry over
                self.assertEqual(errs, [], m["id"])
                self.assertEqual(E.bounds(c), m["expect"]["bounds"])
        # one file cannot be laid over the wrong version; and an incomplete review of the older rules is void anyway
        self.assertEqual(gone, ["x-version", "x-duty-facts"])

    def test_no_defect_of_round_1_disappears(self):
        """The same for the bundles of round 1.  What vanishes was wrong in a field
        that format 3 does not have: support, origin, why, statistics, coverage.reviews.
        Its successors have defects of their own in models.json."""
        spec, layer = E.load(eb.DIR + "fixtures/cases.json"), E.load(E.DIR + "models.json")["layer"]
        base = {k: E.load(eb.DIR + "fixtures/" + f) for k, f in spec["bases"].items()}
        gone = set()
        for c in spec["cases"]:
            if "files" in c or not c["expect"] or c.get("private") or base[c["base"]].get("schema") != "eb-bundle/2":
                continue
            b = eb.edited(base[c["base"]], [e for s in c.get("with", []) for e in spec["shared"][s]] + c["edits"])
            try:
                b["raw"]["claims"] = []
                l = copy.deepcopy(layer)
                l["material"] = E.digest(b["raw"])
                new = B.up(b, l)
            except (KeyError, StopIteration, TypeError, AttributeError, IndexError):
                continue
            if not B.check(new)[1]:
                gone.add(c["id"])
        self.assertEqual(gone, {"support", "bare-inference", "no-reason", "wrong-count", "false-conflict", "self-review", "review-twice"})

    def test_round_trip_of_the_trial_encoding(self):
        errs = []
        F.check_migration(errs.append)
        self.assertEqual(errs, [])


class Form(unittest.TestCase):
    def test_a_value_of_another_type_is_an_error_not_a_crash(self):
        b, n = coding(), 0
        self.assertEqual(B.check(b)[1], [])
        free = {"note", "rule", "otherwise", "condition", "argument", "item", "cause_why", "version", "why", "title", "origin"}
        for at, old in list(places(b)):
            if not at or at[0] not in ("raw", "coding", "history", "contract", "version") or at[:2] == ("raw", "facts") and len(at) > 2 and at[2] > 4:
                continue
            for new in ("false", 1, None, [], {}):
                if type(new) is type(old):
                    continue
                put(b, at, new)
                errs = B.check(b)[1]
                if not errs:
                    self.assertTrue(at[-1] in free | {"commitment", "sufficiency", "extraction", "report", "system", "exhaustive", "encoding", "locator", "quote", "scope"} and (new is None or isinstance(new, str)), (at, new))
                put(b, at, old)
                n += 1
        self.assertGreater(n, 1000)

    def test_the_commitment_covers_everything_a_coder_hands_in(self):
        b, nonce = coding(), "ab" * 32
        seal = B.commit(b, nonce)
        for at, old in list(places(b)):
            if at and at[0] != "lifecycle" and not isinstance(old, (dict, list)):
                put(b, at, "another")
                self.assertNotEqual(B.commit(b, nonce), seal, at)
                put(b, at, old)
        self.assertEqual(B.commit(b, nonce), seal)


class Review(unittest.TestCase):
    def against(self, b, unit="EU-4"):
        two, lay, more = B.down(b)
        c = E.Coding(two, lay, B.rules(), more)
        return E.against(c, next(x for x in c.l["claims"] if x["unit"] == unit))

    def test_a_review_rests_on_the_texts_and_the_scope_of_its_unit_only(self):
        b = coding()
        was = self.against(b)
        at = {t["source"]: n for n, t in enumerate(b["raw"]["texts"])}
        for path, new, void in [(["texts", at["SRC-4"], "extraction"], "other", True), (["texts", at["SRC-4"], "range"], "PART", True), (["units", 3, "scope", "cause"], "BOTH", True),
                                (["texts", at["SRC-1"], "extraction"], "other", False), (["units", 0, "scope", "cause"], "BOTH", False)]:
            self.assertEqual(self.against(eb.edited(b, [[["raw", *path], new]])) != was, void, path)


class Texts(unittest.TestCase):
    def test_quotations_word_for_word(self):
        text = "The reader keeps\nthe rest, and ends the mes-\nsage early."
        for q, want in [("the reader keeps the rest", True), ("The reader … ends the message early", True), ("ends the message … the reader", False), ("the reader drops the rest", False)]:
            self.assertEqual(B.found(q, text), want, q)

    def test_plain_text_of_a_page(self):
        self.assertEqual(B.plain(b"<html><script>x()</script><p>a &amp; b</p>\r\n\r\n<div>c</div></html>").strip(), "a & b\nc")


class Analysis(unittest.TestCase):
    def two(self):
        R = F.load(F.DIR + "rehearsal.json")["spec"]
        a = coding()
        for n, p in enumerate(a["raw"]["phenomena"]):
            p["item"] = f"ITEM-{n:02}"
        b = eb.edited(a, R["second"])
        for x in (a, b):
            two, lay, more = B.down(x)
            x["history"] = [{"at": "2026-01-10", "event": "VERSION", "bounds": E.bounds(E.Coding(two, lay, B.rules(), more)), "why": "合成"}]
        return a, b, {p["item"]: "MAIN" for p in a["raw"]["phenomena"]}

    def run_on(self, a, b, items):
        ca, cb = B.check(a), B.check(b)
        self.assertEqual((ca[1], cb[1]), ([], []))
        return F.analyse(B.rules(), (ca[0], a), (cb[0], b), items)

    def test_leaving_out_an_item_never_raises_agreement(self):
        a, b, items = self.two()
        full = self.run_on(a, b, items)
        for n in range(len(b["raw"]["units"])):
            less = copy.deepcopy(b)
            u = less["raw"]["units"].pop(n)
            less["raw"]["phenomena"] = [p for p in less["raw"]["phenomena"] if p["id"] != u["phenomenon"]]
            two, lay, more = B.down(less)
            less["history"][0]["bounds"] = E.bounds(E.Coding(two, lay, B.rules(), more))
            got = self.run_on(a, less, items)
            for q in eb.TARGETS:
                self.assertEqual(got["primary"][q]["ALL"]["n"], full["primary"][q]["ALL"]["n"])
                self.assertLessEqual(got["primary"][q]["ALL"]["agree"], full["primary"][q]["ALL"]["agree"])
            self.assertEqual(len(got["missing"]["items"]["second"]), 1)

    def test_order_and_exchange(self):
        a, b, items = self.two()
        want, rnd = self.run_on(a, b, items), random.Random(37)
        for x in (a, b):
            for k in ("facts", "units", "phenomena", "reports"):
                rnd.shuffle(x["raw"][k])
        self.assertEqual(self.run_on(a, b, items), want)
        other = self.run_on(b, a, items)
        for q in eb.TARGETS:
            for k in ("n", "agree", "kappa", "ci"):
                self.assertEqual(other["primary"][q]["ALL"][k], want["primary"][q]["ALL"][k])
        self.assertEqual(other["sufficiency"]["joint"], want["sufficiency"]["joint"])

    def test_the_two_coders_need_the_same_texts(self):
        a, b, items = self.two()
        self.assertTrue(self.run_on(a, b, items)["access"]["same_texts"])
        b["raw"]["texts"][0]["range"] = "PART"
        self.assertFalse(self.run_on(a, b, items)["access"]["same_texts"])


if __name__ == "__main__":
    unittest.main()
