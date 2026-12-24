#!/usr/bin/env python3
"""Tests of scripts/verified-base.py: only a commit marked as checked, and not after a failed full run, is built on."""
import importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("verified_base", os.path.join(HERE, "verified-base.py"))
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)
GOOD, BAD = [("checks / records", "success"), ("nginx-vst", "failure")], [("checks / records", "failure")]


def ask(event="landing", marks=None, full=((GOOD, "tut1vog", "failure"),)):
    """verified() on the history c0 (newest), c1, c2 with these commit statuses."""
    def api(path):
        if "event=workflow_dispatch" in path:
            return {"workflow_runs": [{"id": i, "actor": {"login": who}, "conclusion": c} for i, (_, who, c) in enumerate(full)]}
        if path.startswith("actions/runs/"):
            return {"jobs": [{"name": n, "conclusion": c} for n, c in full[int(path.split("/")[2])][0]]}
        return {"statuses": (marks or {}).get(path.split("/")[1], [])}
    return V.verified(event, api, lambda: ["c0", "c1", "c2"])[0]


def mark(state, context="checks"):
    return [{"state": state, "context": context}]


class Tests(unittest.TestCase):
    def test_the_newest_marked_commit(self):
        self.assertEqual(ask(marks={"c1": mark("success"), "c2": mark("success")}), "c1")
        self.assertEqual(ask("pull_request", {"c0": mark("success")}), "c0")

    def test_other_marks_do_not_count(self):
        self.assertEqual(ask(marks={"c0": mark("failure"), "c1": mark("success", "other"), "c2": mark("success")}), "c2")
        self.assertEqual(ask(marks={"c0": mark("pending")}), "")
        self.assertEqual(ask(), "")

    def test_full_runs_build_on_nothing(self):
        for e in V.FULL_EVENTS + ("",):
            self.assertEqual(ask(e, {"c0": mark("success")}), "")

    def test_a_failed_full_run(self):
        good = {"c0": mark("success")}
        me, bot = "tut1vog", "github-actions[bot]"
        for full, want in [((), "c0"),                                              # none yet
                           (((BAD, me, "failure"), (GOOD, me, "success")), ""),
                           (((GOOD, me, "success"), (BAD, me, "failure")), "c0"),   # repaired since
                           (((BAD, me, "cancelled"), (GOOD, me, "success")), "c0"),
                           (((GOOD, bot, "success"), (BAD, me, "failure")), "")]:   # a landing's run is not a full one
            self.assertEqual(ask(marks=good, full=full), want, full)

    def test_unknown_runs_everything(self):
        def broken(*a):
            raise V.Unknown("no network")
        self.assertEqual(V.verified("landing", broken, lambda: ["c0"])[0], "")
        self.assertEqual(V.verified("landing", lambda p: {}, lambda: ["c0"])[0], "")

    def test_the_marks_are_set_after_the_checks(self):
        def text(f):
            with open(os.path.join(V.REPO, ".github/workflows", f)) as h:
                return h.read()
        land, ci = text("land.yml"), text("ci.yml")
        self.assertLess(land.index('git push origin "$SHA:refs/heads/main"'), land.index("statuses/$SHA"))
        self.assertIn("\n  mark:\n    needs: checks\n    if: github.ref == 'refs/heads/main' && github.event_name != 'pull_request'\n", ci)
        for s in (land, ci):
            self.assertIn(f"-f context={V.CONTEXT} ", s)


if __name__ == "__main__":
    unittest.main()
