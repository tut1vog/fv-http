#!/usr/bin/env python3
"""Tests of scripts/verified-base.py: only a commit marked as checked, on top of a good daily run, is built on."""
import datetime, importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("verified_base", os.path.join(HERE, "verified-base.py"))
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)
NOW = datetime.datetime(2026, 12, 24, 12, tzinfo=datetime.timezone.utc)


def ask(event="landing", marks=None, daily="2026-12-23T18:17:00Z", jobs=(("checks / records", "success"), ("nginx-vst", "failure"))):
    """verified() on the history c0 (newest), c1, c2 with these commit statuses."""
    def api(path):
        if "event=schedule" in path:
            return {"workflow_runs": [{"id": 7, "created_at": daily}] if daily else []}
        if path.startswith("actions/runs/7/jobs"):
            return {"jobs": [{"name": n, "conclusion": c} for n, c in jobs]}
        return {"statuses": (marks or {}).get(path.split("/")[1], [])}
    return V.verified(event, api, lambda: ["c0", "c1", "c2"], NOW)[0]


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

    def test_the_daily_run_has_to_be_good(self):
        good = {"c0": mark("success")}
        for kw in ({"daily": None}, {"daily": "2026-12-20T18:17:00Z"}, {"jobs": ()},
                   {"jobs": [("checks / records", "failure")]}, {"jobs": [("checks / records", "cancelled")]}):
            self.assertEqual(ask(marks=good, **kw), "", kw)

    def test_unknown_runs_everything(self):
        def broken(*a):
            raise V.Unknown("no network")
        self.assertEqual(V.verified("landing", broken, lambda: ["c0"], NOW)[0], "")
        self.assertEqual(V.verified("landing", lambda p: {}, lambda: ["c0"], NOW)[0], "")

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
