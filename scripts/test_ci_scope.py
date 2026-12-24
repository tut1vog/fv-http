#!/usr/bin/env python3
"""Tests of scripts/ci-scope.py."""
import importlib.util, os, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("ci_scope", os.path.join(HERE, "ci-scope.py"))
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)


def on(event, changed):
    return {n for n, v in S.scope(event, changed).items() if v}


class Scope(unittest.TestCase):
    def test_events(self):
        self.assertEqual(on("push", None), {"validation"})              # unknown changes
        self.assertEqual(on("push", ["scripts/ci-scope.py", "registry/assets.json"]), {"validation"})
        self.assertEqual(on("push", ["registry/assets.json"]), set())
        for e in ("schedule", "workflow_dispatch", "release"):
            self.assertEqual(on(e, None), set(S.NAMES))

    def test_unknown_changes_run_everything(self):
        self.assertEqual(on("pull_request", None), set(S.NAMES))
        self.assertIsNone(S.changed_files(S.REPO, "no-such-revision"))
        self.assertIsNone(S.changed_files(S.REPO, ""))

    def test_paths(self):
        for f, want in [("docs/mt-v1.md", set()), ("theories/MTToy.v", set()),
                        ("registry/graph/semantic.json", {"ar_tests"}), ("scripts/ar-check.py", {"ar_tests"}),
                        ("scripts/vst/vstplan.py", {"vst_tests"}), ("validation/xcheck/README.md", {"validation"}),
                        ("evidence/td-sigma/v06.json", {"tds_tests"}), ("scripts/jd_eval.py", {"jd_tests"}),
                        ("evidence/lr/x.json", {"lr_tests", "jd_tests"}),
                        ("flake.lock", {"vst_tests", "validation"}),
                        (".github/workflows/ci.yml", set(S.NAMES)),
                        ("scripts/pr-check.py", set(S.NAMES) - {"validation"})]:
            self.assertEqual(on("pull_request", [f]), want, f)

    def test_extracted_closure(self):
        t = S.extracted_theories(S.REPO)
        # direct, and only through another theory
        self.assertIn("theories/Exec.v", t)
        self.assertIn("theories/Bytes.v", t)
        self.assertNotIn("theories/MTToy.v", t)
        self.assertIn("validation", on("pull_request", ["theories/Bytes.v"]))


if __name__ == "__main__":
    unittest.main()
