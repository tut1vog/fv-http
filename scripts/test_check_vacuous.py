"""Compare the pruned and exhaustive walks on small compiled Rocq libraries."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class WalkTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.script = self.root / "scripts/check-vacuous.py"
        self.script.parent.mkdir()
        shutil.copy(Path(__file__).with_name(self.script.name), self.script)
        self.src = self.root / "theories"
        self.src.mkdir()
        self.build = self.root / "_build/default/theories"
        self.build.mkdir(parents=True)
        self.compile("ImplContract", """Definition AcceptBound := True.
Definition backend_contract := AcceptBound.
Definition accept_bound_obs := AcceptBound.
Definition hap_contract := AcceptBound.
Definition ngx_contract := AcceptBound.
""")
        for module, names in [
            ("BlindCompare", "hap_accept_bound_false ngx_accept_bound_false blind_matrix"),
            ("Expressiveness", "residual_refutes_accept_bound hap_vacuous ngx_vacuous"),
            ("PSH1Conform", "acceptbound_below below_acceptbound ngx_not_covered hap_not_covered ngx_not_accept_conform"),
        ]:
            self.compile(module, "From FvHttp Require ImplContract.\n" + "".join(
                f"Definition {n} := ImplContract.AcceptBound.\n" for n in names.split()))

    def compile(self, name, body):
        path = self.src / (name + ".v")
        path.write_text(body)
        shutil.copy(path, self.build)
        subprocess.run(["rocq", "compile", "-R", str(self.build), "FvHttp", str(self.build / path.name)],
                       cwd=self.root, check=True)

    def compare(self, expected):
        def run(*flags):
            r = subprocess.run([sys.executable, self.script, "--list", *flags], cwd=self.root,
                               env=dict(os.environ, CHECK_JOBS="1"), capture_output=True, text=True)
            self.assertEqual(r.returncode, expected, r.stdout + r.stderr)
            findings = [s for s in (r.stdout + r.stderr).splitlines() if s.startswith(("  Fv", "error:"))]
            return findings, r.stdout + r.stderr
        baseline, full = run("--no-prune")
        actual, fast = run()
        self.assertEqual(actual, baseline)
        self.assertEqual(sum(s.startswith("  Fv") for s in actual), 16 + expected)
        return fast, full

    def test_prune(self):
        self.compile("Base", "Definition value := True.\n")
        self.compile("Client", "From FvHttp Require ImplContract Base.\nDefinition ok := Base.value.\n")
        fast, full = self.compare(0)
        self.assertIn("verified 1 independent", fast)
        self.assertNotIn("round 2 Print", fast)
        self.assertIn("round 2 Print", full)

    def test_indirect_violation(self):
        self.compile("Base", "Definition value := True.\n")
        # An indented helper is not a root. The walk must still follow it.
        self.compile("BlindCompare", (self.src / "BlindCompare.v").read_text() +
                     "  Definition helper := ImplContract.ngx_contract.\n")
        self.compile("Client", "From FvHttp Require BlindCompare Base.\n"
                     "Definition leak := BlindCompare.helper.\nDefinition ok := Base.value.\n")
        fast, _ = self.compare(1)
        self.assertIn("verified 1 independent", fast)
        self.assertIn("FvHttp.Client.leak rests on", fast)
        self.assertIn("FvHttp.Client.leak reaches AcceptBound", fast)

    def test_hidden_dependency(self):
        self.compile("Base", "From FvHttp Require ImplContract.\nDefinition value := ImplContract.hap_contract.\n")
        self.compile("Client", "From FvHttp Require ImplContract Base.\nDefinition leak := Base.value.\n")
        # Simulate a Require missed by the source scan. The .vo still loads ImplContract.
        (self.src / "Base.v").write_text("Definition value := True.\n")
        fast, _ = self.compare(1)
        self.assertIn("pruning probe failed", fast)
        self.assertIn("FvHttp.Client.leak rests on", fast)
        self.assertIn("FvHttp.Client.leak reaches AcceptBound", fast)


if __name__ == "__main__":
    unittest.main()
