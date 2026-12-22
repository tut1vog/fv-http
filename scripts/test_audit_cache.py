#!/usr/bin/env python3
"""Regression tests of scripts/audit-cache.py (docs/ci.md §8): what each
proof-term audit's fingerprint depends on, and that a result is reused only
for the same fingerprint, from a valid ledger entry, outside full runs.
Runs on a copy of this repository's sources with stand-in .vo files.
usage: python3 scripts/test_audit_cache.py"""
import datetime, importlib.util, io, json, os, re, shutil, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("audit_cache", os.path.join(HERE, "audit-cache.py"))
A = importlib.util.module_from_spec(spec)
spec.loader.exec_module(A)
REPO = A.REPO


def wr(p, s):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w") as f:
        f.write(s)


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.root = r = os.path.join(self.tmp, "repo")
        for d, _ in A.LIBS:
            shutil.copytree(os.path.join(REPO, d), os.path.join(r, d),
                            ignore=lambda dd, fs: [f for f in fs if not f.endswith(".v")])
        for f in ("flake.nix", "flake.lock"):
            shutil.copy(os.path.join(REPO, f), os.path.join(r, f))
        for a in A.AUDITS.values():
            wr(os.path.join(r, a["script"]), "#!/usr/bin/env python3\nimport sys\nprint('audit ok', sys.argv[1:])\n")
        for a in A.AUDITS.values():
            for f in a.get("files", []) + a.get("records", []):
                if not f.endswith(".v"):
                    os.makedirs(os.path.dirname(os.path.join(r, f)), exist_ok=True)
                    shutil.copy(os.path.join(REPO, f), os.path.join(r, f))
        wr(os.path.join(r, "scripts/ar_rocq.py"), "# helper")
        wr(os.path.join(r, "registry/assets.json"), "{}")
        wr(os.path.join(r, "common/compcert/X.v"), "source")
        wr(os.path.join(r, A.AR_EVIDENCE), json.dumps({
            "source_sha256": {"theories/Main.v": "hash"},
            "entries": {"q": {"deps": {"inputs": ["theories/Exec.v", "common/compcert/X.v", "flake.lock"]}}},
        }))
        self.sources = A.registry_inputs(r)
        self.mods, self.deps = A.modules(r)
        for m, rel in self.mods.items():
            wr(os.path.join(r, "_build/default", rel[:-2] + ".vo"), "vo " + m)
        for d in A.EXTRA_VO:
            wr(os.path.join(r, "_build/default", d, "X.vo"), "vo " + d)
        self.ledger = os.path.join(self.tmp, "ledger")
        self.env = {"GITHUB_SHA": "a" * 40, "GITHUB_RUN_ID": "7", "GITHUB_RUN_ATTEMPT": "1",
                    "GITHUB_EVENT_NAME": "push"}

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def fps(self):
        return {a: A.fingerprint(a, self.root) for a in A.AUDITS}

    def touch_vo(self, m):
        p = os.path.join(self.root, "_build/default", self.mods[m][:-2] + ".vo")
        with open(p, "a") as f:
            f.write("changed")

    def closure(self, audit):
        hs = A.heads(audit, self.mods, self.deps, self.sources)
        c, todo = set(hs), list(hs)
        while todo:
            for d in self.deps[todo.pop()]:
                if d not in c:
                    c.add(d); todo.append(d)
        return c

    def run_(self, audit, mode="reuse", record=True):
        out = io.StringIO()
        cmd = [sys.executable, os.path.join(self.root, A.AUDITS[audit]["script"]), *A.AUDITS[audit].get("args", [])]
        rc, how, rec = A.run(audit, self.ledger, mode, record, cmd, root=self.root, env=self.env, out=out)
        return rc, how, rec, out.getvalue()


class Fingerprints(Base):
    def test_name_of(self):
        self.assertEqual(A.name_of("python3 scripts/check-vacuous.py"), "vacuous")
        self.assertEqual(A.name_of("python3 scripts/check-indep.py"), "indep")
        self.assertEqual(A.name_of("python3 scripts/check-blind.py   "), "blind")
        self.assertEqual(A.name_of("python3 scripts/ar-collect.py --check"), "ar")
        self.assertEqual(A.name_of("python3 scripts/ar-collect.py --write"), "")
        self.assertEqual(A.name_of("scripts/check-es.sh"), "")
        self.assertEqual(A.name_of("scripts/check-ps.sh; scripts/pes-audit.sh; pr:python3 scripts/check-indep.py"), "pes")
        self.assertEqual(A.name_of("CHECK_PART=1/2 scripts/check-assumptions.sh"), "")

    def test_vacuous_heads_match_the_script(self):
        hs = A.heads("vacuous", self.mods, self.deps)
        self.assertIn("ImplContract", hs)
        self.assertIn("BlindCompare", hs)
        self.assertGreaterEqual(len(hs), 20)

    def test_unrelated_module(self):
        used = set().union(*(self.closure(a) for a in A.AUDITS))
        free = sorted(set(self.mods) - used)
        self.assertTrue(free)
        a = self.fps()
        for m in free[:10]:
            self.touch_vo(m)
        self.assertEqual(a, self.fps())

    def test_closure_module(self):
        for audit in A.AUDITS:
            m = sorted(self.closure(audit))[0]
            a = self.fps()
            self.touch_vo(m)
            b = self.fps()
            self.assertNotEqual(a[audit], b[audit], (audit, m))
            for other in A.AUDITS:
                if m not in self.closure(other):
                    self.assertEqual(a[other], b[other], (other, m))

    def test_new_module_requiring_implcontract(self):
        a = self.fps()
        p = os.path.join(self.root, "theories", "ZNewUser.v")
        wr(p, "From FvHttp Require Import ImplContract.\nDefinition z := 0.\n")
        wr(os.path.join(self.root, "_build/default/theories/ZNewUser.vo"), "vo new")
        self.mods, self.deps = A.modules(self.root)
        b = self.fps()
        self.assertNotEqual(a["vacuous"], b["vacuous"])
        self.assertIn("ZNewUser", A.heads("vacuous", self.mods, self.deps))
        self.assertEqual(a["indep"], b["indep"])

    def test_shared_inputs(self):
        for f in ["flake.lock", "_build/default/common/compcert/X.vo", "_build/default/implementations/nginx/model/X.vo"]:
            a = self.fps()
            with open(os.path.join(self.root, f), "a") as h:
                h.write("x")
            b = self.fps()
            self.assertTrue(all(a[k] != b[k] for k in a), f)

    def test_registry_inputs(self):
        for path in ["scripts/ar_rocq.py", "registry/assets.json", A.AR_EVIDENCE,
                     "theories/Main.v", "theories/Exec.v", "common/compcert/X.v"]:
            before = A.fingerprint("ar", self.root)
            with open(os.path.join(self.root, path), "a") as f:
                f.write(" ")
            self.assertNotEqual(before, A.fingerprint("ar", self.root), path)

    def test_pes_inputs(self):
        a = A.AUDITS["pes"]
        for path in [a["script"], *a["files"], *a["records"]]:
            before = self.fps()
            with open(os.path.join(self.root, path), "a") as f:
                f.write(" ")
            after = self.fps()
            self.assertNotEqual(before["pes"], after["pes"], path)
            self.assertEqual(before["indep"], after["indep"], path)
            os.remove(os.path.join(self.root, path))
            with self.assertRaises(A.Uncertain, msg=path):
                A.fingerprint("pes", self.root)
            shutil.copy(os.path.join(REPO, path), os.path.join(self.root, path))

    def test_pes_lists_every_file_the_scripts_name(self):
        a = A.AUDITS["pes"]
        named = set()
        for s in ("scripts/pes-freeze.py", "scripts/pes-deps.py"):
            t = A._read(os.path.join(REPO, s))
            named |= set(re.findall(r'"(docs/[\w.-]+\.txt)"', t))
            named |= {"docs/" + x for x in re.findall(r'root / "docs" / "([\w.-]+)"', t)}
        named.discard("docs/p3-v3-candidate.txt")            # read only while p3-v3-frozen.txt does not exist
        self.assertGreaterEqual(len(named), 10)
        self.assertEqual(named, {f for f in a["files"] + a["records"] if f.startswith("docs/")})
        self.assertIn("scripts/check-pes-frozen.sh", A._read(os.path.join(REPO, a["within"])))

    def test_pes_new_file_named_like_a_listed_library_module(self):
        before = A.fingerprint("pes", self.root)
        libs = re.search(r"^# Library modules .*?: (.*)$", A._read(os.path.join(self.root, "docs/pes-v1-frozen.txt")), re.M)
        for name, changes in (("ZUnrelatedName", False), (libs.group(1).split()[0], True)):
            wr(os.path.join(self.root, "theories", name + ".v"), "Definition z := 0.\n")
            self.assertEqual(before != A.fingerprint("pes", self.root), changes, name)

    def test_script(self):
        a = self.fps()
        with open(os.path.join(self.root, "scripts/check-blind.py"), "a") as h:
            h.write("# x\n")
        b = self.fps()
        self.assertNotEqual(a["blind"], b["blind"])
        self.assertEqual(a["indep"], b["indep"])

    def test_missing_vo_is_uncertain(self):
        m = sorted(self.closure("indep"))[0]
        os.remove(os.path.join(self.root, "_build/default", self.mods[m][:-2] + ".vo"))
        with self.assertRaises(A.Uncertain):
            A.fingerprint("indep", self.root)


class Runs(Base):
    def test_reuse_after_a_recorded_run(self):
        rc, how, rec, _ = self.run_("indep")
        self.assertEqual((rc, how, rec), (0, "ran", True))
        rc, how, rec, out = self.run_("indep")
        self.assertEqual((rc, how, rec), (0, "reused", False))
        self.assertIn("audit ok", out)                      # the recorded output is shown
        self.assertIn("verified by run 7-1", out)

    def test_vacuous_reuse_still_runs_the_text_pass(self):
        self.run_("vacuous")
        rc, how, _, _ = self.run_("vacuous")
        self.assertEqual(how, "reused")
        # the stand-in script fails when given --text-only: the reuse must fail with it
        wr(os.path.join(self.root, "scripts/check-vacuous.py"),
           "import sys\nsys.exit(3 if '--text-only' in sys.argv else 0)\n")
        self.run_("vacuous")                                # new script, new fingerprint, recorded
        rc, how, _, _ = self.run_("vacuous")
        self.assertEqual((rc, how), (3, "reused"))

    def test_changed_input_runs(self):
        self.run_("blind")
        self.touch_vo(sorted(self.closure("blind"))[0])
        self.assertEqual(self.run_("blind")[1], "ran")

    def test_registry_reuse(self):
        self.assertEqual(self.run_("ar")[:3], (0, "ran", True))
        self.assertEqual(self.run_("ar")[:3], (0, "reused", False))
        self.assertEqual(self.run_("ar", mode="full")[1], "ran")
        wr(os.path.join(self.root, A.AR_EVIDENCE), "{}")
        self.assertEqual(self.run_("ar")[:3], (0, "ran", False))

    def test_full_runs(self):
        self.run_("indep")
        self.assertEqual(self.run_("indep", mode="full")[1], "ran")

    def test_failed_audit_not_recorded(self):
        wr(os.path.join(self.root, "scripts/check-indep.py"), "import sys\nsys.exit(1)\n")
        rc, how, rec, _ = self.run_("indep")
        self.assertEqual((rc, rec), (1, False))
        self.assertEqual(self.run_("indep")[1], "ran")

    def test_not_recorded_without_record(self):
        self.run_("indep", record=False)                    # a pull request
        self.assertEqual(self.run_("indep")[1], "ran")

    def test_pull_request_ledger(self):
        pr = os.path.join(self.tmp, "prledger")
        cmd = [sys.executable, os.path.join(self.root, A.AUDITS["indep"]["script"])]
        def go(pr_ledger, mode="reuse"):
            return A.run("indep", self.ledger, mode, True, cmd, root=self.root, env=self.env, out=io.StringIO(),
                         pr_ledger=pr_ledger)
        self.assertEqual(go(pr), (0, "ran", True))
        self.assertFalse(os.path.exists(self.ledger))       # the trusted ledger is not written
        self.assertEqual(go(pr), (0, "reused", False))      # a later push of the pull request
        self.assertEqual(go(pr, "full")[1], "ran")
        self.assertEqual(go(None), (0, "ran", True))        # main does not see it
        self.assertEqual(go(os.path.join(self.tmp, "other"))[1], "reused")      # main's result, in another pull request
        self.touch_vo(sorted(self.closure("indep"))[0])
        self.assertEqual(go(pr)[1], "ran")

    def test_uncertain_runs_and_records_nothing(self):
        shutil.rmtree(os.path.join(self.root, "_build/default/common"))
        rc, how, rec, out = self.run_("indep")
        self.assertEqual((how, rec), ("ran", False))
        self.assertIn("uncertain", out)

    def test_entry_checks(self):
        self.run_("indep")
        fp = A.fingerprint("indep", self.root)
        d = os.path.join(self.ledger, "indep", fp)
        meta = json.loads(A._read(os.path.join(d, "meta.json")))
        self.assertTrue(A.entry(self.ledger, "indep", fp))
        for bad in (dict(meta, format=0), dict(meta, audit="blind"), dict(meta, fp="0" * 64), dict(meta, exit=1),
                    dict(meta, commit="x"), dict(meta, run=""), dict(meta, date="2000-01-01"),
                    dict(meta, date="2999-01-01"), dict(meta, date="soon")):
            wr(os.path.join(d, "meta.json"), json.dumps(bad))
            self.assertIsNone(A.entry(self.ledger, "indep", fp), bad)
            self.assertEqual(self.run_("indep", record=False)[1], "ran")
        wr(os.path.join(d, "meta.json"), json.dumps(meta))
        os.remove(os.path.join(d, "output.txt"))
        self.assertIsNone(A.entry(self.ledger, "indep", fp))

    def test_command_line(self):
        os.makedirs(self.ledger, exist_ok=True)
        cmd = [sys.executable, os.path.join(REPO, "scripts/audit-cache.py"), "run", "indep", "--ledger", self.ledger,
               "--mode", "reuse", "--", sys.executable, "-c", "print('hello')"]
        import subprocess
        p = subprocess.run(cmd, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertIn("hello", p.stdout)

    def test_prune(self):
        self.run_("indep")
        later = datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(days=A.KEEP_DAYS + 1)
        A.record(self.ledger, "indep", "1" * 64, "x", "b" * 40, "9", "push", now=later)
        self.assertEqual(os.listdir(os.path.join(self.ledger, "indep")), ["1" * 64])


if __name__ == "__main__":
    unittest.main(verbosity=1)
