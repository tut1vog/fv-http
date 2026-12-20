#!/usr/bin/env python3
"""Regression tests of scripts/vst/vstplan.py (docs/ci.md): which inputs each
VST target depends on, and that a run reuses a result only when a trusted run
verified exactly the same inputs: cache invalidation, dependency changes, a
cancelled or failed run in between, full builds, pull requests.
Runs on a copy of this repository's tracked files.
usage: python3 scripts/vst/test_vstplan.py"""
import contextlib, datetime, io, json, os, re, shutil, subprocess, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import vstplan as V  # noqa: E402

REPO = V.REPO
NGX = "implementations/nginx"


def git(root, *a):
    return subprocess.run(["git", "-C", root, *a], check=True, capture_output=True, text=True).stdout


def copy_repo(dst):
    for p in git(REPO, "ls-files", "-z").split("\0"):
        if not p or not os.path.isfile(os.path.join(REPO, p)):
            continue
        os.makedirs(os.path.join(dst, os.path.dirname(p)), exist_ok=True)
        shutil.copy2(os.path.join(REPO, p), os.path.join(dst, p))
    # the working tree's own (possibly uncommitted) scripts/vst
    for f in os.listdir(HERE):
        if os.path.isfile(os.path.join(HERE, f)):
            os.makedirs(os.path.join(dst, "scripts/vst"), exist_ok=True)
            shutil.copy2(os.path.join(HERE, f), os.path.join(dst, "scripts/vst", f))
    git(dst, "init", "-q")
    git(dst, "add", "-A")
    git(dst, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base")


def rows(root):
    return [r.split("\t") for r in V.ngx_rows(root)]


def units_staging(root, path):
    """nginx targets that stage implementations/nginx/<path>."""
    return {f"nginx/{r[0]}" for r in rows(root) if r[1] in V.NGX_STAGED and r[3] == path}


def append(root, p, text="\n(* touched *)\n"):
    with open(os.path.join(root, p), "a") as f:
        f.write(text)


def resha(root, ported):
    """Record the new sha256 of a ported file in units.tsv, as a real edit does."""
    new = V.sha(os.path.join(root, NGX, ported))
    tsv = os.path.join(root, NGX, "units.tsv")
    out = []
    for line in open(tsv):
        c = line.rstrip("\n").split("\t")
        if len(c) >= 5 and c[3] == ported:
            c[4] = new
            line = "\t".join(c) + "\n"
        out.append(line)
    open(tsv, "w").writelines(out)


def fps(root):
    return {t: V.fingerprint(t, root) for t in V.targets(root)}


def changed(a, b):
    return {t for t in a if a[t] != b.get(t)}


def fake_results(d, plan_rows, status="pass", only=None):
    for t, fp, dec, _ in plan_rows:
        if dec != "build" or (only and t not in only):
            continue
        o = os.path.join(d, V.slug(t))
        os.makedirs(o, exist_ok=True)
        name = t.split("/", 1)[1] if t.startswith("nginx/") else t
        open(os.path.join(o, "status"), "w").write(f"{name}\t{status}\t10s\tnginx/{name}\tok\t1\t1\t\n")
        open(os.path.join(o, "timing.tsv"), "w").write("theories/A.v\t3.5\t0\n")


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.root = os.path.join(self.tmp, "repo")
        copy_repo(self.root)
        self.ledger = os.path.join(self.tmp, "ledger")
        os.makedirs(self.ledger)
        self.n = 0

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def run_ci(self, mode, status="pass", only=None, record=True, **kw):
        """One CI run: plan, fake builds, record into the ledger if all passed."""
        self.n += 1
        d = os.path.join(self.tmp, f"run{self.n}")
        rows_ = V.plan(mode, self.ledger, root=self.root, **kw)
        V.write_plan(rows_, os.path.join(d, "plan"), mode)
        fake_results(os.path.join(d, "res"), rows_, status, only)
        if record:
            for impl in V.IMPLS:
                V.record(impl, os.path.join(d, "plan"), os.path.join(d, "res"), self.ledger,
                         f"c{self.n}", str(self.n), "push")
        return {r[0]: r[2] for r in rows_}, d


class Fingerprints(Base):
    def test_real_tree(self):
        ts = V.targets(REPO)
        self.assertEqual(len([t for t in ts if t.startswith("nginx/")]), 14)
        self.assertEqual(ts[-3:], ["haproxy/main", "haproxy/h1", "curl/main"])
        for t in ts:
            m = V.manifest(t, REPO)
            self.assertFalse([l for l in m if l.startswith("mismatch")], t)
            self.assertFalse([l for l in m if l.endswith("\tMISSING")], t)
            for need in ("flake.nix", "flake.lock", "implementations/haproxy/compcert-8135de0.patch",
                         "scripts/vst/build-target.sh"):
                self.assertIn(need, V.inputs(t, REPO)[0], t)

    def test_location_independent(self):
        self.assertEqual(fps(self.root), fps(REPO))

    def test_theory_only_change(self):
        used = set()
        for t in V.targets(self.root):
            used |= set(V.inputs(t, self.root)[0])
        free = sorted(p for p in git(self.root, "ls-files", "theories").split() if p not in used)
        self.assertTrue(free)
        a = fps(self.root)
        for p in free[:5] + ["README.md", ".github/workflows/ci.yml", "scripts/vst/test_vstplan.py"]:
            append(self.root, p)
        self.assertEqual(changed(a, fps(self.root)), set())

    def test_unit_file_change(self):
        r = next(r for r in rows(self.root) if r[1] == "unit" and len(units_staging(self.root, r[3])) == 1)
        a = fps(self.root)
        append(self.root, f"{NGX}/{r[3]}")
        resha(self.root, r[3])
        self.assertEqual(changed(a, fps(self.root)), {f"nginx/{r[0]}"})

    def test_shared_file_change(self):
        r = next(r for r in rows(self.root) if r[1] == "shared" and len(units_staging(self.root, r[3])) > 1)
        want = units_staging(self.root, r[3])
        a = fps(self.root)
        append(self.root, f"{NGX}/{r[3]}")
        resha(self.root, r[3])
        self.assertEqual(changed(a, fps(self.root)), want)

    def test_file_not_matching_units_tsv(self):
        r = next(r for r in rows(self.root) if r[1] == "unit")
        a = fps(self.root)
        append(self.root, f"{NGX}/{r[3]}")  # units.tsv not updated
        t = f"nginx/{r[0]}"
        self.assertNotEqual(a[t], V.fingerprint(t, self.root))
        self.assertIn(f"mismatch\t{NGX}/{r[3]}", V.manifest(t, self.root))

    def test_toolchain_change(self):
        a = fps(self.root)
        append(self.root, "flake.nix", "\n# touched\n")
        self.assertEqual(changed(a, fps(self.root)), set(a))
        b = fps(self.root)
        append(self.root, "implementations/haproxy/compcert-8135de0.patch", "\n")
        self.assertEqual(changed(b, fps(self.root)), set(a))
        c = fps(self.root)
        append(self.root, "scripts/vst/build-target.sh", "\n")
        self.assertEqual(changed(c, fps(self.root)), set(a))

    def test_build_scripts(self):
        a = fps(self.root)
        append(self.root, f"{NGX}/tools/audit.py", "\n")
        self.assertEqual(changed(a, fps(self.root)), {t for t in a if t.startswith("nginx/")})
        b = fps(self.root)
        append(self.root, "implementations/curl/setup.sh", "\n")
        self.assertEqual(changed(b, fps(self.root)), {"curl/main"})

    def test_shared_models(self):
        hap = re.findall(r"(?m)^_fvhttp/(\w+)\.v", V._read(os.path.join(self.root, "implementations/haproxy/_CoqProject")))
        curl = re.findall(r"_build/fvhttp/(\w+)\.v", V._read(os.path.join(self.root, "implementations/curl/Makefile")))
        only_hap = next(m for m in hap if m not in curl)
        both = next(m for m in hap if m in curl)
        a = fps(self.root)
        append(self.root, f"theories/{only_hap}.v")
        self.assertEqual(changed(a, fps(self.root)), {"haproxy/main"})
        b = fps(self.root)
        append(self.root, f"theories/{both}.v")
        self.assertEqual(changed(b, fps(self.root)), {"haproxy/main", "curl/main"})

    def test_haproxy_split(self):
        a = fps(self.root)
        h1 = sorted(p for p in git(self.root, "ls-files", "implementations/haproxy/h1/theories").split())[0]
        append(self.root, h1)
        self.assertEqual(changed(a, fps(self.root)), {"haproxy/h1"})
        b = fps(self.root)
        append(self.root, "implementations/haproxy/c/hap_h1.c", "\n")
        self.assertEqual(changed(b, fps(self.root)), {"haproxy/main", "haproxy/h1"})
        c = fps(self.root)
        top = sorted(p for p in git(self.root, "ls-files", "implementations/haproxy/theories").split())[0]
        append(self.root, top)
        self.assertEqual(changed(c, fps(self.root)), {"haproxy/main"})


class Plans(Base):
    def test_main_incremental(self):
        d1, _ = self.run_ci("main")
        self.assertEqual(set(d1.values()), {"build"})          # empty ledger: everything
        d2, _ = self.run_ci("main")
        self.assertEqual(set(d2.values()), {"reuse"})          # nothing changed: nothing
        append(self.root, "README.md")                         # a theory-only merge
        d3, _ = self.run_ci("main")
        self.assertEqual(set(d3.values()), {"reuse"})

    def test_cancelled_run_in_between(self):
        self.run_ci("main")
        r = next(r for r in rows(self.root) if r[1] == "unit" and len(units_staging(self.root, r[3])) == 1)
        append(self.root, f"{NGX}/{r[3]}"); resha(self.root, r[3])
        d, _ = self.run_ci("main", record=False)               # cancelled: records nothing
        self.assertEqual({t for t, x in d.items() if x == "build"}, {f"nginx/{r[0]}"})
        append(self.root, "README.md")                         # next merge, theory only
        d, _ = self.run_ci("main")
        self.assertEqual({t for t, x in d.items() if x == "build"}, {f"nginx/{r[0]}"})
        d, _ = self.run_ci("main")
        self.assertEqual(set(d.values()), {"reuse"})

    def test_failed_run_records_nothing(self):
        self.run_ci("main")
        append(self.root, "implementations/curl/setup.sh", "\n")
        d, _ = self.run_ci("main", status="fail")
        self.assertEqual({t for t, x in d.items() if x == "build"}, {"curl/main"})
        d, _ = self.run_ci("main")
        self.assertEqual({t for t, x in d.items() if x == "build"}, {"curl/main"})

    def test_partly_failed_run_records_the_passing_targets_only(self):
        append(self.root, "flake.lock", "\n")
        d, _ = self.run_ci("main", only={"haproxy/h1"})        # only h1 produced a result
        d, _ = self.run_ci("main")
        self.assertEqual({t for t, x in d.items() if x == "reuse"}, {"haproxy/h1"})

    def test_full_ignores_the_ledger(self):
        self.run_ci("main")
        d, _ = self.run_ci("full")
        self.assertEqual(set(d.values()), {"build"})

    def test_reverted_change_reuses(self):
        self.run_ci("main")
        p = os.path.join(self.root, "implementations/curl/setup.sh")
        old = V._read(p)
        append(self.root, "implementations/curl/setup.sh", "\n")
        self.run_ci("main")
        open(p, "w").write(old)
        d, _ = self.run_ci("main")
        self.assertEqual(set(d.values()), {"reuse"})

    def test_tampered_or_failed_entries_are_not_reused(self):
        self.run_ci("main")
        t = "curl/main"
        fp = V.fingerprint(t, self.root)
        d = os.path.join(self.ledger, "curl", V.slug(t), fp)
        st = V._read(os.path.join(d, "status"))
        open(os.path.join(d, "status"), "w").write(st.replace("\tpass\t", "\tfail\t"))
        self.assertIsNone(V.ledger_entry(self.ledger, t, fp))
        open(os.path.join(d, "status"), "w").write(st)
        m = json.load(open(os.path.join(d, "meta.json")))
        json.dump(dict(m, fp="0" * 64), open(os.path.join(d, "meta.json"), "w"))
        self.assertIsNone(V.ledger_entry(self.ledger, t, fp))
        os.remove(os.path.join(d, "meta.json"))
        self.assertIsNone(V.ledger_entry(self.ledger, t, fp))

    def test_pull_request(self):
        base = os.path.join(self.tmp, "base")
        shutil.copytree(self.root, base)
        r = next(r for r in rows(self.root) if r[1] == "unit" and len(units_staging(self.root, r[3])) == 1)
        append(self.root, f"{NGX}/{r[3]}"); resha(self.root, r[3])
        u = f"nginx/{r[0]}"
        # no ledger at all: unchanged targets are left to main, the changed one builds
        rows_ = V.plan("pr", None, None, base, self.root)
        self.assertEqual({t for t, d, *_ in [(x[0], x[2]) for x in rows_] if d == "build"}, {u})
        self.assertEqual({x[2] for x in rows_ if x[0] != u}, {"skip"})
        # the pull request's own ledger: a second push reuses the first push's result
        prl = os.path.join(self.tmp, "prl")
        os.makedirs(prl)
        V.write_plan(rows_, os.path.join(self.tmp, "p"), "pr")
        fake_results(os.path.join(self.tmp, "r"), rows_)
        V.record("nginx", os.path.join(self.tmp, "p"), os.path.join(self.tmp, "r"), prl, "x", "1", "pull_request")
        rows2 = {x[0]: x[2] for x in V.plan("pr", None, prl, base, self.root)}
        self.assertEqual(rows2[u], "reuse")
        # ... but main never reads it
        rows3 = {x[0]: x[2] for x in V.plan("main", self.ledger, root=self.root)}
        self.assertEqual(rows3[u], "build")
        # no base to compare with: build
        rows4 = {x[0]: x[2] for x in V.plan("pr", None, None, None, self.root)}
        self.assertEqual(set(rows4.values()), {"build"})

    def test_uncertain_inputs_build(self):
        shutil.rmtree(os.path.join(self.root, ".git"))         # no git: tracked files unknown
        self.run_ci("main", record=False)
        d = {x[0]: x for x in V.plan("main", self.ledger, root=self.root)}
        for t in ("haproxy/main", "haproxy/h1", "curl/main"):
            self.assertEqual(d[t][2], "build")
            self.assertIn("uncertain", d[t][3])

    def test_matrix_order_and_shape(self):
        rows_ = V.plan("full", None, root=self.root)
        m = V.write_plan(rows_, os.path.join(self.tmp, "p"), "full")
        self.assertEqual(len(m["nginx"]), 14)
        self.assertEqual(m["nginx"][0]["target"], "nginx/ngx_http_parse_request_line-proof-1.31.10")
        self.assertEqual([x["name"] for x in m["haproxy"]], ["h1", "main"])
        self.assertEqual(m["curl"], [{"target": "curl/main", "slug": "curl--main", "name": "main"}])

    def test_verdict(self):
        d, run = self.run_ci("main", only={"curl/main", "haproxy/main"})
        out = os.path.join(self.tmp, "v")
        self.assertEqual(V.verdict("curl", f"{run}/plan", f"{run}/res", self.ledger, None, out), 0)
        self.assertEqual(V.verdict("haproxy", f"{run}/plan", f"{run}/res", self.ledger, None, out), 1)  # h1 missing
        self.assertEqual(V.verdict("nginx", f"{run}/plan", f"{run}/res", self.ledger, None, out), 1)
        d, run = self.run_ci("main")
        self.assertEqual(V.verdict("nginx", f"{run}/plan", f"{run}/res", self.ledger, None, out), 0)
        d, run = self.run_ci("main")                           # everything reused
        self.assertEqual(V.verdict("nginx", f"{run}/plan", f"{run}/res", self.ledger, None, out), 0)
        summ = V._read(os.path.join(out, "SUMMARY.tsv")).splitlines()
        self.assertEqual(len(summ), 14)
        self.assertTrue(all(l.split("\t")[1] == "pass" for l in summ))
        self.assertIn("reused: same inputs verified by run", V._read(os.path.join(out, "report.md")))

    def test_prune(self):
        self.run_ci("main")
        old = datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(days=V.LEDGER_KEEP_DAYS + 1)
        p = os.path.join(self.tmp, "empty")
        os.makedirs(p); open(os.path.join(p, "plan.tsv"), "w").write("")
        for impl in V.IMPLS:
            V.record(impl, p, p, self.ledger, "c", "r", "push", now=old)
        left = [x for dp, dn, fn in os.walk(self.ledger) for x in fn]
        self.assertEqual(left, [])


def quiet(f):
    def g(*a, **k):
        with contextlib.redirect_stdout(io.StringIO()):
            return f(*a, **k)
    return g


V.verdict, V.record = quiet(V.verdict), quiet(V.record)

if __name__ == "__main__":
    unittest.main(verbosity=1)
