#!/usr/bin/env python3
"""Regression tests of scripts/vst/vstplan.py (docs/ci.md): which inputs each
VST target depends on, and that a run reuses a result only when a trusted run
verified exactly the same inputs: cache invalidation, dependency changes, a
cancelled or failed run in between, full builds, pull requests.
Runs on a copy of this repository's tracked files.
usage: python3 scripts/vst/test_vstplan.py"""
import contextlib, datetime, hashlib, io, json, os, re, shutil, subprocess, sys, tempfile, unittest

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
    # no background maintenance: its lock files vanish while a test copies the repository
    git(dst, "config", "maintenance.auto", "false")
    git(dst, "config", "gc.auto", "0")
    git(dst, "add", "-A")
    git(dst, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base")


def wr(path, text):
    with open(path, "w") as f:
        f.write(text)


def sha1(x):
    return hashlib.sha1(str(x).encode()).hexdigest()


def rows(root):
    return [r.split("\t") for r in V.ngx_rows(root)]


def units_staging(root, path):
    """nginx targets that stage implementations/nginx/<path>."""
    return {f"nginx/{r[0]}" for r in rows(root) if r[1] in V.NGX_STAGED and r[3] == path}


def e2e_units(root):
    return {l.split("\t")[1] for l in V._lines(root, f"{NGX}/e2e/units.txt")}


def solo_unit(root):
    """A unit file staged by one unit only, of a unit outside e2e/units.txt:
    changing it changes exactly one target."""
    mine = e2e_units(root)
    return next(r for r in rows(root) if r[1] == "unit" and r[0] not in mine
                and len(units_staging(root, r[3])) == 1)


def with_e2e(root, path, want):
    """want, plus e2e/nginx when its build reads path."""
    return set(want) | ({"e2e/nginx"} if path in V.inputs("e2e/nginx", root)[0] else set())


def append(root, p, text="\n(* touched *)\n"):
    with open(os.path.join(root, p), "a") as f:
        f.write(text)


def resha(root, ported):
    """Record the new sha256 of a ported file in units.tsv, as a real edit does."""
    new = V.sha(os.path.join(root, NGX, ported))
    tsv = os.path.join(root, NGX, "units.tsv")
    out = []
    for line in V._read(tsv).splitlines(True):
        c = line.rstrip("\n").split("\t")
        if len(c) >= 5 and c[3] == ported:
            c[4] = new
            line = "\t".join(c) + "\n"
        out.append(line)
    wr(tsv, "".join(out))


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
        wr(os.path.join(o, "status"), f"{name}\t{status}\t10s\tnginx/{name}\tok\t1\t1\t\n")
        wr(os.path.join(o, "timing.tsv"), "theories/A.v\t3.5\t0\n")
        if t.startswith("nginx/") or t.startswith("e2e/"):
            wr(os.path.join(o, "audit.out"), "Print Assumptions\n")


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
                         sha1(self.n), str(self.n), "push", root=self.root)
        return {r[0]: r[2] for r in rows_}, d


class Fingerprints(Base):
    def test_real_tree(self):
        ts = V.targets(REPO)
        self.assertEqual(len([t for t in ts if t.startswith("nginx/")]), 17)
        self.assertEqual(ts[-4:], ["haproxy/main", "haproxy/h1", "curl/main", "e2e/nginx"])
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
        r = solo_unit(self.root)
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
        self.assertEqual(changed(a, fps(self.root)), with_e2e(self.root, f"{NGX}/{r[3]}", want))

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
        h1 = re.findall(r"(?m)^_fvhttp/(\w+)\.v", V._read(os.path.join(self.root, "implementations/haproxy/h1/_CoqProject")))
        only_hap = next(m for m in hap if m not in curl and m in h1)
        both = next(m for m in hap if m in curl and m in h1)
        a = fps(self.root)
        append(self.root, f"theories/{only_hap}.v")
        self.assertEqual(changed(a, fps(self.root)), with_e2e(self.root, f"theories/{only_hap}.v", {"haproxy/main", "haproxy/h1"}))
        b = fps(self.root)
        append(self.root, f"theories/{both}.v")
        self.assertEqual(changed(b, fps(self.root)),
                         with_e2e(self.root, f"theories/{both}.v", {"haproxy/main", "haproxy/h1", "curl/main"}))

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
        d = fps(self.root)
        shared = re.findall(r"(?m)^_bridge/(\w+)\.v", V._read(os.path.join(self.root, "implementations/haproxy/h1/_CoqProject")))
        append(self.root, f"implementations/haproxy/bridge/{shared[0]}.v")
        self.assertEqual(changed(d, fps(self.root)), {"haproxy/main", "haproxy/h1"})

    def test_e2e_inputs(self):
        """e2e/nginx changes exactly when one of the files its build reads does."""
        files = V.inputs("e2e/nginx", self.root)[0]
        for f in V._lines(self.root, f"{NGX}/e2e/closure.txt"):
            self.assertIn(f, files)
        for need in (f"{NGX}/e2e/Link.v", f"{NGX}/e2e/axioms.txt", f"{NGX}/tools/build-e2e.sh",
                     f"{NGX}/tools/check-e2e.py", f"{NGX}/model/SpecHost.v"):
            self.assertIn(need, files)
        a = fps(self.root)
        append(self.root, f"{NGX}/e2e/Joint.v")
        self.assertEqual(changed(a, fps(self.root)), {"e2e/nginx"})
        b = fps(self.root)
        append(self.root, f"{NGX}/e2e/axioms.txt", "x\n")
        self.assertEqual(changed(b, fps(self.root)), {"e2e/nginx"})
        c = fps(self.root)
        th = next(f for f in V._lines(self.root, f"{NGX}/e2e/closure.txt") if f.startswith("theories/"))
        append(self.root, th)
        self.assertIn("e2e/nginx", changed(c, fps(self.root)))
        d = fps(self.root)
        append(self.root, f"{NGX}/tools/audit.py", "\n")       # not read by build-e2e.sh
        self.assertNotIn("e2e/nginx", changed(d, fps(self.root)))

    def test_e2e_units(self):
        """A unit file of a unit of e2e/units.txt changes e2e/nginx and that unit;
        a unit outside e2e/units.txt changes only itself."""
        mine = e2e_units(self.root)
        self.assertEqual(len(mine), 10)
        r = next(r for r in rows(self.root) if r[1] == "unit" and r[0] in mine
                 and len(units_staging(self.root, r[3])) == 1)
        a = fps(self.root)
        append(self.root, f"{NGX}/{r[3]}")
        resha(self.root, r[3])
        self.assertEqual(changed(a, fps(self.root)), {f"nginx/{r[0]}", "e2e/nginx"})
        r = next(r for r in rows(self.root) if r[1] == "unit" and r[0] not in mine
                 and len(units_staging(self.root, r[3])) == 1)
        b = fps(self.root)
        append(self.root, f"{NGX}/{r[3]}")
        resha(self.root, r[3])
        self.assertEqual(changed(b, fps(self.root)), {f"nginx/{r[0]}"})
        c = fps(self.root)
        append(self.root, f"{NGX}/{r[3]}")                     # units.tsv not updated
        self.assertEqual(changed(c, fps(self.root)), {f"nginx/{r[0]}"})
        self.assertFalse([l for l in V.manifest("e2e/nginx", self.root) if l.startswith("mismatch")])

    def test_e2e_bad_listing(self):
        append(self.root, f"{NGX}/e2e/closure.txt", "docs/x.md\n")
        with self.assertRaises(V.Uncertain):
            V.inputs("e2e/nginx", self.root)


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
        r = solo_unit(self.root)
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
        wr(p, old)
        d, _ = self.run_ci("main")
        self.assertEqual(set(d.values()), {"reuse"})

    def test_tampered_or_failed_entries_are_not_reused(self):
        self.run_ci("main")
        t = "curl/main"
        fp = V.fingerprint(t, self.root)
        d = os.path.join(self.ledger, "curl", V.slug(t), fp)
        st = V._read(os.path.join(d, "status"))
        wr(os.path.join(d, "status"), st.replace("\tpass\t", "\tfail\t"))
        self.assertIsNone(V.ledger_entry(self.ledger, t, fp))
        wr(os.path.join(d, "status"), st)
        m = json.loads(V._read(os.path.join(d, "meta.json")))
        wr(os.path.join(d, "meta.json"), json.dumps(dict(m, fp="0" * 64)))
        self.assertIsNone(V.ledger_entry(self.ledger, t, fp))
        os.remove(os.path.join(d, "meta.json"))
        self.assertIsNone(V.ledger_entry(self.ledger, t, fp))

    def test_pull_request(self):
        base = os.path.join(self.tmp, "base")
        shutil.copytree(self.root, base)
        r = solo_unit(self.root)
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
        V.record("nginx", os.path.join(self.tmp, "p"), os.path.join(self.tmp, "r"), prl, sha1("x"), "1", "pull_request",
                 root=self.root)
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
        for t in ("haproxy/main", "haproxy/h1", "curl/main", "e2e/nginx"):
            self.assertEqual(d[t][2], "build")
            self.assertIn("uncertain", d[t][3])

    def test_matrix_order_and_shape(self):
        rows_ = V.plan("full", None, root=self.root)
        m = V.write_plan(rows_, os.path.join(self.tmp, "p"), "full")
        self.assertEqual(len(m["nginx"]), 17)
        self.assertEqual(m["nginx"][0]["target"], "nginx/ngx_http_parse_request_line-proof-1.31.10")
        self.assertEqual([x["name"] for x in m["haproxy"]], ["h1", "main"])
        self.assertEqual(m["curl"], [{"target": "curl/main", "slug": "curl--main", "name": "main"}])

    def test_verdict(self):
        d, run = self.run_ci("main", only={"curl/main", "haproxy/main"})
        out = os.path.join(self.tmp, "v")
        self.assertEqual(V.verdict("curl", f"{run}/plan", f"{run}/res", self.ledger, None, out, root=self.root), 0)
        self.assertEqual(V.verdict("haproxy", f"{run}/plan", f"{run}/res", self.ledger, None, out, root=self.root), 1)  # h1 missing
        self.assertEqual(V.verdict("nginx", f"{run}/plan", f"{run}/res", self.ledger, None, out, root=self.root), 1)
        d, run = self.run_ci("main")
        self.assertEqual(V.verdict("nginx", f"{run}/plan", f"{run}/res", self.ledger, None, out, root=self.root), 0)
        d, run = self.run_ci("main")                           # everything reused
        self.assertEqual(V.verdict("nginx", f"{run}/plan", f"{run}/res", self.ledger, None, out, root=self.root), 0)
        summ = V._read(os.path.join(out, "SUMMARY.tsv")).splitlines()
        self.assertEqual(len(summ), 17)
        self.assertTrue(all(l.split("\t")[1] == "pass" for l in summ))
        self.assertIn("reused: same inputs verified by run", V._read(os.path.join(out, "report.md")))

    def test_prune(self):
        self.run_ci("main")
        old = datetime.datetime.now(datetime.timezone.utc) + datetime.timedelta(days=V.LEDGER_KEEP_DAYS + 1)
        p = os.path.join(self.tmp, "empty")
        os.makedirs(p); wr(os.path.join(p, "plan.tsv"), "")
        for impl in V.IMPLS:
            V.record(impl, p, p, self.ledger, sha1("c"), "r", "push", now=old, root=self.root)
        left = [x for dp, dn, fn in os.walk(self.ledger) for x in fn]
        self.assertEqual(left, [])


class Integrity(Base):
    """The verdict accepts only a complete plan for this checkout, and the
    ledger only well-formed, attributable, recent entries."""

    def setUp(self):
        super().setUp()
        _, self.run = self.run_ci("main")                       # ledger with every target
        self.plan = os.path.join(self.run, "plan")
        self.out = os.path.join(self.tmp, "v")

    def verdict(self, impl="nginx", res=None):
        return V.verdict(impl, self.plan, res or os.path.join(self.run, "res"), self.ledger, None, self.out,
                         root=self.root)

    def edit_plan(self, f):
        p = os.path.join(self.plan, "plan.tsv")
        lines = V._read(p).splitlines(True)
        wr(p, "".join(f(lines)))

    def test_valid(self):
        self.assertEqual(self.verdict(), 0)
        self.assertEqual(V.plan_errors("nginx", self.plan, self.root), [])

    def test_missing_target(self):
        self.edit_plan(lambda ls: [l for l in ls if "parse_chunked" not in l])
        self.assertEqual(self.verdict(), 1)
        self.assertTrue(any("missing from the plan" in e for e in V.plan_errors("nginx", self.plan, self.root)))

    def test_duplicate_target(self):
        self.edit_plan(lambda ls: ls + [l for l in ls if "parse_chunked" in l])
        self.assertEqual(self.verdict(), 1)

    def test_unknown_target(self):
        self.edit_plan(lambda ls: ls + ["nginx/ngx_bogus\t" + "0" * 64 + "\tbuild\tx\n"])
        self.assertEqual(self.verdict(), 1)

    def test_decisions_by_mode(self):
        orig = V._read(os.path.join(self.plan, "plan.tsv")).splitlines(True)

        def to(dec, mode):
            def f(_):
                ls = list(orig)
                ls = [l.replace("\tbuild\t", f"\t{dec}\t", 1) if "parse_chunked" in l else l for l in ls]
                return [f"# mode {mode}\n" if l.startswith("# mode") else l for l in ls]
            return f
        self.edit_plan(to("skip", "main"))
        self.assertEqual(self.verdict(), 1)                         # main: no skip
        self.edit_plan(to("reuse", "full"))
        self.assertEqual(self.verdict(), 1)                         # full: no reuse
        self.edit_plan(to("defer", "pr"))
        self.assertEqual(self.verdict(), 1)                         # pr: no defer
        self.edit_plan(to("defer", "full"))
        self.assertEqual(self.verdict(), 1)                         # full: no defer
        self.edit_plan(to("maybe", "pr"))
        self.assertEqual(self.verdict(), 1)                         # unknown decision
        self.edit_plan(to("build", "sometimes"))
        self.assertEqual(self.verdict(), 1)                         # unknown mode

    def test_plan_for_other_inputs(self):
        append(self.root, f"{NGX}/tools/audit.py", "\n")           # checkout differs from the plan
        self.assertEqual(self.verdict(), 1)
        self.assertEqual(self.verdict("curl"), 0)

    def test_result_of_another_target(self):
        res = os.path.join(self.run, "res")
        a, b = sorted(x for x in os.listdir(res) if x.startswith("nginx--"))[:2]
        shutil.copy(os.path.join(res, b, "status"), os.path.join(res, a, "status"))
        self.assertEqual(self.verdict(), 1)

    def test_record_refuses_invalid_plan(self):
        self.edit_plan(lambda ls: [l for l in ls if "parse_chunked" not in l])
        led = os.path.join(self.tmp, "l2")
        self.assertEqual(V.record("nginx", self.plan, os.path.join(self.run, "res"), led, sha1(1), "1", "push",
                                  root=self.root), 0)

    def test_record_needs_e2e_audit(self):
        res = os.path.join(self.run, "res")
        os.remove(os.path.join(res, "e2e--nginx", "audit.out"))
        led = os.path.join(self.tmp, "l2")
        self.assertEqual(V.record("e2e", self.plan, res, led, sha1(1), "1", "push", root=self.root), 0)
        t = "e2e/nginx"
        fp, d = self.entry(t)
        self.assertTrue(V.ledger_entry(self.ledger, t, fp))
        os.remove(os.path.join(d, "audit.out"))
        self.assertIsNone(V.ledger_entry(self.ledger, t, fp))

    def test_record_needs_nginx_audit(self):
        res = os.path.join(self.run, "res")
        for x in os.listdir(res):
            if x.startswith("nginx--"):
                os.remove(os.path.join(res, x, "audit.out"))
        led = os.path.join(self.tmp, "l2")
        self.assertEqual(V.record("nginx", self.plan, res, led, sha1(1), "1", "push", root=self.root), 0)

    def entry(self, t):
        fp = V.fingerprint(t, self.root)
        return fp, os.path.join(self.ledger, V.impl_of(t), V.slug(t), fp)

    def test_ledger_entry_checks(self):
        t = "nginx/ngx_http_validate_host-proof"
        fp, d = self.entry(t)
        self.assertTrue(V.ledger_entry(self.ledger, t, fp))
        meta = json.loads(V._read(os.path.join(d, "meta.json")))
        st = V._read(os.path.join(d, "status"))
        bad_meta = [dict(meta, format=0), {k: v for k, v in meta.items() if k != "format"},
                    dict(meta, commit="c1"), dict(meta, run=""), dict(meta, target="nginx/x"),
                    dict(meta, date="2000-01-01"), dict(meta, date="2999-01-01"), dict(meta, date="soon")]
        for m in bad_meta:
            wr(os.path.join(d, "meta.json"), json.dumps(m))
            self.assertIsNone(V.ledger_entry(self.ledger, t, fp), m)
        wr(os.path.join(d, "meta.json"), json.dumps(meta))
        bad_status = [st.replace("ngx_http_validate_host-proof\t", "ngx_http_parse_chunked-proof\t", 1),
                      st.replace("nginx/ngx_http_validate_host-proof", "nginx/ngx_http_parse_chunked-proof"),
                      "\t".join(st.split("\t")[:4]) + "\n", st.replace("\tpass\t", "\tfail\t")]
        for b in bad_status:
            wr(os.path.join(d, "status"), b)
            self.assertIsNone(V.ledger_entry(self.ledger, t, fp), b)
        wr(os.path.join(d, "status"), st)
        os.remove(os.path.join(d, "audit.out"))
        self.assertIsNone(V.ledger_entry(self.ledger, t, fp))
        self.assertIsNone(V.ledger_entry(self.ledger, t, "-"))
        # each of these falls back to a build
        self.assertEqual({x[0]: x[2] for x in V.plan("main", self.ledger, root=self.root)}[t], "build")

    def test_other_targets_status_identity(self):
        t = "haproxy/h1"
        fp, d = self.entry(t)
        st = V._read(os.path.join(d, "status"))
        wr(os.path.join(d, "status"), st.replace("haproxy/h1\t", "haproxy/main\t", 1))
        self.assertIsNone(V.ledger_entry(self.ledger, t, fp))


class LateReuse(Base):
    """A run planned while an earlier run on main was still building finds,
    just before building, that the earlier run has verified the same inputs."""

    def setUp(self):
        super().setUp()
        self.d = os.path.join(self.tmp, "late")
        self.rows = V.plan("main", self.ledger, root=self.root)      # empty ledger: build all
        V.write_plan(self.rows, os.path.join(self.d, "plan"), "main")
        self.run_ci("main")                                            # the earlier run lands
        self.res = os.path.join(self.d, "res")
        self.late = {t: V.late_reuse(t, self.ledger, self.res, self.root) for t, *_ in self.rows}

    def test_reused_not_built(self):
        self.assertTrue(all(self.late.values()))
        self.assertEqual(V.verdict("nginx", os.path.join(self.d, "plan"), self.res, self.ledger, None,
                                   os.path.join(self.tmp, "v"), root=self.root), 0)
        self.assertIn("reused after planning", V._read(os.path.join(self.tmp, "v", "report.md")))

    def test_provenance_kept(self):
        t = "curl/main"
        fp = V.fingerprint(t, self.root)
        e = os.path.join(self.ledger, "curl", V.slug(t), fp, "meta.json")
        before = V._read(e)
        V.record("curl", os.path.join(self.d, "plan"), self.res, self.ledger, sha1("late"), "99", "push",
                 root=self.root)
        self.assertEqual(V._read(e), before)                          # still the earlier run's
        # and an entry lost in between is put back with the earlier run's provenance
        shutil.rmtree(os.path.dirname(e))
        V.record("curl", os.path.join(self.d, "plan"), self.res, self.ledger, sha1("late"), "99", "push",
                 root=self.root)
        self.assertEqual(json.loads(V._read(e)), json.loads(before))

    def test_nothing_to_reuse(self):
        append(self.root, "implementations/curl/setup.sh", "\n")
        self.assertFalse(V.late_reuse("curl/main", self.ledger, os.path.join(self.tmp, "r2"), self.root))
        self.assertFalse(os.path.exists(os.path.join(self.tmp, "r2", "curl--main")))

    def test_bad_provenance(self):
        for bad in ({"fp": "0" * 64}, {"commit": "x"}, {"target": "haproxy/main"}, {"format": 0}):
            p = os.path.join(self.res, "curl--main", "reused.json")
            m = json.loads(V._read(p))
            wr(p, json.dumps(dict(m, **bad)))
            self.assertEqual(V.verdict("curl", os.path.join(self.d, "plan"), self.res, self.ledger, None,
                                       os.path.join(self.tmp, "v"), root=self.root), 1, bad)
            wr(p, json.dumps(m))
        os.remove(os.path.join(self.res, "nginx--ngx_http_validate_host-proof", "audit.out"))
        self.assertEqual(V.verdict("nginx", os.path.join(self.d, "plan"), self.res, self.ledger, None,
                                   os.path.join(self.tmp, "v"), root=self.root), 1)


class RecordOne(Base):
    """A main run records a target as soon as its build passes, so another run
    waiting on the same inputs reuses it before this run's verdict job."""

    def setUp(self):
        super().setUp()
        self.rows = V.plan("main", self.ledger, root=self.root)
        self.res = os.path.join(self.tmp, "res")
        fake_results(self.res, self.rows)
        self.unit = os.path.join(self.tmp, "unit")

    def rec(self, t, fp=None):
        return V.record_one(t, fp or V.fingerprint(t, self.root), self.res, self.unit, sha1(t), "5-1", "push",
                            root=self.root)

    def test_recorded_and_reused(self):
        for t in ("nginx/ngx_http_validate_host-proof", "curl/main", "haproxy/h1"):
            self.assertTrue(self.rec(t), t)
            out = os.path.join(self.tmp, "o")
            self.assertTrue(V.late_reuse(t, [self.ledger, self.unit], out, self.root), t)
            self.assertTrue(V.reused_meta(out, t, V.fingerprint(t, self.root)))

    def test_audit_must_match_fv_nginx(self):
        t = "nginx/ngx_http_process_request_header-proof"   # fv-nginx: extra Verif_hash_find.base_aligned8
        self.assertIsNone(self.rec(t))
        p = os.path.join(self.res, V.slug(t), "status")
        u = t.split("/", 1)[1]
        wr(p, f"{u}\tpass\t10s\tnginx/{u}\textra\t1\t1\tVerif_hash_find.base_aligned8\n")
        self.assertTrue(self.rec(t))

    def test_refusals(self):
        t = "curl/main"
        self.assertIsNone(self.rec(t, fp="0" * 64))                       # inputs moved
        wr(os.path.join(self.res, V.slug(t), "status"), "curl/main\tfail\t1s\tx\n")
        self.assertIsNone(self.rec(t))                                    # failed build
        t = "nginx/ngx_http_validate_host-proof"
        os.remove(os.path.join(self.res, V.slug(t), "audit.out"))
        self.assertIsNone(self.rec(t))                                    # no audit
        t = "haproxy/main"
        wr(os.path.join(self.res, V.slug(t), "reused.json"), "{}")
        self.assertIsNone(self.rec(t))                                    # not its own build
        self.assertFalse(os.path.exists(os.path.join(self.unit, "curl")))


class Defer(Base):
    """A push to main whose target has the same inputs as the commit that
    introduced them defers to that commit's run while it is in progress."""
    def commit(self, msg):
        git(self.root, "add", "-A")
        git(self.root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "--allow-empty", "-m", msg)
        return git(self.root, "rev-parse", "HEAD").strip()

    def setUp(self):
        super().setUp()
        self.c1 = self.commit("pad")                                # base's inputs again (base is the root)
        append(self.root, f"{NGX}/e2e/Link.v")
        self.c2 = self.commit("e2e change")                         # introduces e2e/nginx's inputs
        append(self.root, "README.md")
        self.c3 = self.commit("docs")
        append(self.root, "docs/ci.md")
        self.c4 = self.commit("docs again")

    def plan(self, flight):
        asked = []

        def f(c):
            asked.append(c)
            return flight.get(c)
        rows_ = V.plan("main", self.ledger, root=self.root, in_flight=f)
        return {r[0]: (r[2], r[3]) for r in rows_}, asked

    def test_origin(self):
        o = V.same_inputs_origin(self.root, fps(self.root))
        self.assertEqual(o.get("e2e/nginx"), self.c2)
        self.assertNotIn("nginx/ngx_http_validate_host-proof", o)   # unchanged since the root: not closed
        self.assertEqual(V.same_inputs_origin(self.root, fps(self.root), max_back=1), {})
        self.assertEqual(git(self.root, "worktree", "list").count("\n"), 1)  # worktree removed

    def test_defer_while_in_flight(self):
        p, asked = self.plan({self.c2: "77"})
        self.assertEqual(p["e2e/nginx"][0], "defer")
        self.assertIn("77", p["e2e/nginx"][1])
        self.assertEqual(asked, [self.c2])
        self.assertEqual({d for t, (d, _) in p.items() if t != "e2e/nginx"}, {"build"})

    def test_build_when_origin_run_finished(self):
        p, _ = self.plan({})                                        # failed, cancelled or done without recording
        self.assertEqual(p["e2e/nginx"][0], "build")

    def test_reuse_first(self):
        _, d = self.run_ci("main")
        p, asked = self.plan({self.c2: "77"})
        self.assertEqual(set(d for d, _ in p.values()), {"reuse"})
        self.assertEqual(asked, [])

    def test_changed_target_builds(self):
        append(self.root, f"{NGX}/e2e/Link.v")
        self.commit("e2e again")
        p, _ = self.plan({self.c2: "77"})
        self.assertEqual(p["e2e/nginx"][0], "build")

    def test_verdict_and_record(self):
        rows_ = V.plan("main", self.ledger, root=self.root, in_flight={self.c2: "77"}.get)
        d = os.path.join(self.tmp, "run")
        V.write_plan(rows_, os.path.join(d, "plan"), "main")
        self.assertEqual(V.read_plan(os.path.join(d, "plan"))[-1][2], "defer")
        self.assertEqual(json.loads(V._read(os.path.join(d, "plan", "plan.json")))["e2e"], [])
        fake_results(os.path.join(d, "res"), rows_)
        self.assertEqual(V.verdict("e2e", os.path.join(d, "plan"), os.path.join(d, "res"), self.ledger, None,
                                   os.path.join(d, "out"), root=self.root), 0)
        self.assertIn("defer", V._read(os.path.join(d, "out", "report.md")))
        V.record("e2e", os.path.join(d, "plan"), os.path.join(d, "res"), self.ledger, sha1(1), "1", "push",
                 root=self.root)
        self.assertFalse(os.path.exists(os.path.join(self.ledger, "e2e")) and
                         os.listdir(os.path.join(self.ledger, "e2e")))

    def test_no_github(self):
        for k in ("GITHUB_REPOSITORY", "GITHUB_TOKEN"):
            os.environ.pop(k, None)
        self.assertIsNone(V.github_run_in_flight(self.c2))


def quiet(f):
    def g(*a, **k):
        with contextlib.redirect_stdout(io.StringIO()):
            return f(*a, **k)
    return g


V.verdict, V.record, V.late_reuse, V.record_one = quiet(V.verdict), quiet(V.record), quiet(V.late_reuse), quiet(V.record_one)

if __name__ == "__main__":
    unittest.main(verbosity=1)
