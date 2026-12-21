#!/usr/bin/env python3
"""Consistency check of the proof asset registry (AR10; docs/asset-registry.md).

Reads registry/schema.json and registry/assets.json and fails (exit 1) on:

  schema       a missing or unknown key (x- keys excepted), a value outside
               its enumeration, a malformed id, an id whose line part is not
               the entry's line;
  source       a declaration that is not where the entry says (file, name,
               kind, library, module path, qualified name);
  statement    a statement text, hash, form, Section context or mechanical
               reading that differs from what scripts/ar_rocq.py reads from
               the source now; a printed statement that differs from the
               machine evidence;
  status       a proof status that the cited evidence does not support:
               the source status must be the one the source shows; PASSED,
               CHECKED, CLOSED and AXIOMS need machine evidence (Qed alone is
               never enough); the axioms must be those Print Assumptions
               listed;
  trust        a premise or logical-principle binder without a trust item,
               a global axiom without a LOGICAL_AXIOM item;
  computability a class whose machine condition fails (CLOSED for the
               constructive classes, an evaluation tactic for
               COMPUTED_WITNESS, a definition for EXECUTABLE_DEFINITION, no
               logical-principle premise for CONSTRUCTIVE_PROOF);
  scope        an implementation-level guarantee scope without an
               implementation-correspondence trust item, or a code-level
               scope outside implementations/;
  levels       an evidence level that its own system's source does not
               record for this result (each system keeps its own meaning);
  references   a missing file, script or index entry;
  duplicates   two entries with one id, one qualified name or one statement.

Warnings (no failure): a line number that moved, machine evidence collected
on an older version of a source file, a registry status more cautious than
the evidence.

usage:
  ar-check.py                 check; print a summary
  ar-check.py --report        also print the coverage report (markdown)
  ar-check.py --root DIR      check the registry under DIR (tests)
"""
import argparse, csv, fnmatch, glob, hashlib, json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ar_rocq  # noqa: E402

LOGIC_RE = re.compile(r"forall\s+\(?\s*\w+\s*:\s*Prop\s*\)?\s*,\s*\w+\s*\\/\s*~\s*\w+|\bClassical\b|\bLEM\b|\bDNE\b|\bLPO\b|\bMarkov\b")
EVAL_RE = re.compile(r"\b(vm_compute|native_compute|compute|cbv|decide|reflexivity)\b")
URL_RE = re.compile(r"^https://github\.com/tut1vog/fv-http/actions/runs/\d+(/job/\d+)?$")


class Checker:
    def __init__(self, root):
        self.root = root
        self.errors, self.warnings = [], []
        self._cache = {}

    # -- helpers -----------------------------------------------------------
    def err(self, where, msg):
        self.errors.append(f"{where}: {msg}")

    def warn(self, where, msg):
        self.warnings.append(f"{where}: {msg}")

    def path(self, rel):
        return os.path.join(self.root, rel)

    def read(self, rel):
        if rel not in self._cache:
            with open(self.path(rel), encoding="utf-8") as f:
                self._cache[rel] = f.read()
        return self._cache[rel]

    def json(self, rel):
        key = ("json", rel)
        if key not in self._cache:
            with open(self.path(rel), encoding="utf-8") as f:
                self._cache[key] = json.load(f)
        return self._cache[key]

    def keys(self, where, obj, spec):
        if not isinstance(obj, dict):
            self.err(where, "must be an object")
            return False
        for k in spec["required"]:
            if k not in obj:
                self.err(where, f"missing required key '{k}'")
        allowed = set(spec["required"]) | set(spec["optional"])
        for k in obj:
            if k not in allowed and not k.startswith("x-"):
                self.err(where, f"unknown key '{k}' (extension keys start with 'x-')")
        return True

    def enum(self, where, value, name):
        vals = self.schema["enums"][name]
        if value not in vals:
            self.err(where, f"'{value}' is not one of {name} {sorted(vals)}")
            return False
        return True

    # -- main --------------------------------------------------------------
    def run(self):
        try:
            self.schema = self.json("registry/schema.json")
        except (OSError, ValueError) as e:
            self.err("registry/schema.json", f"cannot be read: {e}")
            return
        try:
            reg = self.json("registry/assets.json")
        except (OSError, ValueError) as e:
            self.err("registry/assets.json", f"cannot be parsed: {e}")
            return
        if reg.get("schema") != self.schema["schema"]:
            self.err("registry/assets.json", f"schema '{reg.get('schema')}' is not '{self.schema['schema']}'")
        self.as_of = reg.get("as_of")
        if not isinstance(self.as_of, str) or not re.fullmatch(r"[0-9a-f]{7,40}", self.as_of or ""):
            self.err("registry/assets.json", "as_of must be a commit id")
        self.evidence = None
        ev = reg.get("machine_evidence")
        if ev:
            try:
                self.evidence = self.json(ev)
            except (OSError, ValueError) as e:
                self.err("registry/assets.json", f"machine_evidence {ev} cannot be read: {e}")
        entries = reg.get("entries")
        if not isinstance(entries, list):
            self.err("registry/assets.json", "entries must be a list")
            return
        self.entries = entries
        seen = {}
        for e in entries:
            where = e.get("id", "?") if isinstance(e, dict) else "?"
            if not isinstance(e, dict):
                self.err(where, "entry must be an object")
                continue
            self.entry(where, e)
        self.duplicates(entries)

    def entry(self, w, e):
        S = self.schema
        if not self.keys(w, e, S["fields"]["entry"]):
            return
        if not re.fullmatch(S["id_pattern"], str(e.get("id", ""))):
            self.err(w, f"id does not match {S['id_pattern']}")
        line = e.get("line")
        if line not in S["lines"]:
            self.err(w, f"line '{line}' is not one of {sorted(S['lines'])}")
        elif not str(e.get("id", "")).startswith(f"AR-{line}-"):
            self.err(w, f"id prefix does not name its line {line}")
        for l in e.get("also_lines", []):
            if l not in S["lines"]:
                self.err(w, f"also_lines '{l}' is not a line")
        if e.get("withdrawn"):
            return
        self.enum(w, e.get("kind"), "decl_kind")
        d = self.source(w, e)
        self.version(w, e)
        self.statement(w, e, d)
        axioms = self.proof_status(w, e, d)
        self.trust(w, e, axioms)
        self.computability(w, e, d)
        self.scope(w, e)
        self.levels(w, e)
        for i, ix in enumerate(e.get("indexes", [])):
            self.index_ref(f"{w}.indexes[{i}]", e, ix)

    # -- AR02: identity and source ---------------------------------------
    def source(self, w, e):
        src = e["source"]
        if not self.keys(f"{w}.source", src, self.schema["fields"]["source"]):
            return None
        if src.get("repo") != "tut1vog/fv-http":
            self.err(f"{w}.source", "repo must be tut1vog/fv-http (the only repository this registry reads)")
        rel = src.get("file", "")
        q = e.get("qualified_name", "")
        short = q.rsplit(".", 1)[-1]
        d = ar_rocq.find(self.root, rel, short)
        if isinstance(d, str):
            self.err(f"{w}.source", d)
            return None
        if d.kind != e.get("kind"):
            self.err(f"{w}.kind", f"source declares {short} with {d.kind}, entry says {e.get('kind')}")
        if d.line != src.get("line"):
            self.warn(f"{w}.source.line", f"{short} is now at line {d.line} of {rel} (entry: {src.get('line')})")
        lib, staged = ar_rocq.library_of(rel)
        if src.get("library") != lib:
            self.err(f"{w}.source.library", f"{rel} is compiled as {lib}, entry says {src.get('library')}")
        if bool(src.get("staged", False)) != staged:
            self.err(f"{w}.source.staged", f"must be {staged} for {rel}")
        if staged and not src.get("build"):
            self.err(f"{w}.source.build", "a staged (VST unit) source must name its build")
        mp = ".".join([os.path.splitext(os.path.basename(rel))[0]] + d.modules)
        if src.get("module_path") != mp:
            self.err(f"{w}.source.module_path", f"is {mp}, entry says {src.get('module_path')}")
        qn = ar_rocq.qualified(rel, d)
        if q != qn:
            self.err(f"{w}.qualified_name", f"the source gives {qn}, entry says {q}")
        if d.in_module_type:
            self.err(f"{w}.source", "a declaration inside a Module Type is not a result")
        return d

    def version(self, w, e):
        v = e["version"]
        if not self.keys(f"{w}.version", v, self.schema["fields"]["version"]):
            return
        if v.get("as_of") != self.as_of:
            self.err(f"{w}.version.as_of", f"'{v.get('as_of')}' is not the registry snapshot {self.as_of}")
        for h in v.get("history", []):
            if not (isinstance(h, dict) and re.fullmatch(r"[0-9a-f]{64}", h.get("statement_sha256", "")) and h.get("as_of")):
                self.err(f"{w}.version.history", "each item needs as_of and statement_sha256")

    # -- AR04: statement ---------------------------------------------------
    def statement(self, w, e, d):
        st = e["statement"]
        if not self.keys(f"{w}.statement", st, self.schema["fields"]["statement"]):
            return
        self.enum(f"{w}.statement.form", st.get("form"), "statement_form")
        self.enum(f"{w}.statement.parse", st.get("parse"), "parse")
        sha = ar_rocq.sha256(st.get("text", ""))
        if e["version"].get("statement_sha256") != sha:
            self.err(f"{w}.version.statement_sha256", "is not the sha256 of statement.text")
        if d is None:
            return
        if st.get("text") != d.statement:
            self.err(f"{w}.statement.text", f"differs from the source:\n    source: {d.statement[:300]}\n    entry:  {st.get('text', '')[:300]}")
        ctx = [c for _, cs in d.sections for c in cs]
        want = "SOURCE_WITH_SECTION" if ctx else "SOURCE"
        if st.get("form") != want:
            self.err(f"{w}.statement.form", f"must be {want} (Section context: {len(ctx)} sentences)")
        if ctx and st.get("section_context") != ctx:
            self.err(f"{w}.statement.section_context", "differs from the Section context sentences in the source")
        if not ctx and "section_context" in st:
            self.err(f"{w}.statement.section_context", "the declaration has no Section context")
        if st.get("parse") == "MECHANICAL":
            sp = ar_rocq.split_statement(d.statement)
            if sp is None:
                self.err(f"{w}.statement.parse", "MECHANICAL, but the mechanical reading does not apply")
            else:
                for k in ("binders", "premises", "conclusion"):
                    if st.get(k) != sp[k]:
                        self.err(f"{w}.statement.{k}", f"differs from the mechanical reading: {sp[k]!r}")
        elif st.get("parse") == "UNKNOWN":
            if st.get("binders") or st.get("premises"):
                self.err(f"{w}.statement", "parse UNKNOWN: binders and premises must be empty")
            if not st.get("conclusion"):
                self.err(f"{w}.statement.conclusion", "must not be empty")
        if "printed" in st:
            ev = (self.evidence or {}).get("entries", {}).get(e.get("qualified_name"), {})
            if st["printed"] != ev.get("printed"):
                self.err(f"{w}.statement.printed", "differs from the printed statement in the machine evidence")
            if e["version"].get("printed_sha256") != ar_rocq.sha256(st["printed"]):
                self.err(f"{w}.version.printed_sha256", "is not the sha256 of statement.printed")
        elif ctx:
            self.err(f"{w}.statement.printed", "a statement with Section context needs the printed (kernel) statement")

    # -- AR05: proof status ------------------------------------------------
    def proof_status(self, w, e, d):
        ps = e["proof_status"]
        if not self.keys(f"{w}.proof_status", ps, self.schema["fields"]["proof_status"]):
            return None
        for k in ("source", "compile", "kernel", "assumptions"):
            it = ps.get(k)
            if it is not None:
                self.keys(f"{w}.proof_status.{k}", it, self.schema["fields"]["status_item"])
        q = e.get("qualified_name")
        local = (self.evidence or {}).get("entries", {}).get(q)
        # source
        s = ps.get("source", {})
        if self.enum(f"{w}.proof_status.source.status", s.get("status"), "source_status") and d is not None:
            want = {"Qed": "QED", "Defined": "DEFINED", "BODY": "BODY", "Admitted": "ADMITTED",
                    "Abort": "ABORTED", "UNKNOWN": "UNKNOWN"}[d.end]
            if s.get("status") != want:
                self.err(f"{w}.proof_status.source.status", f"the source shows {want}")
        # compile
        c = ps.get("compile", {})
        if self.enum(f"{w}.proof_status.compile.status", c.get("status"), "compile_status"):
            self.status_evidence(f"{w}.proof_status.compile", e, c, ("PASSED", "FAILED"),
                                 lambda: local is not None and "printed" in local,
                                 lambda: local is not None and local.get("compiled_query") == "failed")
        k = ps.get("kernel", {})
        if self.enum(f"{w}.proof_status.kernel.status", k.get("status"), "kernel_status"):
            chk = (self.evidence or {}).get("rocqchk", {})
            mod = e["source"].get("library", "") + "." + os.path.splitext(os.path.basename(e["source"].get("file", "")))[0]
            self.status_evidence(f"{w}.proof_status.kernel", e, k, ("CHECKED", "FAILED"),
                                 lambda: bool(chk.get("ok")) and mod in chk.get("modules", []),
                                 lambda: chk.get("ok") is False and mod in chk.get("modules", []),
                                 local_only=True)
            if k.get("status") == "CHECKED" and c.get("status") != "PASSED":
                self.err(f"{w}.proof_status.kernel", "CHECKED needs compile PASSED")
        a = ps.get("assumptions", {})
        axioms = None
        if self.enum(f"{w}.proof_status.assumptions.status", a.get("status"), "assumption_status"):
            if a.get("status") == "CLOSED":
                axioms = []
                self.status_evidence(f"{w}.proof_status.assumptions", e, a, ("CLOSED",),
                                     lambda: local is not None and local.get("assumptions") == "closed", lambda: False)
                if "axioms" in a and a["axioms"]:
                    self.err(f"{w}.proof_status.assumptions.axioms", "must be empty when CLOSED")
            elif a.get("status") == "AXIOMS":
                axioms = a.get("axioms") or []
                if not axioms:
                    self.err(f"{w}.proof_status.assumptions.axioms", "AXIOMS needs the list of axioms")
                self.status_evidence(f"{w}.proof_status.assumptions", e, a, ("AXIOMS",),
                                     lambda: local is not None and local.get("assumptions") == "axioms"
                                     and sorted(local.get("axioms", [])) == sorted(axioms), lambda: False)
            else:
                if local is not None and local.get("assumptions") in ("closed", "axioms"):
                    self.warn(f"{w}.proof_status.assumptions", f"{a.get('status')}, but the machine evidence has Print Assumptions ({local.get('assumptions')})")
            for i, r in enumerate(a.get("evidence", [])):
                if r.get("kind") == "script":
                    self.script_covers(f"{w}.proof_status.assumptions.evidence[{i}]", e, r)
        return axioms

    def status_evidence(self, w, e, item, strong, local_yes, local_fail, local_only=False):
        """A status in `strong` needs machine evidence that supports it, is
        verified (not a bare CI reference) and is FRESH (AR-F01, AR-F02)."""
        st = item.get("status")
        refs = item.get("evidence", [])
        if not isinstance(refs, list):
            self.err(w, "evidence must be a list")
            return
        kinds, support = set(), set()
        for i, r in enumerate(refs):
            wi = f"{w}.evidence[{i}]"
            if not self.keys(wi, r, self.schema["fields"]["evidence_ref"]):
                continue
            if not self.enum(f"{wi}.kind", r.get("kind"), "evidence_ref_kind"):
                continue
            kinds.add(r["kind"])
            if r["kind"] == "ci-run":
                if self.ci_ref(wi, e, r, st, strong):
                    support.add("ci-run")
            elif r["kind"] == "doc":
                if not r.get("path") or not os.path.exists(self.path(r["path"].split("#")[0])):
                    self.err(wi, f"doc path {r.get('path')} does not exist")
            elif r["kind"] == "script":
                if r.get("script") not in self.schema["audit_scripts"] or not os.path.isfile(self.path(r["script"])):
                    self.err(wi, f"script {r.get('script')} is not a registered audit script")
            elif r["kind"] == "ar-local":
                if self.evidence is None:
                    self.err(wi, "ar-local cited, but the registry names no machine evidence")
                    continue
                fr = self.local_freshness(e)
                if fr == "FRESH":
                    support.add("ar-local")
                elif st in strong:
                    self.err(wi, f"the machine evidence for {e.get('qualified_name')} is {fr}: it was obtained on other "
                                 "sources and is history, not a current status (run scripts/ar-collect.py --write)")
        if st in strong:
            allowed = {"ar-local"} if local_only else {"ar-local", "ci-run"}
            if not (support & allowed):
                self.err(w, f"{st} needs verified, FRESH machine evidence ({'ar-local' if local_only else 'ar-local or CI_VERIFIED ci-run'}); "
                            "a Qed in the source, an audit script or a bare CI reference is not evidence of it")
            if "ar-local" in kinds:
                ok = local_fail() if st == "FAILED" else local_yes()
                if not ok:
                    self.err(w, f"{st} is not what registry/evidence/ar-local.json records for {e.get('qualified_name')}")
        elif st in ("NOT_RUN", "UNKNOWN", "NOT_AUDITED") and "ar-local" in kinds:
            self.err(w, f"{st} cites ar-local evidence; state what it shows instead")

    # -- AR-F01: CI evidence ---------------------------------------------
    def ci_runs(self):
        if "ci_runs" not in self._cache:
            try:
                self._cache["ci_runs"] = {r["job_id"]: r for r in self.json("registry/evidence/ci-runs.json")["runs"]}
            except (OSError, ValueError, KeyError):
                self._cache["ci_runs"] = {}
        return self._cache["ci_runs"]

    def ci_freshness(self, rec):
        """FRESH if the job's object holds the same files, with the content
        they had when the job checked them."""
        files = rec.get("object", {}).get("files", [])
        now = set()
        for p in rec.get("object", {}).get("paths", []):
            base = self.path(p)
            if os.path.isfile(base):
                now.add(p)
            for d, _, fs in os.walk(base, followlinks=True):
                now |= {os.path.relpath(os.path.join(d, f), self.root) for f in fs}
        if files and now != {f for f, _ in files}:
            return "STALE"
        for f, h in files:
            try:
                with open(self.path(f), "rb") as fh:
                    if hashlib.sha256(fh.read()).hexdigest() != h:
                        return "STALE"
            except OSError:
                return "STALE"
        return "FRESH" if rec.get("object", {}).get("files") else "UNKNOWN"

    def ci_ref(self, w, e, r, st, strong):
        """True if this ci-run supports status st."""
        ver = r.get("verification")
        if not self.enum(f"{w}.verification", ver, "ci_verification"):
            return False
        if not URL_RE.match(r.get("url", "")) or not re.fullmatch(r"[0-9a-f]{7,40}", r.get("commit", "")) or not r.get("job"):
            self.err(w, "a ci-run needs a GitHub Actions url of tut1vog/fv-http, a commit and the job name")
            return False
        if ver == "CI_REFERENCED":
            return False
        rec = self.ci_runs().get(r.get("job_id"))
        if rec is None:
            self.err(w, f"CI_VERIFIED, but job {r.get('job_id')} is not recorded in registry/evidence/ci-runs.json (scripts/ar-ci.py add)")
            return False
        ok = True
        if r.get("job") != rec["job"]:
            self.err(w, f"job is '{rec['job']}' in the record, citation says '{r.get('job')}'")
            ok = False
        if not rec["commit"].startswith(r.get("commit", "")):
            self.err(w, f"commit is {rec['commit'][:7]} in the record, citation says {r.get('commit')}")
            ok = False
        if r.get("url") != rec["url"]:
            self.err(w, "url is not the recorded job's")
            ok = False
        if r.get("conclusion") != rec["conclusion"]:
            self.err(w, f"conclusion is '{rec['conclusion']}' in the record, citation says '{r.get('conclusion')}'")
            ok = False
        want = {"success": "PASSED", "failure": "FAILED"}.get(rec["conclusion"])
        if st in strong and st != want:
            self.err(w, f"the job concluded '{rec['conclusion']}', which does not give {st}")
            ok = False
        if r.get("object") != rec.get("object", {}).get("paths"):
            self.err(w, f"object must be the recorded job's object {rec.get('object', {}).get('paths')}")
            ok = False
        rel = e["source"].get("file", "")
        if not any(rel == p or rel.startswith(p.rstrip("/") + "/") for p in rec.get("object", {}).get("paths", [])):
            self.err(w, f"job '{rec['job']}' verified {rec.get('object', {}).get('paths')}, not {rel}")
            ok = False
        fr = self.ci_freshness(rec)
        if fr != "FRESH" and ok:
            # history: kept, shown, but it supports nothing now
            self.warn(w, f"job {rec['job_id']} checked content that has changed since ({fr}): its result is history and supports no current status")
            ok = False
        return ok

    # -- AR-F02: freshness of the local machine evidence -----------------
    def fingerprint(self, files):
        try:
            parts = []
            for f in files:
                with open(self.path(f), "rb") as fh:
                    parts.append(f"{f}\t{hashlib.sha256(fh.read()).hexdigest()}\n")
        except OSError:
            return None
        return hashlib.sha256("".join(parts).encode()).hexdigest()

    def local_freshness(self, e):
        q = e.get("qualified_name")
        if self.evidence is None:
            return "UNKNOWN"
        rec = self.evidence.get("entries", {}).get(q)
        if not rec or not (rec.get("deps") or {}).get("inputs"):
            return "UNKNOWN"
        key = ("fresh", q)
        if key not in self._cache:
            fp = self.fingerprint(rec["deps"]["inputs"])
            self._cache[key] = "UNKNOWN" if fp is None else ("FRESH" if fp == rec["deps"]["inputs_fingerprint"] else "STALE")
        return self._cache[key]

    def script_covers(self, w, e, r):
        script = r.get("script")
        cov = self.schema["audit_scripts"].get(script)
        rel = e["source"].get("file", "")
        q = e.get("qualified_name", "")
        mod_name = ".".join(q.split(".")[1:])          # Module.name
        short = q.rsplit(".", 1)[-1]
        if cov is None:
            return
        if cov == "explicit":
            pat = re.compile(r"^Print Assumptions (?:%s|%s)\.$" % (re.escape(mod_name), re.escape(short)), re.M)
            if not pat.search(self.read(script)):
                self.err(w, f"{script} has no `Print Assumptions` line for {mod_name}")
        elif cov.startswith("manifest:"):
            man = cov.split(":", 1)[1]
            names = {l.split("\t")[0].strip() for l in self.read(man).splitlines() if l.strip() and not l.startswith("#")}
            if mod_name not in names:
                self.err(w, f"{mod_name} is not in {man}, so {script} does not audit it")
        elif not fnmatch.fnmatch(rel, cov):
            self.err(w, f"{script} audits {cov}, not {rel}")

    # -- AR06: trust base --------------------------------------------------
    def trust(self, w, e, axioms):
        items = e["trust"]
        if not isinstance(items, list):
            self.err(f"{w}.trust", "must be a list")
            return
        st = e["statement"]
        prem, binders = st.get("premises", []), st.get("binders", [])
        covered = {}
        glob_ax = set()
        for i, t in enumerate(items):
            wi = f"{w}.trust[{i}]"
            if not self.keys(wi, t, self.schema["fields"]["trust_item"]):
                continue
            self.enum(f"{wi}.class", t.get("class"), "trust_class")
            self.enum(f"{wi}.form", t.get("form"), "trust_form")
            if not str(t.get("text", "")).strip():
                self.err(wi, "text must not be empty")
            if t.get("form") in ("PREMISE", "TYPECLASS"):
                p = t.get("premise")
                if isinstance(p, int) and 0 <= p < len(prem):
                    key, txt = p, prem[p]
                elif isinstance(p, str) and re.fullmatch(r"b\d+", p) and int(p[1:]) < len(binders):
                    key, txt = p, binders[int(p[1:])]
                else:
                    self.err(wi, f"premise {p!r} names no premise (0..{len(prem) - 1}) or binder (b0..)")
                    continue
                if key in covered:
                    self.err(wi, f"premise {key} is classified twice")
                covered[key] = t
                if LOGIC_RE.search(txt) and t.get("class") != "LOGICAL_AXIOM":
                    self.err(wi, f"premise {key} states a logical principle and must be LOGICAL_AXIOM")
            elif "premise" in t:
                self.err(wi, "premise is only for form PREMISE")
            if t.get("form") == "GLOBAL_AXIOM":
                if t.get("class") != "LOGICAL_AXIOM":
                    self.err(wi, "a global axiom is LOGICAL_AXIOM")
                glob_ax.add(t.get("text"))
            if t.get("origin") is not None:
                self.level(f"{wi}.origin", e, t["origin"], only=("TB",))
            self.disposition(wi, t)
            if "ref" in t and (not isinstance(t["ref"], list) or not t["ref"]
                               or not all(isinstance(r, str) and r.startswith("A:") for r in t["ref"])):
                self.err(f"{wi}.ref", "must be a non-empty list of assumption ids (A:...) of registry/graph/semantic.json")
            if t.get("form") == "TYPECLASS" and not (isinstance(t.get("premise"), str) and t["premise"].startswith("b")):
                self.err(wi, "a TYPECLASS item names its binder (premise b<i>)")
        for j in range(len(prem)):
            if j not in covered:
                self.err(f"{w}.trust", f"premise {j} ({prem[j][:60]}) has no trust item (use class UNKNOWN if unclassified)")
        for j, b in enumerate(binders):
            if b.startswith("`") and covered.get(f"b{j}", {}).get("form") != "TYPECLASS":
                self.err(f"{w}.trust", f"binder b{j} ({b[:60]}) is a type class constraint without a TYPECLASS item")
            if LOGIC_RE.search(b) and f"b{j}" not in covered:
                self.err(f"{w}.trust", f"binder b{j} ({b[:60]}) is a logical-principle hypothesis without a LOGICAL_AXIOM item")
        if axioms is not None and set(axioms) != glob_ax:
            self.err(f"{w}.trust", f"GLOBAL_AXIOM items {sorted(glob_ax)} are not the audited axioms {sorted(axioms)}")
        if st.get("form") == "SOURCE_WITH_SECTION":
            hyps = [c for c in st.get("section_context", []) if re.match(r"(Hypothes[ie]s|Hypothesis)\b", c)]
            if hyps and not any(t.get("form") == "SECTION_HYPOTHESIS" for t in items if isinstance(t, dict)):
                self.err(f"{w}.trust", "the Section has hypotheses: classify them (form SECTION_HYPOTHESIS)")

    NEEDS_DISPOSITION = staticmethod(lambda t: t.get("form") in ("SCOPE", "OBLIGATION")
                                     or t.get("class") in ("IMPL_CORRESPONDENCE", "EXTERNAL_EVIDENCE"))

    def disposition(self, wi, t):
        """AR-F04: every correspondence, external-evidence and scope item says
        what becomes of it, so that none disappears from the trust-base summary."""
        d = t.get("disposition")
        if d is None:
            if self.NEEDS_DISPOSITION(t):
                self.err(wi, "a correspondence, external-evidence or scope item needs a disposition "
                             "(LINKED, SCOPE_NOTE, DISCHARGED, UNRESOLVED)")
            return
        if not self.enum(f"{wi}.disposition", d, "trust_disposition"):
            return
        if (d == "LINKED") != ("ref" in t):
            self.err(wi, "LINKED and ref go together")
        if (d == "DISCHARGED") != ("discharged_by" in t):
            self.err(wi, "DISCHARGED and discharged_by go together")
        if d == "DISCHARGED":
            ids = {e.get("id") for e in self.entries}
            for a in t.get("discharged_by") or ["?"]:
                if a not in ids:
                    self.err(f"{wi}.discharged_by", f"'{a}' is not a registered asset")

    # -- AR07: computability -----------------------------------------------
    def computability(self, w, e, d):
        c = e["computability"]
        if not self.keys(f"{w}.computability", c, self.schema["fields"]["computability"]):
            return
        if not self.enum(f"{w}.computability.class", c.get("class"), "computability"):
            return
        cls = c["class"]
        if not str(c.get("basis", "")).strip():
            self.err(f"{w}.computability.basis", "must say why")
        checks = c.get("checks", [])
        if not isinstance(checks, list):
            self.err(f"{w}.computability.checks", "must be a list")
            checks = []
        a = e["proof_status"].get("assumptions", {}).get("status")
        if cls in ("CONSTRUCTIVE_PROOF", "COMPUTED_WITNESS", "EXECUTABLE_DEFINITION"):
            if a != "CLOSED":
                self.err(f"{w}.computability", f"{cls} needs assumptions CLOSED (is {a})")
            if "assumptions-closed" not in checks:
                self.err(f"{w}.computability.checks", "must list assumptions-closed")
        if cls == "COMPUTED_WITNESS":
            if d is not None and not EVAL_RE.search(d.proof):
                self.err(f"{w}.computability", "COMPUTED_WITNESS, but the proof has no evaluation tactic")
            if "evaluation-tactic" not in checks:
                self.err(f"{w}.computability.checks", "must list evaluation-tactic")
        if cls == "EXECUTABLE_DEFINITION" and e.get("kind") not in ("Definition", "Fixpoint", "CoFixpoint", "Instance"):
            self.err(f"{w}.computability", "EXECUTABLE_DEFINITION is for definitions")
        if cls == "CONSTRUCTIVE_PROOF":
            if any(isinstance(t, dict) and t.get("class") == "LOGICAL_AXIOM" for t in e["trust"]):
                self.err(f"{w}.computability", "a result that assumes a logical principle is not CONSTRUCTIVE_PROOF without qualification: use ABSTRACT_EXISTENCE or UNKNOWN")
        for k in checks:
            if k not in ("assumptions-closed", "evaluation-tactic", "logical-premise", "abstract-parameter", "manual"):
                self.err(f"{w}.computability.checks", f"unknown check '{k}'")

    # -- model vs implementation -------------------------------------------
    def scope(self, w, e):
        s = e.get("guarantee_scope")
        if not self.enum(f"{w}.guarantee_scope", s, "guarantee_scope"):
            return
        if s in ("IMPLEMENTATION_MODEL", "SOURCE_CODE_CONDITIONAL"):
            if not any(isinstance(t, dict) and t.get("class") == "IMPL_CORRESPONDENCE" for t in e["trust"]):
                self.err(f"{w}.guarantee_scope", f"{s} needs an IMPL_CORRESPONDENCE trust item: the gap to the real implementation must be stated")
        if s == "SOURCE_CODE_CONDITIONAL" and not e["source"].get("file", "").startswith("implementations/"):
            self.err(f"{w}.guarantee_scope", "SOURCE_CODE_CONDITIONAL is for code-level results under implementations/")

    # -- AR08: evidence levels ---------------------------------------------
    def levels(self, w, e):
        lv = e["evidence_levels"]
        if not isinstance(lv, list):
            self.err(f"{w}.evidence_levels", "must be a list")
            return
        for i, l in enumerate(lv):
            self.level(f"{w}.evidence_levels[{i}]", e, l)

    def level(self, w, e, l, only=None):
        if not self.keys(w, l, self.schema["fields"]["evidence_level"]):
            return
        sysname = l.get("system")
        systems = self.schema["evidence_systems"]
        if sysname not in systems or (only and sysname not in only):
            self.err(w, f"system '{sysname}' is not one of {sorted(only or systems)}")
            return
        spec = systems[sysname]
        if l.get("value") not in spec["values"]:
            self.err(w, f"'{l.get('value')}' is not a value of {sysname} {spec['values']}")
            return
        if l.get("source") != spec["source"]:
            self.err(w, f"{sysname} is recorded in {spec['source']}, not {l.get('source')}")
            return
        if not os.path.isfile(self.path(spec["source"])):
            self.err(w, f"{spec['source']} does not exist")
            return
        r = getattr(self, "res_" + spec["resolver"].replace("-", "_"))
        msg = r(e, l)
        if msg:
            self.err(w, f"{sysname} {l.get('value')} at {l.get('locator')}: {msg}")

    def names(self, e):
        q = e.get("qualified_name", "")
        parts = q.split(".")
        mod_name = ".".join(parts[1:])
        return mod_name, parts[-1]

    def res_md_table(self, e, l):
        text = self.read(l["source"])
        mod_name, short = self.names(e)
        loc, col, val = l["locator"], l.get("column"), l["value"]
        header = None
        for line in text.splitlines():
            if not line.startswith("|"):
                header = None
                continue
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if header is None:
                header = cells
                continue
            if set("".join(cells)) <= set("-: "):
                continue
            if not cells[0].replace("*", "").replace("`", "").startswith(loc):
                continue
            if short not in line:
                return f"the row {loc} does not name {short}"
            if col is None:
                return "a markdown table level needs its column"
            if col not in header:
                return f"the table has no column '{col}'"
            return self.cell_has(cells[header.index(col)], short, val, col, loc)
        return f"no table row starts with '{loc}'"

    @staticmethod
    def cell_has(cell, short, val, col, loc):
        """val is in the cell; where the cell names several results
        (`a`（L5）；`b`（L6）), in the part that names this one."""
        cell = cell.replace("*", "")
        segs = [x for x in re.split(r"[；;]", cell) if short in x] or [cell]
        pat = r"(^|[\s（(）)，、/–+-])" + re.escape(val) + r"($|[\s）)（(，、；/–+-])"
        if not any(re.search(pat, x) for x in segs):
            return f"column '{col}' of row {loc} says '{cell[:100]}'"
        return None

    def res_md_section_table(self, e, l):
        """locator '<section number>|<row key>': the row of the table under
        the heading '### <section number> …' that names this result; the
        row key is the start of the row's first cell (a premise)."""
        text = self.read(l["source"])
        _, short = self.names(e)
        sec, _, key = l["locator"].partition("|")
        col = l.get("column")
        lines = text.splitlines()
        start = None
        for i, line in enumerate(lines):
            if re.match(r"^#{2,4} " + re.escape(sec) + r"\s", line):
                if short not in line:
                    return f"section {sec} is not about {short}"
                start = i
                break
        if start is None:
            return f"no section {sec}"
        header = None
        for line in lines[start + 1:]:
            if line.startswith("#"):
                break
            if not line.startswith("|"):
                header = None
                continue
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if header is None:
                header = cells
                continue
            if set("".join(cells)) <= set("-: "):
                continue
            if cells[0].replace("`", "").replace("*", "").startswith(key):
                if col not in header:
                    return f"the table has no column '{col}'"
                return self.cell_has(cells[header.index(col)], "\0", l["value"], col, key)
        return f"no row starting with '{key}' under section {sec}"

    def res_ev_theorems(self, e, l):
        mod_name, _ = self.names(e)
        if l["locator"] != mod_name:
            return f"locator must be the theorem name {mod_name}"
        for t in self.json(l["source"])["theorems"]:
            if t["ref"] == mod_name:
                return None if t["scope"] == l["value"] else f"theorems.json gives scope {t['scope']}"
        return f"{mod_name} is not registered in theorems.json"

    def res_ev_remediation(self, e, l):
        mod_name, _ = self.names(e)
        m = re.fullmatch(r"(RM-[A-Z0-9-]+)\.(R[1-4])", l["locator"])
        if not m:
            return "locator is <item id>.<R1..R4>"
        for it in self.json(l["source"])["items"]:
            if it["id"] == m.group(1):
                lay = it["layers"].get(m.group(2), {})
                if mod_name not in lay.get("evidence", []):
                    return f"{mod_name} is not evidence of {l['locator']}"
                return None if lay.get("status") == l["value"] else f"remediation.json gives {lay.get('status')}"
        return f"no item {m.group(1)}"

    def res_ev_impl_layer(self, e, l):
        mod_name, _ = self.names(e)
        for it in self.json(l["source"])["layers"]:
            if it["id"] == l["locator"]:
                if mod_name not in it.get("refs", []):
                    return f"{mod_name} is not a ref of layer {l['locator']}"
                return None if it.get("rating") == l["value"] else f"implementation-2.json gives {it.get('rating')}"
        return f"no layer {l['locator']}"

    def res_ev_r3(self, e, l):
        mod_name, _ = self.names(e)
        part = self.json(l["source"])["r3"]["r3_parts"].get(l["locator"])
        if part is None:
            return f"no R3 part {l['locator']}"
        if mod_name not in [x.get("ref") for x in part.get("evidence", [])]:
            return f"{mod_name} is not evidence of {l['locator']}"
        return None if part.get("status") == l["value"] else f"implementation-2.json gives {part.get('status')}"

    def res_tsv_legacy(self, e, l):
        mod_name, _ = self.names(e)
        if l["locator"] != mod_name:
            return f"locator must be the theorem name {mod_name}"
        for line in self.read(l["source"]).splitlines():
            c = line.split("\t")
            if c and c[0] == mod_name and len(c) > 1:
                return None if c[1] == l["value"] else f"the manifest gives class {c[1]}"
        return f"{mod_name} is not in the manifest"

    def res_tsv_closure(self, e, l):
        mod_name, _ = self.names(e)
        rows = [r for r in csv.reader((x for x in self.read(l["source"]).splitlines() if not x.startswith("#")), delimiter="\t")]
        head = rows[0]
        for r in rows[1:]:
            d = dict(zip(head, r))
            if d.get("id") == l["locator"]:
                if mod_name not in (d.get("bridge_theorem"), d.get("vst_statement")):
                    return f"row {l['locator']} is about {d.get('bridge_theorem')}"
                return None if d.get("link") == l["value"] else f"the map gives link {d.get('link')}"
        return f"no row {l['locator']}"

    # -- references to other indexes ---------------------------------------
    def index_ref(self, w, e, ix):
        if not isinstance(ix, dict) or "path" not in ix:
            self.err(w, "an index reference is {path, key?}")
            return
        p = ix["path"]
        if not os.path.isfile(self.path(p)):
            self.err(w, f"{p} does not exist")
            return
        mod_name, short = self.names(e)
        key = ix.get("key", mod_name)
        if key not in self.read(p):
            self.err(w, f"{p} does not mention {key}")

    # -- duplicates ----------------------------------------------------------
    def duplicates(self, entries):
        by = {}
        for e in entries:
            if not isinstance(e, dict):
                continue
            for k, v in (("id", e.get("id")), ("qualified_name", e.get("qualified_name")),
                         ("statement", (e.get("statement") or {}).get("text") if not e.get("withdrawn") else None)):
                if v is None:
                    continue
                by.setdefault((k, v), []).append(e.get("id"))
        for (k, v), ids in sorted(by.items(), key=lambda x: str(x)):
            if len(ids) > 1:
                self.err("registry", f"duplicate {k}: {', '.join(map(str, ids))}")

    # -- coverage report ---------------------------------------------------
    def coverage(self):
        """Registered entries per line, against the results docs/theorems.md
        indexes for that line and the declarations in the repository."""
        text = self.read("docs/theorems.md")
        rules = [("HTTP/1.1 主规范", "HTTP"), ("Profile", "PROF"), ("实现函数模型", "IMPL"), ("组合与端到端", "COMP"),
                 ("请求走私定义", "SD"), ("定义充分性", "DA"), ("执行语义", "ES"), ("不变量", "INV"), ("证明与证伪", "PF"),
                 ("互操作语言", "IL"), ("意图保持", "IP"), ("独立评价", "EV"), ("协议安全", "PS")]
        idx = {}
        cur = None
        for line in text.splitlines():
            if line.startswith("# "):
                cur = None
                continue
            m = re.match(r"^## (?:\d+\. )?(.*)", line)
            if m:
                cur = next((l for k, l in rules if k in m.group(1)), None)
                continue
            if not cur:
                continue
            mod = None
            for tok in re.findall(r"`([^`]+)`", line):
                m2 = re.fullmatch(r"([A-Z][A-Za-z0-9_]*)\.([a-z_][A-Za-z0-9_']*)", tok)
                if m2:
                    mod = m2.group(1)
                    idx.setdefault(cur, set()).add(tok)
                elif mod and re.fullmatch(r"[a-z_][A-Za-z0-9_']*", tok):
                    idx.setdefault(cur, set()).add(f"{mod}.{tok}")
        reg = {}
        for e in self.entries:
            if isinstance(e, dict) and not e.get("withdrawn"):
                for l in [e.get("line")] + e.get("also_lines", []):
                    reg.setdefault(l, set()).add(".".join(e.get("qualified_name", "").split(".")[1:]))
        rows = []
        for l in self.schema["lines"]:
            r = reg.get(l, set())
            i = idx.get(l, set())
            rows.append((l, len(r), len(i), len(r & i)))
        total = 0
        for f in glob.glob(self.path("theories/*.v")) + glob.glob(self.path("implementations/nginx/bridge/*.v")):
            with open(f, encoding="utf-8") as fh:
                total += len(re.findall(r"^\s*(?:Theorem|Lemma|Corollary)\s", fh.read(), re.M))
        return rows, total

    def status_counts(self):
        out = {}
        for e in self.entries:
            if not isinstance(e, dict) or e.get("withdrawn"):
                continue
            for k in ("compile", "kernel", "assumptions"):
                s = e.get("proof_status", {}).get(k, {}).get("status")
                out.setdefault(k, {}).setdefault(s, 0)
                out[k][s] += 1
            out.setdefault("computability", {}).setdefault(e.get("computability", {}).get("class"), 0)
            out["computability"][e.get("computability", {}).get("class")] += 1
            out.setdefault("guarantee_scope", {}).setdefault(e.get("guarantee_scope"), 0)
            out["guarantee_scope"][e.get("guarantee_scope")] += 1
            for t in e.get("trust", []):
                if isinstance(t, dict):
                    out.setdefault("trust", {}).setdefault(t.get("class"), 0)
                    out["trust"][t.get("class")] += 1
            for l in e.get("evidence_levels", []):
                if isinstance(l, dict):
                    out.setdefault("evidence_levels", {}).setdefault(l.get("system"), 0)
                    out["evidence_levels"][l.get("system")] += 1
        return out


def report(c):
    rows, total = c.coverage()
    print("## AR 登记覆盖率\n")
    print("| 研究线 | 已登记（含 also_lines） | docs/theorems.md 该节引用的名字 | 其中已登记 |")
    print("| --- | ---: | ---: | ---: |")
    for l, n, i, both in rows:
        print(f"| {l} | {n} | {i} | {both} |")
    n = sum(1 for e in c.entries if isinstance(e, dict) and not e.get("withdrawn"))
    print(f"\n已登记 {n} 条；theories/ 与 implementations/nginx/bridge/ 中共有 {total} 个 Theorem/Lemma/Corollary 声明。\n")
    print("## 状态分布\n")
    for k, v in c.status_counts().items():
        print(f"- {k}: " + "、".join(f"{a} {b}" for a, b in sorted(v.items(), key=lambda x: str(x[0]))))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")))
    ap.add_argument("--report", action="store_true")
    a = ap.parse_args()
    c = Checker(a.root)
    c.run()
    for m in c.warnings:
        print("warning: " + m)
    for m in c.errors:
        print("error: " + m)
    n = len(getattr(c, "entries", []) or [])
    if c.errors:
        print(f"{len(c.errors)} errors in {n} registry entries")
        return 1
    print(f"ok: {n} registry entries consistent with the sources, the machine evidence and the evidence systems ({len(c.warnings)} warnings)")
    if a.report:
        print()
        report(c)
    return 0


if __name__ == "__main__":
    sys.exit(main())
