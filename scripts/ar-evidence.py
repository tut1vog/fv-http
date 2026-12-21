#!/usr/bin/env python3
"""External evidence registry and its lifecycle (AR-III, AR21-AR30;
docs/ar-iii.md).

registry/evidence/external.json is maintained by hand.  It records, for the
evidence that the research lines have already collected (EV's frozen facts
and results, the validation runs, the nginx difference tests, the CI and
local machine checks):

  origins           who produced a record (a common source counts once)
  interpretations   human readings that a model or a yardstick rests on
  claims            layered claims: FORMAL -> MODEL -> IMPLEMENTATION ->
                    SYSTEM; each derivation names its basis and conditions
  evidence          type, reference and content fingerprint, origin and
                    derivation, applicability, reproducibility, lifecycle,
                    and its relation to each claim (SUPPORTS, REFUTES,
                    LIMITS_SCOPE, IRRELEVANT, UNKNOWN)
  conflicts         contradicting evidence kept side by side, with the
                    explanation; nothing is overwritten or deleted

The checker computes, and never reads from the file, the status of each
claim and the independence of its support.  Evidence types are not ranked
against each other; the AR-I/EV levels (L1-L4, EV-R, EV-IA) keep their own
meaning and are not touched here.  Evidence never turns an assumption of
the dependency graph (registry/graph/semantic.json) into anything but
ASSUMED.

usage:
  ar-evidence.py check           validate; fail on any error, and if the
                                 generated region of docs/ar-iii.md is stale
  ar-evidence.py write           rewrite the generated region of docs/ar-iii.md
  ar-evidence.py explain ID      the eight answers for one evidence record,
                                 or the status and support of one claim
  ar-evidence.py pin ID...       record the current content fingerprint of
                                 the named evidence (after reading it again);
                                 ALL-UNPINNED pins every record without one
  ar-evidence.py inventory       the inventory of AR21 (markdown)
  --root DIR                     use the registry under DIR (tests)
"""
import argparse, collections, datetime, glob, hashlib, importlib.util, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
EXTERNAL = "registry/evidence/external.json"
SEMANTIC = "registry/graph/semantic.json"
CI_RUNS = "registry/evidence/ci-runs.json"
EV = "evidence/ev"
REPORT = "docs/ar-iii.md"
BEGIN, END = "<!-- BEGIN ar-evidence (scripts/ar-evidence.py write) -->", "<!-- END ar-evidence -->"

LAYERS = ["FORMAL", "MODEL", "IMPLEMENTATION", "SYSTEM"]
TYPES = {
    # type: layers whose claims it may SUPPORT (REFUTES, LIMITS_SCOPE, UNKNOWN
    # and IRRELEVANT are open to every type: a counterexample can come from
    # anywhere).  Types are kinds, not ranks.
    "FORMAL_PROOF":               {"FORMAL", "MODEL"},
    "MACHINE_CHECK":              {"FORMAL", "MODEL"},
    "MODEL_COMPUTATION":          {"MODEL"},
    "SPEC_CONFORMANCE":           {"MODEL"},
    "SOURCE_INSPECTION":          {"MODEL", "IMPLEMENTATION"},
    "DIFFERENTIAL_TEST":          {"MODEL", "IMPLEMENTATION"},
    "IMPLEMENTATION_OBSERVATION": {"MODEL", "IMPLEMENTATION", "SYSTEM"},
    "PUBLISHED_CASE":             {"IMPLEMENTATION", "SYSTEM"},
    "INDEPENDENT_REPLICATION":    {"MODEL", "IMPLEMENTATION", "SYSTEM"},
    "MODEL_DISCREPANCY":          set(),
    "EXPERT_JUDGEMENT":           {"MODEL", "IMPLEMENTATION", "SYSTEM"},
    "VERSION_RECORD":             {"IMPLEMENTATION"},
}
RELATIONS = ["SUPPORTS", "REFUTES", "LIMITS_SCOPE", "IRRELEVANT", "UNKNOWN"]
EV_VERDICT = {"SUPPORTED": "SUPPORTS", "REFUTED": "REFUTES", "OUT_OF_SCOPE": "LIMITS_SCOPE", "UNKNOWN": "UNKNOWN"}
LIFECYCLE = ["VALID", "EXPIRED", "SUPERSEDED", "WITHDRAWN", "UNKNOWN"]
TRANSITIONS = {             # from -> allowed to
    None:         set(LIFECYCLE),
    "UNKNOWN":    {"VALID", "EXPIRED", "SUPERSEDED", "WITHDRAWN"},
    "VALID":      {"EXPIRED", "SUPERSEDED", "WITHDRAWN"},
    "EXPIRED":    {"VALID", "SUPERSEDED", "WITHDRAWN"},
    "SUPERSEDED": set(),
    "WITHDRAWN":  set(),
}
REPRO = ["REPRODUCIBLE", "REPRODUCIBLE_LOCALLY", "ARCHIVED", "NOT_REPRODUCIBLE", "UNKNOWN"]
STATUSES = ["SUPPORTED", "SINGLE_SOURCE", "NOT_INDEPENDENT", "CONDITIONAL", "CONTESTED", "REFUTED",
            "SCOPE_LIMITED", "UNKNOWN", "UNSUPPORTED"]
SUPPORTISH = {"SUPPORTED", "SINGLE_SOURCE", "NOT_INDEPENDENT", "CONDITIONAL"}
EXCLUDING = {"SELF_GENERATED", "SHARED_INTERPRETATION", "CIRCULAR_PREMISE"}

KEYS = {
    "top":       ({"schema", "note", "as_of", "origins", "interpretations", "models", "claims", "evidence", "conflicts"}, set()),
    "origin":    ({"id", "label", "independent_of_model"}, {"note"}),
    "interp":    ({"id", "label", "source"}, {"note"}),
    "model":     ({"id", "label"}, {"note"}),
    "claim":     ({"id", "layer", "text", "versions", "source"},
                  {"assumption", "ev_claim", "assets", "model", "interpretation", "derived_from", "establishes", "note"}),
    "evidence":  ({"id", "type", "label", "ref", "fingerprint", "origin", "sources", "applicability", "collection",
                   "reproducibility", "lifecycle", "relations"},
                  {"interpretation", "generated_from_model", "derived_from", "inputs_from", "replicates", "assumes",
                   "machine", "graph_node", "note"}),
    "app":       ({"versions", "config", "platform", "model_version", "preconditions"}, {"artifact", "valid_until"}),
    "repro":     ({"status", "materials", "environment", "tools", "reviews"}, {"rerun"}),
    "life":      ({"status", "history"}, {"superseded_by"}),
    "relation":  ({"claim", "relation", "basis"}, {"ev_result", "note"}),
    "conflict":  ({"id", "claim", "evidence", "explanation", "resolution", "source"}, {"reading"}),
    "derivation": ({"from", "basis", "conditions"}, {"discharged"}),
    "discharge": ({"condition", "by", "basis"}, set()),
}


def sha(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def canon(o):
    return json.dumps(o, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def load_checker():
    spec = importlib.util.spec_from_file_location("ar_check", os.path.join(HERE, "ar-check.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


GRADES = ["SUPPORTED", "SINGLE_SOURCE", "NOT_INDEPENDENT"]   # a chain: each is weaker than the one before


def compose(premises, names, conditions):
    """AR-F06: the state of a derivation whose premises are all necessary.

    Not a minimum over STATUSES (which is not a linear order):
      - a REFUTED premise breaks the derivation; the target is then
        UNSUPPORTED by this path, not refuted;
      - a CONTESTED or UNKNOWN premise leaves the derivation unresolved
        (UNKNOWN), naming the premise;
      - an UNSUPPORTED or SCOPE_LIMITED premise gives no support
        (UNSUPPORTED);
      - otherwise the grade is the weakest premise grade on the chain
        SUPPORTED > SINGLE_SOURCE > NOT_INDEPENDENT, and the conditions are
        the premises' conditions together with the derivation's own; with
        any condition the status is CONDITIONAL and keeps that grade."""
    st = [p["status"] for p in premises]
    named = lambda pred: ", ".join(f"{n} ({p['status']})" for n, p in zip(names, premises) if pred(p["status"]))
    if not premises:
        return {"state": "NONE", "status": "UNSUPPORTED", "grade": None, "conditions": [], "why": "no premise"}
    if "REFUTED" in st:
        return {"state": "BROKEN", "status": "UNSUPPORTED", "grade": None, "conditions": [],
                "why": f"derivation broken by {named(lambda x: x == 'REFUTED')}; the claim itself is not refuted"}
    if any(x in ("CONTESTED", "UNKNOWN") for x in st):
        return {"state": "UNRESOLVED", "status": "UNKNOWN", "grade": None, "conditions": [],
                "why": f"unresolved premise {named(lambda x: x in ('CONTESTED', 'UNKNOWN'))}"}
    if any(x in ("UNSUPPORTED", "SCOPE_LIMITED") for x in st):
        return {"state": "UNSUPPORTED", "status": "UNSUPPORTED", "grade": None, "conditions": [],
                "why": f"unsupported premise {named(lambda x: x in ('UNSUPPORTED', 'SCOPE_LIMITED'))}"}
    grades = [p.get("grade") or p["status"] for p in premises]
    if any(g not in GRADES for g in grades):
        return {"state": "UNRESOLVED", "status": "UNKNOWN", "grade": None, "conditions": [], "why": f"premise grades {grades}"}
    g = max(grades, key=GRADES.index)
    conds = list(dict.fromkeys([x for p in premises for x in p.get("conditions", [])] + list(conditions)))
    return {"state": "HOLDS", "status": "CONDITIONAL" if conds else g, "grade": g, "conditions": conds,
            "why": f"derived (weakest premise grade {g})" + ("; conditions not established: " + "; ".join(conds) if conds else "")}


class Registry:
    def __init__(self, root, today=None):
        self.root = root
        self.today = today or datetime.date.today().isoformat()
        self.errors, self.warnings = [], []
        self._json, self._text = {}, {}
        self.x = self.json(EXTERNAL)
        self.sem = self.json(SEMANTIC) if self.exists(SEMANTIC) else {"nodes": []}
        self.sem_nodes = {n.get("id"): n for n in self.sem.get("nodes", [])}
        self.reg = self.json("registry/assets.json")
        self.assets = {e["id"]: e for e in self.reg["entries"]}
        self.ci = {r["job_id"]: r for r in self.json(CI_RUNS)["runs"]} if self.exists(CI_RUNS) else {}
        arc = load_checker()
        self.chk = arc.Checker(root)
        ev = self.reg.get("machine_evidence")
        self.chk.evidence = self.json(ev) if ev and self.exists(ev) else None
        self.ev_sources = {s["id"] for s in self.json(f"{EV}/sources.json")["sources"]}
        self.ev_claims = {c["id"] for c in self.json(f"{EV}/claims.json")["claims"]}
        self.ev_results = {}
        for rd in self.json(f"{EV}/results.json")["rounds"]:
            for r in rd["results"]:
                self.ev_results[r["id"]] = dict(r, round=rd["round"])
        self.ev_latest = {}
        for r in self.ev_results.values():
            self.ev_latest[r["claim"]] = r          # rounds are in order: the last one stands
        g = lambda k: {o.get("id"): o for o in self.x.get(k, []) if isinstance(o, dict)}
        self.origins, self.interps, self.models = g("origins"), g("interpretations"), g("models")
        self.claims, self.evidence, self.conflicts = g("claims"), g("evidence"), g("conflicts")

    # -- helpers -----------------------------------------------------------
    def path(self, rel):
        return os.path.join(self.root, rel)

    def exists(self, rel):
        return os.path.exists(self.path(rel))

    def json(self, rel):
        if rel not in self._json:
            with open(self.path(rel), encoding="utf-8") as f:
                self._json[rel] = json.load(f)
        return self._json[rel]

    def text(self, rel):
        if rel not in self._text:
            with open(self.path(rel), encoding="utf-8") as f:
                self._text[rel] = f.read()
        return self._text[rel]

    def err(self, where, msg):
        self.errors.append(f"{where}: {msg}")

    def warn(self, where, msg):
        self.warnings.append(f"{where}: {msg}")

    def keys(self, w, obj, kind):
        req, opt = KEYS[kind]
        if not isinstance(obj, dict):
            self.err(w, f"is not an object ({kind})")
            return False
        for k in sorted(req - set(obj)):
            self.err(w, f"missing key '{k}'")
        for k in sorted(set(obj) - req - opt):
            self.err(w, f"unknown key '{k}'")
        return not (req - set(obj))

    # -- references and fingerprints (S2) -----------------------------------
    def resolve(self, ref):
        """The content a reference names, as a string, or (None, why)."""
        if not isinstance(ref, dict) or not ref.get("path"):
            return None, "ref needs a path"
        p = ref["path"]
        if not self.exists(p) or not os.path.isfile(self.path(p)):
            return None, f"'{p}' does not exist"
        if "key" in ref:
            t = self.text(p)
            i = t.find(ref["key"])
            if i < 0:
                return None, f"'{p}' does not contain '{ref['key']}'"
            a, b = t.rfind("\n", 0, i) + 1, t.find("\n", i)
            return t[a:b if b >= 0 else len(t)].strip(), None
        if "id" in ref:
            hits = []

            def walk(o):
                if isinstance(o, dict):
                    if o.get("id") == ref["id"]:
                        hits.append(o)
                    for v in o.values():
                        walk(v)
                elif isinstance(o, list):
                    for v in o:
                        walk(v)
            walk(self.json(p))
            if not hits:
                return None, f"'{p}' has no object with id '{ref['id']}'"
            return canon(hits[0]), None
        if "pointer" in ref:
            o = self.json(p)
            for part in ref["pointer"].strip("/").split("/"):
                if isinstance(o, list) and "=" in part:
                    k, v = part.split("=", 1)
                    o = next((x for x in o if str(x.get(k)) == v), None)
                elif isinstance(o, dict):
                    o = o.get(part)
                else:
                    o = None
                if o is None:
                    return None, f"'{p}' has nothing at {ref['pointer']}"
            return canon(o), None
        return None, "ref needs key, id or pointer"

    # -- AR27: lifecycle ------------------------------------------------------
    def machine_freshness(self, e):
        m = e.get("machine")
        if not m:
            return None
        if m.get("kind") == "ci-run":
            r = self.ci.get(m.get("job_id"))
            return self.chk.ci_freshness(r) if r else "UNKNOWN"
        if m.get("kind") == "ar-local":
            a = self.assets.get(m.get("asset"))
            return self.chk.local_freshness(a) if a else "UNKNOWN"
        return "UNKNOWN"

    def lifecycle(self, e):
        return (e.get("lifecycle") or {}).get("status")

    # -- validation ---------------------------------------------------------
    def check(self):
        X = self.x
        w = EXTERNAL
        if X.get("schema") != "ar-external-evidence/1":
            self.err(w, "schema must be ar-external-evidence/1")
        self.keys(w, X, "top")
        for kind, coll, pre in (("origin", "origins", "ORIG-"), ("interp", "interpretations", "INT-"), ("model", "models", "M:"),
                                ("claim", "claims", "ARCL-"), ("evidence", "evidence", "AREV-"), ("conflict", "conflicts", "CONF-")):
            seen = set()
            for i, o in enumerate(X.get(coll, [])):
                ww = f"{coll}[{i}]({o.get('id') if isinstance(o, dict) else '?'})"
                self.keys(ww, o, kind)
                if not str(o.get("id", "")).startswith(pre):
                    self.err(ww, f"id must start with {pre}")
                if o.get("id") in seen:
                    self.err(ww, "duplicate id")
                seen.add(o.get("id"))
        for i in self.interps.values():
            _, why = self.resolve(i.get("source"))
            if why:
                self.err(i["id"], f"source: {why}")
        for c in self.claims.values():
            self.check_claim(c)
        for e in self.evidence.values():
            self.check_evidence(e)
        self.check_cycles()
        self.check_conflicts()
        self.check_assumptions()
        st = self.statuses()
        self.check_ev_consistency(st)
        self.check_conflict_readings(st)
        self.check_discharges(st)
        return self

    def discharge_verdict(self, cid, frm, x, status_of):
        """AR-F07, AR-F15: whether a discharge record lets a condition leave a
        derivation.  One judgement, used by the status computation, by this
        checker and by ar-delta.py (C10, C16):
          VALID    the basis is a claim that is SUPPORTED now; for an
                   assumption node it is that assumption's claim; for a
                   free-text condition the basis claim lists the condition
                   under "establishes"; when the derivation crosses layers
                   the basis is an implementation- or system-layer claim
          REVIEW   a free-text condition whose basis states no correspondence
                   with it: a person has to judge; the condition stays
          INVALID  anything else; the condition stays
        status_of(claim) gives the current status of a claim."""
        by, cond = x.get("by"), str(x.get("condition") or "")
        c, b = self.claims.get(cid, {}), self.claims.get(by)
        if b is None:
            return "INVALID", f"'{by}' is not a claim"
        if status_of(by) != "SUPPORTED":
            return "INVALID", f"'{by}' is {status_of(by)}, not SUPPORTED"
        p = self.claims.get(frm, {})
        if p.get("layer") in LAYERS and c.get("layer") in LAYERS and LAYERS.index(c["layer"]) > LAYERS.index(p["layer"]) \
                and LAYERS.index(b.get("layer", "FORMAL")) < LAYERS.index("IMPLEMENTATION"):
            return "INVALID", (f"the derivation crosses from {p['layer']} to {c['layer']}: a condition of it is discharged only by an "
                               f"implementation-layer claim, and '{by}' is {b.get('layer')}")
        if cond.startswith("A:"):
            return ("VALID", "") if b.get("assumption") == cond else ("INVALID", f"'{by}' is not the claim of {cond}")
        if cond in b.get("establishes", []):
            return "VALID", ""
        return "REVIEW", f"'{by}' does not state that it establishes this condition (add it to its establishes, or keep the condition)"

    def discharges(self):
        return [(c["id"], d["from"], x) for c in self.claims.values() for d in c.get("derived_from", []) if isinstance(d, dict)
                for x in d.get("discharged", []) if isinstance(x, dict)]

    def check_discharges(self, st):
        for cid, frm, x in self.discharges():
            if x.get("by") not in self.claims:
                continue
            v, why = self.discharge_verdict(cid, frm, x, lambda k: st.get(k, {}).get("status"))
            w = f"{cid}.derived_from({frm})"
            if v == "INVALID":
                self.err(w, f"condition '{x.get('condition')}' is discharged by '{x['by']}': {why}; the condition still counts, restore it")
            elif v == "REVIEW":
                self.warn(w, f"condition '{x.get('condition')}' is discharged by '{x['by']}', but {why}: needs review, the condition still counts")

    def check_conflict_readings(self, st):
        """AR-F05: a conflict's reading is what its explanation concluded
        when it was written.  It never sets the status; when the current
        evidence gives something else, the explanation needs review."""
        for k in self.conflicts.values():
            c = st.get(k.get("claim"))
            if c and k.get("resolution") == "EXPLAINED" and k.get("reading") != c["status"]:
                self.warn(k["id"], f"explained as {k.get('reading')}, but the current evidence gives {k['claim']} {c['status']}: "
                                   "the explanation needs review (it does not set the status)")

    def check_claim(self, c):
        w = c["id"]
        if c.get("layer") not in LAYERS:
            self.err(w, f"layer '{c.get('layer')}' is not one of {LAYERS}")
        if not c.get("versions"):
            self.err(w, "versions must name what the claim is about")
        _, why = self.resolve(c.get("source"))
        if why:
            self.err(w, f"source: {why}")
        a = c.get("assumption")
        if a is not None and self.sem_nodes.get(a, {}).get("kind") != "ASSUMPTION":
            self.err(w, f"assumption '{a}' is not an ASSUMPTION of {SEMANTIC}")
        if c.get("ev_claim") is not None and c["ev_claim"] not in self.ev_claims:
            self.err(w, f"ev_claim '{c['ev_claim']}' is not an EV claim")
        for x in c.get("assets", []):
            if x not in self.assets:
                self.err(w, f"asset '{x}' is not registered")
        if c.get("model") is not None and c["model"] not in self.models:
            self.err(w, f"model '{c['model']}' is not registered")
        if c.get("interpretation") is not None and c["interpretation"] not in self.interps:
            self.err(w, f"interpretation '{c['interpretation']}' is not registered")
        for i, d in enumerate(c.get("derived_from", [])):
            ww = f"{w}.derived_from[{i}]"
            if not self.keys(ww, d, "derivation"):
                continue
            p = self.claims.get(d["from"])
            if p is None:
                self.err(ww, f"'{d['from']}' is not a claim")
                continue
            if p.get("layer") in LAYERS and c.get("layer") in LAYERS:
                lp, lc = LAYERS.index(p["layer"]), LAYERS.index(c["layer"])
                if lc < lp:
                    self.err(ww, f"a {c['layer']} claim cannot be derived from a {p['layer']} claim (derivation goes up the layers)")
                if lc > lp and (not (d["conditions"] or d.get("discharged")) or not str(d["basis"]).strip()):
                    self.err(ww, f"crosses from {p['layer']} to {c['layer']} without a basis and conditions "
                             "(conditions kept, or discharged on an implementation-layer claim)")
            for cond in d["conditions"]:
                if str(cond).startswith("A:") and self.sem_nodes.get(cond, {}).get("kind") != "ASSUMPTION":
                    self.err(ww, f"condition '{cond}' is not an ASSUMPTION of {SEMANTIC}")
            for j, x in enumerate(d.get("discharged", [])):
                wx = f"{ww}.discharged[{j}]"
                if not self.keys(wx, x, "discharge"):
                    continue
                if x["condition"] in d["conditions"]:
                    self.err(wx, f"condition '{x['condition']}' is both kept and discharged")
                if x["by"] not in self.claims:
                    self.err(wx, f"discharge basis '{x['by']}' is not a claim")
                if not str(x["basis"]).strip():
                    self.err(wx, "a discharge needs a stated basis")
        est = c.get("establishes", [])
        if not isinstance(est, list) or not all(isinstance(y, str) and y.strip() for y in est):
            self.err(w, "establishes must be a list of condition texts")

    def check_evidence(self, e):
        w = e["id"]
        t = e.get("type")
        if t not in TYPES:
            self.err(w, f"type '{t}' is not one of {sorted(TYPES)}")
        if e.get("origin") not in self.origins:
            self.err(w, f"origin '{e.get('origin')}' is not registered")
        for s in e.get("sources", []):
            if s not in self.ev_sources:
                self.err(w, f"source '{s}' is not in {EV}/sources.json")
        if e.get("interpretation") is not None and e["interpretation"] not in self.interps:
            self.err(w, f"interpretation '{e['interpretation']}' is not registered")
        if e.get("generated_from_model") is not None and e["generated_from_model"] not in self.models:
            self.err(w, f"generated_from_model '{e['generated_from_model']}' is not registered")
        for k in ("derived_from", "inputs_from", "replicates"):
            for x in e.get(k, []):
                if x not in self.evidence:
                    self.err(w, f"{k} '{x}' is not registered evidence")
                elif x == w:
                    self.err(w, f"{k} names the record itself")
        for a in e.get("assumes", []):
            if self.sem_nodes.get(a, {}).get("kind") != "ASSUMPTION":
                self.err(w, f"assumes '{a}' is not an ASSUMPTION of {SEMANTIC}")
        if t == "INDEPENDENT_REPLICATION":
            reps = [self.evidence[x] for x in e.get("replicates", []) if x in self.evidence]
            if not reps:
                self.err(w, "an INDEPENDENT_REPLICATION names what it replicates")
            for r in reps:
                if self.roots(r["id"]) & self.roots(w):
                    self.err(w, f"replicates {r['id']} but shares its origin ({', '.join(sorted(self.roots(r['id']) & self.roots(w)))}): not independent")
        # S2 reference and fingerprint
        content, why = self.resolve(e.get("ref"))
        life = self.lifecycle(e)
        if why:
            self.err(w, f"ref: {why}")
        elif not e.get("fingerprint"):
            self.err(w, "fingerprint missing: read the record, then `ar-evidence.py pin " + w + "`")
        elif sha(content) != e["fingerprint"]:
            msg = "the referenced content changed since it was registered (fingerprint mismatch)"
            if life == "VALID":
                self.err(w, msg + ": a VALID record must be re-read and pinned again, or moved to EXPIRED / UNKNOWN")
            else:
                self.warn(w, msg)
        # AR24 applicability
        app = e.get("applicability")
        if self.keys(f"{w}.applicability", app, "app"):
            if not app["versions"] and any(r.get("relation") in ("SUPPORTS", "REFUTES") for r in e.get("relations", [])):
                self.err(w, "applicability.versions is empty: what it supports or refutes is unknown")
            art = app.get("artifact")
            if art is not None and self.sem_nodes.get(art, {}).get("kind") != "ARTIFACT":
                self.err(w, f"applicability.artifact '{art}' is not an ARTIFACT of {SEMANTIC}")
            vu = app.get("valid_until")
            if vu and vu < self.today and life == "VALID":
                self.err(w, f"valid_until {vu} has passed: the record is EXPIRED, not VALID")
        # AR25 reproducibility
        rp = e.get("reproducibility")
        if self.keys(f"{w}.reproducibility", rp, "repro"):
            if rp["status"] not in REPRO:
                self.err(w, f"reproducibility.status '{rp['status']}' is not one of {REPRO}")
            if rp["status"] in ("REPRODUCIBLE", "REPRODUCIBLE_LOCALLY", "ARCHIVED"):
                if not rp["materials"]:
                    self.err(w, f"{rp['status']} needs its materials")
                for m in rp["materials"]:
                    if not self.exists(m):
                        self.err(w, f"material '{m}' does not exist: the record cannot be {rp['status']}")
            if rp["status"] == "REPRODUCIBLE":
                rr = rp.get("rerun")
                if not rr or not rr.get("file") or not rr.get("command"):
                    self.err(w, "REPRODUCIBLE needs rerun {file, command}: where it is re-run")
                elif not self.exists(rr["file"]) or rr["command"] not in self.text(rr["file"]):
                    self.err(w, f"rerun: '{rr['file']}' does not run '{rr['command']}'")
        # AR27 lifecycle
        lf = e.get("lifecycle")
        if self.keys(f"{w}.lifecycle", lf, "life"):
            if lf["status"] not in LIFECYCLE:
                self.err(w, f"lifecycle.status '{lf['status']}' is not one of {LIFECYCLE}")
            prev = None
            for i, h in enumerate(lf["history"]):
                if not isinstance(h, dict) or not h.get("date") or not h.get("to") or not str(h.get("reason", "")).strip():
                    self.err(w, f"lifecycle.history[{i}] needs date, to and reason")
                    continue
                if h["to"] not in TRANSITIONS.get(prev, set()):
                    self.err(w, f"lifecycle {prev or '(new)'} -> {h['to']} is not an allowed transition")
                prev = h["to"]
            if not lf["history"]:
                self.err(w, "lifecycle.history is empty")
            elif prev != lf["status"]:
                self.err(w, f"lifecycle.status {lf['status']} is not where its history ends ({prev})")
            sb = lf.get("superseded_by")
            if lf["status"] == "SUPERSEDED":
                if sb not in self.evidence or sb == w:
                    self.err(w, f"SUPERSEDED needs superseded_by naming another registered record (got '{sb}')")
            elif sb is not None:
                self.err(w, "superseded_by is only for SUPERSEDED records")
        fr = self.machine_freshness(e)
        m = e.get("machine")
        if m is not None:
            if m.get("kind") == "ci-run" and m.get("job_id") not in self.ci:
                self.err(w, f"machine job {m.get('job_id')} is not in {CI_RUNS}")
            if m.get("kind") == "ar-local" and m.get("asset") not in self.assets:
                self.err(w, f"machine asset '{m.get('asset')}' is not registered")
            if fr != "FRESH" and life == "VALID":
                self.err(w, f"machine evidence is {fr}: it checked other sources and cannot be VALID")
        # AR23 relations
        if not e.get("relations"):
            self.err(w, "relations is empty: say what the evidence bears on (IRRELEVANT counts)")
        seen = set()
        for i, r in enumerate(e.get("relations", [])):
            ww = f"{w}.relations[{i}]"
            if not self.keys(ww, r, "relation"):
                continue
            c = self.claims.get(r["claim"])
            if c is None:
                self.err(ww, f"'{r['claim']}' is not a claim")
                continue
            if r["claim"] in seen:
                self.err(ww, f"two relations to {r['claim']}")
            seen.add(r["claim"])
            if r["relation"] not in RELATIONS:
                self.err(ww, f"relation '{r['relation']}' is not one of {RELATIONS}")
                continue
            if not str(r["basis"]).strip():
                self.err(ww, "basis is empty")
            if r["relation"] == "SUPPORTS" and t in TYPES and c.get("layer") not in TYPES[t]:
                self.err(ww, f"{t} cannot support a {c.get('layer')} claim (it supports {sorted(TYPES[t]) or 'nothing; it can only refute'})")
            if r["relation"] == "SUPPORTS" and c.get("layer") == "SYSTEM" and isinstance(app, dict) \
                    and (app.get("platform") in (None, "不适用") or app.get("config") in (None, "不适用")):
                self.err(ww, "a SYSTEM claim needs deployment evidence: the record names no platform and configuration")
            if r["relation"] in ("SUPPORTS", "REFUTES") and isinstance(app, dict):
                if not set(app.get("versions", [])) & set(c.get("versions", [])):
                    self.err(ww, f"{r['relation']} across versions: the evidence is about {app.get('versions')}, the claim about {c.get('versions')}")
            if "ev_result" in r:
                res = self.ev_results.get(r["ev_result"])
                if res is None:
                    self.err(ww, f"ev_result '{r['ev_result']}' is not an EV result")
                else:
                    if EV_VERDICT.get(res["verdict"]) != r["relation"]:
                        self.err(ww, f"{r['ev_result']} ({res['round']}) is {res['verdict']}; the relation must be {EV_VERDICT.get(res['verdict'])}, not {r['relation']}")
                    if c.get("ev_claim") != res["claim"]:
                        self.err(ww, f"{r['ev_result']} judges {res['claim']}, but {c['id']} is EV's {c.get('ev_claim')}")
        gn = e.get("graph_node")
        if gn is not None and not (gn == "E:AR-LOCAL" or gn.startswith("E:CI:")):
            self.err(w, "graph_node is only for machine evidence the dependency graph already has (E:AR-LOCAL, E:CI:<job>)")

    # -- AR26: independence ---------------------------------------------------
    def roots(self, eid, seen=None):
        """Origins of a record and of everything it is derived from."""
        seen = seen or set()
        if eid in seen or eid not in self.evidence:
            return set()
        seen.add(eid)
        e = self.evidence[eid]
        out = {e.get("origin")}
        for d in e.get("derived_from", []):
            out |= self.roots(d, seen)
        return out

    def check_cycles(self):
        for k in ("derived_from",):
            state = {}

            def dfs(u, stack):
                state[u] = 1
                for v in self.evidence.get(u, {}).get(k, []):
                    if state.get(v) == 1:
                        self.err(u, f"{k} cycle: {' -> '.join(stack + [u, v])} (circular derivation)")
                    elif v in self.evidence and not state.get(v):
                        dfs(v, stack + [u])
                state[u] = 2
            for u in self.evidence:
                if not state.get(u):
                    dfs(u, [])
        state = {}

        def dfc(u, stack):
            state[u] = 1
            for d in self.claims.get(u, {}).get("derived_from", []):
                v = d.get("from") if isinstance(d, dict) else None
                if state.get(v) == 1:
                    self.err(u, f"claim derivation cycle: {' -> '.join(stack + [u, v])}")
                elif v in self.claims and not state.get(v):
                    dfc(v, stack + [u])
            state[u] = 2
        for u in self.claims:
            if not state.get(u):
                dfc(u, [])

    def flags(self, e, c):
        f = []
        if e.get("generated_from_model") and e["generated_from_model"] == c.get("model"):
            f.append("SELF_GENERATED")
        if e.get("interpretation") and e["interpretation"] == c.get("interpretation"):
            f.append("SHARED_INTERPRETATION")
        prem = ({c["assumption"]} if c.get("assumption") else set()) | {
            x for d in c.get("derived_from", []) if isinstance(d, dict) for x in d.get("conditions", []) if str(x).startswith("A:")}
        if prem & set(e.get("assumes", [])):
            f.append("CIRCULAR_PREMISE")
        if e.get("derived_from"):
            f.append("DERIVED")
        if e.get("inputs_from"):
            f.append("SHARED_SAMPLE")
        return f

    def relations_of(self, cid):
        return [(e, r) for e in self.evidence.values() for r in e.get("relations", [])
                if isinstance(r, dict) and r.get("claim") == cid and self.lifecycle(e) != "WITHDRAWN"]

    def support(self, c):
        """Independence of a claim's current support (AR26)."""
        recs, groups = [], []
        for e, r in self.relations_of(c["id"]):
            if r.get("relation") != "SUPPORTS":
                continue
            fl = self.flags(e, c)
            cur = self.lifecycle(e) == "VALID"
            counted = cur and not (set(fl) & EXCLUDING)
            recs.append({"evidence": e["id"], "type": e.get("type"), "origin": e.get("origin"),
                         "roots": sorted(self.roots(e["id"])), "lifecycle": self.lifecycle(e), "flags": fl, "counted": counted})
            if counted:
                rs = self.roots(e["id"])
                merged = [g for g in groups if g & rs]
                for g in merged:
                    groups.remove(g)
                    rs |= g
                groups.append(rs)
        return {"records": recs, "independent_groups": [sorted(g) for g in groups]}

    # -- claim status (computed) ------------------------------------------------
    def statuses(self):
        """Claim status from the current (VALID) evidence only (AR-F05), and
        for derived claims from an explicit composition of the premises'
        states (AR-F06).  Conflict records are history: they explain, they
        never decide a status."""
        memo = {}

        def status(cid, stack=()):
            if cid in memo:
                return memo[cid]
            if cid in stack or cid not in self.claims:
                return {"status": "UNKNOWN", "grade": None, "conditions": [], "why": ["derivation cycle or unknown claim"],
                        "support": {"records": [], "independent_groups": []}, "relations": collections.Counter(), "derivation": None}
            c = self.claims[cid]
            rel = self.relations_of(cid)
            cur = [(e, r) for e, r in rel if self.lifecycle(e) == "VALID"]
            kinds = {r.get("relation") for _, r in cur}
            sup = self.support(c)
            why, grade, conds, deriv = [], None, [], None
            hist = sorted({e["id"] for e, r in rel if self.lifecycle(e) != "VALID" and r.get("relation") in ("SUPPORTS", "REFUTES")})
            if hist:
                why.append("history, not counted: " + ", ".join(hist))
            if "REFUTES" in kinds and "SUPPORTS" in kinds:
                s = "CONTESTED"
                why.append("valid supporting and refuting evidence")
            elif "REFUTES" in kinds:
                s = "REFUTED"
            elif "SUPPORTS" in kinds:
                formal = c.get("layer") in ("FORMAL", "MODEL") and any(
                    x["counted"] and x["type"] in ("FORMAL_PROOF", "MACHINE_CHECK") for x in sup["records"])
                n = len(sup["independent_groups"])
                s = grade = "SUPPORTED" if formal or n >= 2 else ("SINGLE_SOURCE" if n == 1 else "NOT_INDEPENDENT")
                if formal:
                    why.append("a machine-checked proof")
            elif c.get("derived_from"):
                ds = [d for d in c["derived_from"] if isinstance(d, dict)]
                kept = [x.get("condition") for d in ds for x in d.get("discharged", []) if isinstance(x, dict)
                        and self.discharge_verdict(cid, d["from"], x, lambda k: status(k, stack + (cid,))["status"])[0] != "VALID"]
                deriv = compose([status(d["from"], stack + (cid,)) for d in ds], [d["from"] for d in ds],
                                [x for d in ds for x in d.get("conditions", [])] + kept)
                deriv["kept_by_review"] = kept
                s, grade, conds = deriv["status"], deriv["grade"], deriv["conditions"]
                why.append(deriv["why"])
            elif "LIMITS_SCOPE" in kinds:
                s = "SCOPE_LIMITED"
            elif "UNKNOWN" in kinds:
                s = "UNKNOWN"
            else:
                s = "UNSUPPORTED"
            memo[cid] = {"status": s, "grade": grade, "conditions": conds, "why": why, "support": sup, "derivation": deriv,
                         "relations": collections.Counter(r.get("relation") for _, r in rel)}
            return memo[cid]

        for cid in self.claims:
            status(cid)
        return memo

    def check_ev_consistency(self, st):
        for c in self.claims.values():
            ec = c.get("ev_claim")
            if not ec or ec not in self.ev_latest:
                continue
            res = self.ev_latest[ec]
            s = st[c["id"]]["status"]
            v = res["verdict"]
            ok = {"REFUTED": s in ("REFUTED", "CONTESTED"),
                  "SUPPORTED": s not in ("REFUTED", "UNSUPPORTED"),
                  "UNKNOWN": s != "SUPPORTED",
                  "OUT_OF_SCOPE": s == "SCOPE_LIMITED" or st[c["id"]]["relations"].get("LIMITS_SCOPE")}.get(v, True)
            if not ok:
                self.err(c["id"], f"status {s} disagrees with EV's frozen verdict {v} on {ec} ({res['id']}, {res['round']}): "
                                  "the registry may not overrule EV; the evidence relations must reflect the frozen verdict")

    # -- AR28: conflicts ----------------------------------------------------------
    def check_conflicts(self):
        for k in self.conflicts.values():
            w = k["id"]
            if k.get("claim") not in self.claims:
                self.err(w, f"claim '{k.get('claim')}' is not registered")
            for x in k.get("evidence", []):
                if x not in self.evidence:
                    self.err(w, f"evidence '{x}' is not registered: conflicting evidence is kept, never deleted")
            if k.get("resolution") not in ("EXPLAINED", "UNRESOLVED"):
                self.err(w, f"resolution '{k.get('resolution')}' is not EXPLAINED or UNRESOLVED")
            if k.get("resolution") == "EXPLAINED" and k.get("reading") not in STATUSES:
                self.err(w, f"an EXPLAINED conflict states its reading (one of {STATUSES})")
            if k.get("resolution") == "UNRESOLVED" and "reading" in k:
                self.err(w, "an UNRESOLVED conflict has no reading")
            if not str(k.get("explanation", "")).strip():
                self.err(w, "explanation is empty")
            _, why = self.resolve(k.get("source"))
            if why:
                self.err(w, f"source: {why}")
        for cid in self.claims:
            rel = self.relations_of(cid)
            sup = {e["id"] for e, r in rel if r.get("relation") == "SUPPORTS"}
            ref = {e["id"] for e, r in rel if r.get("relation") == "REFUTES"}
            if sup and ref:
                listed = set().union(*[set(k.get("evidence", [])) for k in self.conflicts.values() if k.get("claim") == cid] or [set()])
                miss = sorted((sup | ref) - listed)
                if miss:
                    self.err(cid, f"supporting and refuting evidence coexist; no conflict record lists {', '.join(miss)}")

    # -- AR29: link to the dependency graph ---------------------------------------
    def check_assumptions(self):
        have = {c.get("assumption") for c in self.claims.values()}
        for nid, n in self.sem_nodes.items():
            if n.get("kind") == "ASSUMPTION" and nid not in have:
                self.err(nid, "no claim of the evidence registry states this assumption (AR29)")

    def graph_view(self):
        """What the dependency graph takes over: evidence nodes and, for each
        assumption, the relations of the evidence on its claim."""
        st = self.statuses()
        nodes, edges = [], []
        for e in self.evidence.values():
            gn = e.get("graph_node") or "E:" + e["id"]
            app = e.get("applicability") or {}
            nodes.append({"id": gn, "own": not e.get("graph_node"), "ekind": e.get("type"), "label": e.get("label"),
                          "lifecycle": self.lifecycle(e), "registry_id": e["id"], "artifact": app.get("artifact")})
            for r in e.get("relations", []):
                c = self.claims.get(r.get("claim"), {})
                if c.get("assumption") and r.get("relation") in ("SUPPORTS", "REFUTES", "LIMITS_SCOPE", "UNKNOWN"):
                    edges.append({"from": c["assumption"], "to": gn, "relation": r["relation"], "claim": c["id"],
                                  "lifecycle": self.lifecycle(e), "basis": r.get("basis"), **({"note": r["note"]} if r.get("note") else {})})
        claims = {c["assumption"]: {"claim": c["id"], "status": st[c["id"]]["status"]}
                  for c in self.claims.values() if c.get("assumption")}
        return nodes, edges, claims

    # -- AR21: inventory --------------------------------------------------------------
    def inventory(self):
        refs = [e.get("ref") or {} for e in self.evidence.values()] + [c.get("source") or {} for c in self.claims.values()]
        ref_ids = {r.get("id") for r in refs if r.get("id")}
        paths = [r.get("path", "") for r in refs] + [m for e in self.evidence.values() for m in (e.get("reproducibility") or {}).get("materials", [])]
        used_src = {s for e in self.evidence.values() for s in e.get("sources", [])} | (ref_ids & self.ev_sources)
        facts = set()
        for f in sorted(glob.glob(self.path(f"{EV}/facts*.json"))):
            for v in json.load(open(f, encoding="utf-8")).values():
                if isinstance(v, list):
                    facts |= {x["id"] for x in v if isinstance(x, dict) and "id" in x}
        ev_res = {r.get("ev_result") for e in self.evidence.values() for r in e.get("relations", [])} | (ref_ids & set(self.ev_results))
        linked_claims = {c.get("ev_claim") for c in self.claims.values()}
        vdirs = sorted(d for d in os.listdir(self.path("validation")) if os.path.isdir(self.path(f"validation/{d}")) and d != "results") \
            if self.exists("validation") else []
        nd = self.path("implementations/nginx/difftest")
        units = sorted(os.listdir(nd)) if os.path.isdir(nd) else []
        ci_reg = {(e.get("machine") or {}).get("job_id") for e in self.evidence.values()}
        rows = [
            ("EV 来源（sources.json）", "外部来源", len(self.ev_sources), len(used_src & self.ev_sources)),
            ("EV 事实（facts*.json）", "外部事实", len(facts), len(ref_ids & facts)),
            ("EV 主张（claims.json）", "主张", len(self.ev_claims), len(linked_claims & self.ev_claims)),
            ("EV 结果（results.json 各轮）", "评价", len(self.ev_results), len(ev_res & set(self.ev_results))),
            ("规范验证方法（validation/ 子目录）", "规范验证、实现对照", len(vdirs),
             sum(1 for d in vdirs if any(p.startswith(f"validation/{d}/") for p in paths))),
            ("nginx 单元差分测试（implementations/nginx/difftest/）", "实现对应", len(units),
             sum(1 for u in units if any(p.startswith(f"implementations/nginx/difftest/{u}/") for p in paths))),
            ("桥接前的模型差分（bridge-difftest）", "差分验证", 1,
             1 if any(p.startswith("implementations/nginx/bridge-difftest/") for p in paths) else 0),
            ("CI 作业记录（ci-runs.json）", "机器检查", len(self.ci), len(ci_reg & set(self.ci))),
            ("本地机器证据（ar-local.json）", "机器检查", 1,
             1 if any((e.get("machine") or {}).get("kind") == "ar-local" for e in self.evidence.values()) else 0),
        ]
        unreg = {"规范验证方法": [d for d in vdirs if not any(p.startswith(f"validation/{d}/") for p in paths)],
                 "nginx 单元差分测试": [u for u in units if not any(p.startswith(f"implementations/nginx/difftest/{u}/") for p in paths)],
                 "CI 作业记录": [str(j) for j in self.ci if j not in ci_reg]}
        return rows, unreg

    # -- report ---------------------------------------------------------------------
    def region(self):
        st = self.statuses()
        rows, unreg = self.inventory()
        L = [BEGIN, "", "### 盘点（AR21）", "", "| 证据集合 | 类别 | 条目 | 已登记或已关联 |", "|---|---|---|---|"]
        L += [f"| {a} | {b} | {n} | {m} |" for a, b, n, m in rows]
        L += [""] + [f"- 未登记的{k}：{', '.join(v)}" for k, v in unreg.items() if v]
        L += ["", "### 主张（状态由 ar-evidence.py 计算）", "",
              "| 主张 | 层 | 对应假设 | EV 主张 | 状态 | 支持 / 反驳 / 限定范围 / 未知 / 无关 | 独立来源组 | 被排除的支持 |", "|---|---|---|---|---|---|---|---|"]
        for c in self.claims.values():
            s = st[c["id"]]
            r = s["relations"]
            excl = [f"{x['evidence']}（{'、'.join(f for f in x['flags'] if f in EXCLUDING) or x['lifecycle']}）"
                    for x in s["support"]["records"] if not x["counted"]]
            L.append(f"| {c['id']} | {c['layer']} | {c.get('assumption') or '—'} | {c.get('ev_claim') or '—'} | {s['status']}"
                     + (f"（{s['grade']}）" if s["status"] == "CONDITIONAL" and s.get("grade") else "") + " | "
                     f"{r.get('SUPPORTS', 0)} / {r.get('REFUTES', 0)} / {r.get('LIMITS_SCOPE', 0)} / {r.get('UNKNOWN', 0)} / {r.get('IRRELEVANT', 0)} | "
                     f"{len(s['support']['independent_groups'])} | {'; '.join(excl) or '—'} |")
        L += ["", "### 证据", "", "| 证据 | 类型 | 来源 | 派生自 | 生命周期 | 可复现性 | 指纹 |", "|---|---|---|---|---|---|---|"]
        for e in self.evidence.values():
            content, why = self.resolve(e.get("ref"))
            fp = "缺" if why or not e.get("fingerprint") else ("一致" if sha(content) == e["fingerprint"] else "已变")
            L.append(f"| {e['id']} | {e['type']} | {e['origin']} | {', '.join(e.get('derived_from', [])) or '—'} | "
                     f"{self.lifecycle(e)} | {(e.get('reproducibility') or {}).get('status')} | {fp} |")
        L += ["", "### 冲突（解释是历史记录，不决定当前状态）", "", "| 冲突 | 主张 | 证据 | 处理 | 解释时的读法 | 当前计算状态 |", "|---|---|---|---|---|---|"]
        L += [f"| {k['id']} | {k['claim']} | {', '.join(k['evidence'])} | {k['resolution']} | {k.get('reading', '—')} | {st.get(k['claim'], {}).get('status', '—')} |"
              for k in self.conflicts.values()]
        tc = collections.Counter(s["status"] for s in st.values())
        L += ["", "状态合计：" + "，".join(f"{k} {tc[k]}" for k in STATUSES if tc[k]) + "。",
              "", "以上由 `python3 scripts/ar-evidence.py write` 生成，`check` 核对；不要手改。", "", END]
        return "\n".join(L)

    def explain(self, xid):
        st = self.statuses()
        if xid in self.claims:
            c, s = self.claims[xid], st[xid]
            out = [f"{xid} [{c['layer']}] {c['text']}", f"状态：{s['status']}" + (f"（{'；'.join(s['why'])}）" if s["why"] else ""),
                   f"版本：{', '.join(c['versions'])}"]
            if c.get("assumption"):
                out.append(f"依赖图中的假设：{c['assumption']}（仍为 ASSUMED）")
            for d in c.get("derived_from", []):
                out.append(f"派生自 {d['from']}（{st.get(d['from'], {}).get('status')}）：{d['basis']}；条件：{'; '.join(d['conditions'])}")
            for e, r in self.relations_of(xid):
                out.append(f"  {r['relation']:<12} {e['id']}（{e['type']}，{self.lifecycle(e)}）{r['basis']}")
            out.append("独立来源组：" + (" | ".join(", ".join(g) for g in s["support"]["independent_groups"]) or "无"))
            for x in s["support"]["records"]:
                if x["flags"]:
                    out.append(f"  {x['evidence']}：{', '.join(x['flags'])}" + ("" if x["counted"] else "（不计入独立支持）"))
            return "\n".join(out)
        e = self.evidence.get(xid)
        if e is None:
            return f"{xid}: not registered"
        app, rp, lf = e["applicability"], e["reproducibility"], e["lifecycle"]
        content, why = self.resolve(e.get("ref"))
        conf = [k["id"] for k in self.conflicts.values() if xid in k.get("evidence", [])]
        others = {k: [x for x in k2 if x != xid] for k, k2 in ((k["id"], k["evidence"]) for k in self.conflicts.values() if xid in k["evidence"])}
        out = [f"{xid} [{e['type']}] {e['label']}",
               f"1. 来自哪里：{e['origin']}（{self.origins.get(e['origin'], {}).get('label')}）；EV 来源 {', '.join(e['sources']) or '无'}；"
               f"引用 {json.dumps(e['ref'], ensure_ascii=False)}；指纹{'缺' if why else ('一致' if sha(content) == e.get('fingerprint') else '已变')}",
               "2. 支持或反驳什么：" + "；".join(f"{r['relation']} {r['claim']}" + (f"（EV {r['ev_result']}）" if r.get("ev_result") else "") for r in e["relations"]),
               f"3. 适用：版本 {', '.join(app['versions']) or '无'}；配置 {app['config']}；平台 {app['platform']}；模型版本 {app['model_version']}"
               + (f"；前提 {'; '.join(app['preconditions'])}" if app["preconditions"] else ""),
               f"4. 依赖：派生自 {', '.join(e.get('derived_from', [])) or '无'}；输入来自 {', '.join(e.get('inputs_from', [])) or '无'}；"
               f"假设 {', '.join(e.get('assumes', [])) or '无'}；解释 {e.get('interpretation') or '无'}",
               "5. 是否独立：根来源 " + ", ".join(sorted(self.roots(xid))) + "；" + "；".join(
                   f"对 {r['claim']}：{', '.join(self.flags(e, self.claims[r['claim']])) or '无标记'}" for r in e["relations"] if r["claim"] in self.claims),
               f"6. 是否有效：{lf['status']}" + (f"，被 {lf['superseded_by']} 取代" if lf.get("superseded_by") else "")
               + (f"；机器证据 {self.machine_freshness(e)}" if e.get("machine") else "") + "；历史 "
               + " -> ".join(f"{h['to']}（{h['date']}，{h['reason']}）" for h in lf["history"]),
               f"7. 能否复核：{rp['status']}；材料 {', '.join(rp['materials']) or '无'}；环境 {rp['environment']}；工具 {', '.join(rp['tools'])}"
               + (f"；重跑 {rp['rerun']['file']}: {rp['rerun']['command']}" if rp.get("rerun") else ""),
               "8. 冲突证据：" + ("；".join(f"{k} 与 {', '.join(v)}" for k, v in others.items()) if conf else "无")]
        return "\n".join(out)


def replace_region(text, region):
    i, j = text.find(BEGIN), text.find(END)
    if i < 0 or j < 0:
        return None
    return text[:i] + region + text[j + len(END):]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["check", "write", "explain", "pin", "inventory"])
    ap.add_argument("ids", nargs="*")
    ap.add_argument("--root", default=os.path.dirname(HERE))
    a = ap.parse_args()
    R = Registry(a.root)
    if a.cmd == "pin":
        X = R.x
        for e in X["evidence"]:
            if e["id"] in a.ids or a.ids == ["ALL-UNPINNED"] and not e.get("fingerprint"):
                content, why = R.resolve(e.get("ref"))
                if why:
                    print(f"{e['id']}: {why}")
                    return 1
                e["fingerprint"] = sha(content)
                print(f"{e['id']}: {e['fingerprint'][:16]}")
        with open(R.path(EXTERNAL), "w", encoding="utf-8") as f:
            json.dump(X, f, ensure_ascii=False, indent=1)
            f.write("\n")
        return 0
    if a.cmd == "explain":
        for x in a.ids:
            print(R.explain(x))
            print()
        return 0
    if a.cmd == "inventory":
        rows, unreg = R.inventory()
        for r in rows:
            print(" | ".join(map(str, r)))
        print(unreg)
        return 0
    R.check()
    region = R.region()
    p = R.path(REPORT)
    t = open(p, encoding="utf-8").read() if os.path.exists(p) else None
    n = replace_region(t, region) if t is not None else None
    if a.cmd == "write":
        if n is None:
            print(f"{REPORT} has no generated region")
            return 1
        if n != t:
            open(p, "w", encoding="utf-8").write(n)
            print(f"wrote {REPORT}")
    elif n is None or n != t:
        R.err(REPORT, "generated region is out of date (run scripts/entry-docs.py generate; do not commit it: main regenerates it after the merge)")
    for m in R.warnings:
        print("warning:", m)
    for m in R.errors:
        print("error:", m)
    st = R.statuses()
    print(f"{len(R.claims)} claims, {len(R.evidence)} evidence records, {len(R.conflicts)} conflicts; "
          + ", ".join(f"{k} {v}" for k, v in collections.Counter(s['status'] for s in st.values()).items())
          + f"; {len(R.errors)} errors, {len(R.warnings)} warnings")
    return 1 if R.errors else 0


if __name__ == "__main__":
    sys.exit(main())
