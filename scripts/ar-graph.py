#!/usr/bin/env python3
"""Trusted-premise dependency graph of the registered proof assets (AR-II,
AR11-AR20; docs/ar-ii.md).

The graph is computed, never edited by hand, from four inputs:

  registry/assets.json              the registry (AR-I): statements, proof
                                    status, explicit premises and scope items
  registry/evidence/ar-local.json   machine evidence (scripts/ar-collect.py):
                                    proof and statement dependencies as the
                                    kernel reports them, Print Assumptions,
                                    the definition graph of the statements
  registry/evidence/ci-runs.json    CI jobs read back from the GitHub API
                                    (scripts/ar-ci.py)
  registry/graph/semantic.json      the hand-registered semantic layer:
                                    external objects, unproved correspondence
                                    assumptions, and the MODELS / REFINES /
                                    ASSUMES_CORRESPONDENCE / VALID_FOR_VERSION
                                    edges that the research lines have already
                                    written
  registry/evidence/external.json   the evidence registry (AR-III,
                                    scripts/ar-evidence.py): evidence nodes,
                                    and for each assumption the evidence on its
                                    claim (SUPPORTED_BY, CHALLENGED_BY,
                                    SCOPE_LIMITED_BY) with its lifecycle

Edges that only machine evidence, the registry or the evidence registry may
give (PROOF_DEPENDS_ON, STATEMENT_DEPENDS_ON, DEFINED_USING, REQUIRES_PREMISE,
HAS_CONDITION, USES_AXIOM, SUPPORTED_BY, CHALLENGED_BY, SCOPE_LIMITED_BY) are
refused in the semantic layer, and so are evidence nodes.

Trust never propagates by itself (docs/ar-ii.md section 3):
  - evidence levels stay on the asset that has them; nothing reached through a
    dependency gains a level;
  - CLOSED is about logical axioms only; model and correspondence assumptions
    are collected separately;
  - SUPPORTED_BY lists evidence next to an assumption; the assumption stays
    ASSUMED, whatever the evidence;
  - an asset without dependency data has UNKNOWN dependencies, never an empty
    set;
  - evidence obtained on other sources (STALE) is history: it is shown, and
    marked as not citable for the current version.

usage:
  ar-graph.py check              validate the graph; fail on any error, and if
                                 registry/graph/trust-base.json or a generated
                                 docs region is not what the inputs give
  ar-graph.py write              rewrite registry/graph/trust-base.json and the
                                 generated docs regions
  ar-graph.py explain ID|NAME    the eight answers for one asset (text)
  ar-graph.py explain --json ID  the same, as JSON
  ar-graph.py dump               the whole graph as JSON (nodes, edges)
  ar-graph.py stats              the statistics (markdown)
  --root DIR                     use the registry under DIR (tests)
"""
import argparse, collections, importlib.util, json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SEMANTIC = "registry/graph/semantic.json"
TRUST_BASE = "registry/graph/trust-base.json"
CI_RUNS = "registry/evidence/ci-runs.json"
REPO_LIBS = ("FvHttp.", "FvNgxBridge.", "NginxFV.")
STATS_DOCS = ["docs/ar-i.md", "docs/ar-ii.md"]
STATS_BEGIN, STATS_END = "<!-- BEGIN ar-stats (scripts/ar-graph.py write) -->", "<!-- END ar-stats -->"

# Edge types: allowed endpoint kinds and who may give the edge.
EDGES = {
    "PROOF_DEPENDS_ON":       ({"ASSET"}, {"CONSTANT", "ASSET"}, "machine"),
    "STATEMENT_DEPENDS_ON":   ({"ASSET"}, {"CONSTANT"}, "machine"),
    "DEFINED_USING":          ({"CONSTANT"}, {"CONSTANT"}, "machine"),
    "USES_AXIOM":             ({"ASSET"}, {"AXIOM"}, "machine"),
    "REQUIRES_PREMISE":       ({"ASSET"}, {"PREMISE"}, "registry"),
    "HAS_CONDITION":          ({"ASSET"}, {"PREMISE"}, "registry"),
    "MODELS":                 ({"CONSTANT"}, {"ARTIFACT"}, "semantic"),
    "REFINES":                ({"CONSTANT", "ARTIFACT"}, {"CONSTANT"}, "semantic"),
    "ASSUMES_CORRESPONDENCE": ({"CONSTANT", "ARTIFACT", "PREMISE"}, {"ASSUMPTION"}, "semantic|registry"),
    "SUPPORTED_BY":           ({"ASSUMPTION", "ASSET"}, {"EVIDENCE"}, "external|registry"),
    "CHALLENGED_BY":          ({"ASSUMPTION"}, {"EVIDENCE"}, "external"),
    "SCOPE_LIMITED_BY":       ({"ASSUMPTION"}, {"EVIDENCE"}, "external"),
    "VALID_FOR_VERSION":      ({"ASSUMPTION", "EVIDENCE"}, {"ARTIFACT"}, "semantic|machine|external"),
}
CURATED = {"MODELS", "REFINES", "ASSUMES_CORRESPONDENCE", "VALID_FOR_VERSION"}
EVIDENCE_EDGES = {"SUPPORTS": "SUPPORTED_BY", "REFUTES": "CHALLENGED_BY", "LIMITS_SCOPE": "SCOPE_LIMITED_BY"}
EXTERNAL = "registry/evidence/external.json"
SEM_NODE_KEYS = {
    "ARTIFACT":   ({"id", "kind", "label", "version", "source"}, {"note"}),
    "ASSUMPTION": ({"id", "kind", "label", "cls", "status", "source"}, {"note"}),
}
SEM_EDGE_KEYS = ({"from", "to", "type", "source"}, {"note", "version", "proved_by", "conditional_on"})
ASSUMPTION_CLS = {"MODEL_SEMANTICS", "SPEC_INTERPRETATION", "IMPL_CORRESPONDENCE"}
EVIDENCE_KINDS = {"CI_RUN", "MACHINE_RUN"}        # machine evidence; the registry's types are in ar-evidence.py
EXPLICIT_FORMS = {"PREMISE", "SECTION_HYPOTHESIS", "TYPECLASS"}
CONDITION_FORMS = {"SCOPE", "OBLIGATION"}


def load_evidence():
    spec = importlib.util.spec_from_file_location("ar_evidence", os.path.join(HERE, "ar-evidence.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def load_checker():
    spec = importlib.util.spec_from_file_location("ar_check", os.path.join(HERE, "ar-check.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


class Graph:
    def __init__(self, root):
        self.root = root
        self.errors, self.warnings = [], []
        self.nodes, self.edges = {}, []
        self._text = {}
        arc = load_checker()
        self.chk = arc.Checker(root)          # freshness helpers, file cache
        self.chk.schema = self.json("registry/schema.json")
        self.reg = self.json("registry/assets.json")
        ev = self.reg.get("machine_evidence")
        self.local = self.json(ev) if ev and os.path.exists(self.path(ev)) else None
        self.chk.evidence = self.local
        self.ci = {r["job_id"]: r for r in self.json(CI_RUNS)["runs"]} if os.path.exists(self.path(CI_RUNS)) else {}
        self.sem = self.json(SEMANTIC) if os.path.exists(self.path(SEMANTIC)) else {"nodes": [], "edges": []}
        self.defs = (self.local or {}).get("definitions", {})
        self.by_q = {e["qualified_name"]: e for e in self.reg["entries"] if not e.get("withdrawn")}
        self.by_id = {e["id"]: e for e in self.by_q.values()}

    # -- helpers -----------------------------------------------------------
    def path(self, rel):
        return os.path.join(self.root, rel)

    def json(self, rel):
        with open(self.path(rel), encoding="utf-8") as f:
            return json.load(f)

    def text(self, rel):
        if rel not in self._text:
            try:
                with open(self.path(rel), encoding="utf-8") as f:
                    self._text[rel] = f.read()
            except OSError:
                self._text[rel] = None
        return self._text[rel]

    def err(self, where, msg):
        self.errors.append(f"{where}: {msg}")

    def warn(self, where, msg):
        self.warnings.append(f"{where}: {msg}")

    def node(self, nid, kind, **attrs):
        n = self.nodes.get(nid)
        if n is None:
            n = self.nodes[nid] = {"id": nid, "kind": kind}
        elif n["kind"] != kind:
            self.err(nid, f"node is both {n['kind']} and {kind}")
        n.update({k: v for k, v in attrs.items() if v is not None})
        return n

    def edge(self, frm, to, typ, prov, **attrs):
        e = {"from": frm, "to": to, "type": typ, "provenance": prov}
        e.update({k: v for k, v in attrs.items() if v is not None})
        self.edges.append(e)
        return e

    def constant(self, name):
        d = self.defs.get(name, {})
        a = self.by_q.get(name)
        return self.node(name, "CONSTANT", library=name.split(".", 1)[0],
                         repository=name.startswith(REPO_LIBS), def_kind=d.get("kind"),
                         asset=a["id"] if a else None)

    # -- AR11-AR16: build ----------------------------------------------------
    def build(self):
        self.assets()
        self.definitions()
        self.machine_evidence()
        self.trust_items()
        self.semantic()
        self.external()
        self.resolve_refines()
        return self

    def assets(self):
        for q, e in self.by_q.items():
            ps = e["proof_status"]
            rec = (self.local or {}).get("entries", {}).get(q)
            fr = self.chk.local_freshness(e) if rec else "UNKNOWN"
            self.node(e["id"], "ASSET", qualified_name=q, decl_kind=e["kind"], file=e["source"]["file"],
                      line=e["source"]["line"], as_of=e["version"]["as_of"],
                      status={k: ps[k]["status"] for k in ("source", "compile", "kernel", "assumptions")},
                      guarantee_scope=e["guarantee_scope"], deps="KNOWN" if rec and rec.get("deps") else "UNKNOWN",
                      freshness=fr)
            if not rec or not rec.get("deps"):
                continue
            d = rec["deps"]
            ev = {"evidence": "E:AR-LOCAL", "freshness": fr}
            for n in d["proof_direct"]:
                self.constant(n)
                self.edge(e["id"], n, "PROOF_DEPENDS_ON", "machine", scope="DIRECT", **ev)
            for a in d.get("transitive_assets", []):
                if a != q and a in self.by_q:
                    self.edge(e["id"], self.by_q[a]["id"], "PROOF_DEPENDS_ON", "machine", scope="TRANSITIVE", **ev)
            stmt = list(d["statement"])
            if e["kind"] in ("Definition", "Fixpoint", "CoFixpoint") and q in self.defs:
                stmt.append(q)      # a definition means its body
            for n in stmt:
                self.constant(n)
                self.edge(e["id"], n, "STATEMENT_DEPENDS_ON", "machine", scope="DIRECT", **ev)
            for ax in rec.get("axioms", []):
                self.node(ax, "AXIOM")
                self.edge(e["id"], ax, "USES_AXIOM", "machine", **ev)

    def definitions(self):
        for n, d in self.defs.items():
            self.constant(n)
            for m in d.get("mentions", "").split():
                self.constant(m)
                self.edge(n, m, "DEFINED_USING", "machine", evidence="E:AR-LOCAL")

    def machine_evidence(self):
        if self.local:
            v = self.local.get("git_head")
            self.node("E:AR-LOCAL", "EVIDENCE", ekind="MACHINE_RUN",
                      label=f"scripts/ar-collect.py：{self.local.get('rocq')}，rocqchk ok={self.local.get('rocqchk', {}).get('ok')}",
                      generated=self.local.get("generated"))
            self.node(f"X:fv-http@{v}", "ARTIFACT", label="fv-http 源码", version=v)
            self.edge("E:AR-LOCAL", f"X:fv-http@{v}", "VALID_FOR_VERSION", "machine", version=v)
        for jid, r in self.ci.items():
            c = r["commit"][:7]
            self.node(f"E:CI:{jid}", "EVIDENCE", ekind="CI_RUN", label=f"{r['workflow']} / {r['job']}",
                      conclusion=r["conclusion"], url=r["url"], freshness=self.chk.ci_freshness(r),
                      object=r.get("object", {}).get("paths"))
            self.node(f"X:fv-http@{c}", "ARTIFACT", label="fv-http 源码", version=c)
            self.edge(f"E:CI:{jid}", f"X:fv-http@{c}", "VALID_FOR_VERSION", "machine", version=c)
        # status evidence of each asset (registry): SUPPORTED_BY with the aspect it supports
        for q, e in self.by_q.items():
            for asp in ("compile", "kernel", "assumptions"):
                for r in e["proof_status"][asp].get("evidence", []):
                    if r.get("kind") == "ar-local" and self.local:
                        self.edge(e["id"], "E:AR-LOCAL", "SUPPORTED_BY", "registry", aspect=asp,
                                  freshness=self.nodes[e["id"]]["freshness"])
                    elif r.get("kind") == "ci-run":
                        jid = r.get("job_id")
                        if r.get("verification") == "CI_VERIFIED" and jid in self.ci:
                            self.edge(e["id"], f"E:CI:{jid}", "SUPPORTED_BY", "registry", aspect=asp,
                                      verification="CI_VERIFIED", freshness=self.chk.ci_freshness(self.ci[jid]))

    def trust_items(self):
        for q, e in self.by_q.items():
            for i, t in enumerate(e["trust"]):
                pid = f"{e['id']}#t{i}"
                if t["form"] == "GLOBAL_AXIOM":
                    self.node(t["text"], "AXIOM")
                    continue
                self.node(pid, "PREMISE", cls=t["class"], form=t["form"], text=t["text"],
                          premise=t.get("premise"))
                typ = "REQUIRES_PREMISE" if t["form"] in EXPLICIT_FORMS else "HAS_CONDITION"
                self.edge(e["id"], pid, typ, "registry")
                for ref in t.get("ref", []):
                    self.edge(pid, ref, "ASSUMES_CORRESPONDENCE", "registry")

    def semantic(self):
        S = self.sem
        if S.get("schema") != "ar-graph-semantic/1":
            self.err(SEMANTIC, "schema must be ar-graph-semantic/1")
        ids = set()
        for i, n in enumerate(S.get("nodes", [])):
            w = f"{SEMANTIC}.nodes[{i}]({n.get('id')})"
            k = n.get("kind")
            if k == "EVIDENCE":
                self.err(w, f"evidence is registered in {EXTERNAL} (AR-III), not in the semantic layer")
                continue
            if k not in SEM_NODE_KEYS:
                self.err(w, f"kind '{k}' is not one of {sorted(SEM_NODE_KEYS)} (constants, assets and premises come from the registry and machine evidence)")
                continue
            req, opt = SEM_NODE_KEYS[k]
            for key in req - set(n):
                self.err(w, f"missing key '{key}'")
            for key in set(n) - req - opt:
                self.err(w, f"unknown key '{key}' (a semantic node carries no level or proof status)")
            pre = {"ARTIFACT": "X:", "ASSUMPTION": "A:"}[k]
            if not str(n.get("id", "")).startswith(pre):
                self.err(w, f"a {k} id starts with {pre}")
            if n.get("id") in ids or n.get("id") in self.nodes:
                self.err(w, "duplicate node id")
            ids.add(n.get("id"))
            if k == "ASSUMPTION":
                if n.get("status") != "ASSUMED":
                    self.err(w, f"status '{n.get('status')}': an assumption is ASSUMED; a proved relation is a REFINES edge with proved_by, and evidence is a SUPPORTED_BY edge")
                if n.get("cls") not in ASSUMPTION_CLS:
                    self.err(w, f"cls '{n.get('cls')}' is not one of {sorted(ASSUMPTION_CLS)}")
            self.source_ref(w, n.get("source"))
            self.node(n["id"], k, **{x: y for x, y in n.items() if x not in ("id", "kind")}, provenance="semantic")
        for i, e in enumerate(S.get("edges", [])):
            w = f"{SEMANTIC}.edges[{i}]({e.get('from')} -{e.get('type')}-> {e.get('to')})"
            req, opt = SEM_EDGE_KEYS
            for key in req - set(e):
                self.err(w, f"missing key '{key}'")
            for key in set(e) - req - opt:
                self.err(w, f"unknown key '{key}'")
            t = e.get("type")
            if t not in EDGES:
                self.err(w, f"type '{t}' is not an edge type")
                continue
            if t not in CURATED:
                src = f"the evidence registry ({EXTERNAL})" if t in EVIDENCE_EDGES.values() else "machine evidence or the registry"
                self.err(w, f"{t} edges come only from {src}; the semantic layer may not give them")
                continue
            self.source_ref(w, e.get("source"))
            self.edge(e["from"], e["to"], t, "semantic",
                      **{x: y for x, y in e.items() if x not in ("from", "to", "type", "source")})

    def external(self):
        """AR29: evidence nodes and the evidence on each assumption's claim,
        from the evidence registry.  The assumption stays ASSUMED; the
        claim's computed status is shown next to it, not instead of it."""
        if not os.path.exists(self.path(EXTERNAL)):
            return
        try:
            R = load_evidence().Registry(self.root)
            nodes, edges, claims = R.graph_view()
        except Exception as ex:                       # a broken registry is ar-evidence's to report
            self.err(EXTERNAL, f"cannot be read: {ex}")
            return
        for n in nodes:
            if n["own"]:
                self.node(n["id"], "EVIDENCE", ekind=n["ekind"], label=n["label"], lifecycle=n["lifecycle"],
                          registry_id=n["registry_id"], provenance="external")
            elif n["id"] in self.nodes:
                self.nodes[n["id"]].update(registry_id=n["registry_id"], lifecycle=n["lifecycle"])
            else:
                continue
            art = n.get("artifact")
            if art and art in self.nodes:
                self.edge(n["id"], art, "VALID_FOR_VERSION", "external", version=self.nodes[art].get("version"))
        for e in edges:
            t = EVIDENCE_EDGES.get(e["relation"])
            if t and e["to"] in self.nodes:
                self.edge(e["from"], e["to"], t, "external", relation=e["relation"], claim=e["claim"], lifecycle=e["lifecycle"],
                          basis=e["basis"], **({"note": e["note"]} if e.get("note") else {}))
        for a, c in claims.items():
            if a in self.nodes:
                self.nodes[a].update(claim=c["claim"], claim_status=c["status"])

    def source_ref(self, w, src):
        if not isinstance(src, dict) or not src.get("path") or not src.get("key"):
            self.err(w, "source needs path and key")
            return
        t = self.text(src["path"])
        if t is None:
            self.err(w, f"source {src['path']} does not exist")
        elif src["key"] not in t:
            self.err(w, f"source {src['path']} does not contain '{src['key']}'")

    def refinement_basis(self, a):
        """AR-F03: the necessary conditions of a refinement proved by asset a,
        from an independent basis: a's own registry trust items, not the edge.

        required    assumptions that a's correspondence items (class
                    IMPL_CORRESPONDENCE or EXTERNAL_EVIDENCE) are LINKED to:
                    applying a to the implementation needs each of them
        logical     a's explicit premises (PREMISE, SECTION_HYPOTHESIS,
                    TYPECLASS) of the model classes: the theorem's own logic
        incomplete  correspondence items that are UNRESOLVED, or have no
                    disposition: the set of conditions is not known to be
                    complete
        set aside   SCOPE_NOTE and DISCHARGED items (not conditions of this
                    edge; a discharge is checked where it is claimed)"""
        required, logical, incomplete = {}, [], []
        for i, t in enumerate(a["trust"]):
            nid = f"{a['id']}#t{i}"
            corr = t["class"] in ("IMPL_CORRESPONDENCE", "EXTERNAL_EVIDENCE")
            if t["form"] in EXPLICIT_FORMS and not corr:
                logical.append(nid)
                continue
            if not corr and t["form"] not in CONDITION_FORMS:
                continue
            d = t.get("disposition")
            if d == "LINKED":
                for r in t.get("ref", []):
                    required.setdefault(r, nid)
            elif d in ("SCOPE_NOTE", "DISCHARGED"):
                continue
            else:
                incomplete.append(nid)
        return required, logical, incomplete

    def resolve_refines(self):
        """REFINES status from its proving asset and from the completeness of
        its conditions, never from the edge itself."""
        for e in self.edges:
            if e["type"] != "REFINES":
                continue
            a = self.by_id.get(e.get("proved_by"))
            if a is None:
                e["status"], e["why"] = "UNKNOWN", ["proved_by names no registered asset"]
                continue
            n = self.nodes[a["id"]]
            why = []
            st = n["status"]
            if st["compile"] != "PASSED":
                why.append(f"compile {st['compile']}")
            if st["kernel"] != "CHECKED":
                why.append(f"kernel {st['kernel']}")
            if st["assumptions"] != "CLOSED":
                why.append(f"assumptions {st['assumptions']}")
            if n["freshness"] != "FRESH" and not self.ci_backed(a):
                why.append(f"machine evidence {n['freshness']}")
            required, logical, incomplete = self.refinement_basis(a)
            cond = set(e.get("conditional_on", []))
            e["required_conditions"] = sorted(required)
            e["logical_premises"] = logical
            missing, extra = sorted(set(required) - cond), sorted(cond - set(required))
            if missing:
                why.append("conditions omitted: " + ", ".join(missing))
            if extra:
                why.append("conditions without basis in the proving asset: " + ", ".join(extra))
            if incomplete:
                why.append("completeness of the conditions unknown: " + ", ".join(incomplete))
            if self.nodes.get(e["from"], {}).get("kind") == "ARTIFACT" and not cond:
                why.append("a refinement from an external object has no correspondence condition")
            e["conditions_complete"] = "YES" if not (missing or extra or incomplete) else "NO" if (missing or extra) else "UNKNOWN"
            if why:
                e["status"], e["why"] = "UNKNOWN", why
            elif cond or logical:
                e["status"] = "CONDITIONAL"
            else:
                e["status"] = "PROVED"

    def weakness(self, aid):
        """Why asset aid's proof is not strong enough to discharge anything ([] if it is)."""
        a = self.by_id.get(aid)
        if a is None:
            return ["not registered"]
        n, why = self.nodes[aid], []
        st = n["status"]
        for k, want in (("compile", "PASSED"), ("kernel", "CHECKED"), ("assumptions", "CLOSED")):
            if st[k] != want:
                why.append(f"{k} {st[k]}")
        if n["freshness"] != "FRESH" and not self.ci_backed(a):
            why.append(f"machine evidence {n['freshness']}")
        r = [e for e in self.edges if e["type"] == "REFINES" and e.get("proved_by") == aid and e.get("status") == "UNKNOWN"]
        why += [f"its refinement {x['from']} -> {x['to']} is UNKNOWN" for x in r]
        return why

    def ci_backed(self, a):
        return any(r.get("verification") == "CI_VERIFIED" and r.get("job_id") in self.ci
                   and self.chk.ci_freshness(self.ci[r["job_id"]]) == "FRESH"
                   for r in a["proof_status"]["compile"].get("evidence", []))

    # -- AR17, AR20: validation ---------------------------------------------
    def validate(self):
        for i, e in enumerate(self.edges):
            w = f"edge {e['from']} -{e['type']}-> {e['to']}"
            fk, tk, prov = EDGES[e["type"]]
            if e["provenance"] not in prov.split("|"):
                self.err(w, f"{e['type']} may not come from {e['provenance']}")
            for end, kinds in (("from", fk), ("to", tk)):
                nid = e[end]
                if nid not in self.nodes:
                    self.err(w, f"{end} node '{nid}' does not exist" +
                             (" (a constant must appear in the machine evidence: proof or statement dependencies or the definition graph)"
                              if "." in nid and not nid.startswith(("X:", "A:", "E:", "AR-")) else ""))
                elif self.nodes[nid]["kind"] not in kinds:
                    self.err(w, f"{end} node is {self.nodes[nid]['kind']}, {e['type']} needs {sorted(kinds)}")
            if e["type"] == "VALID_FOR_VERSION" and e["to"] in self.nodes:
                if e.get("version") != self.nodes[e["to"]].get("version"):
                    self.err(w, f"version '{e.get('version')}' is not the version of {e['to']} ('{self.nodes[e['to']].get('version')}')")
            if e["type"] == "REFINES":
                if e.get("proved_by") not in self.by_id:
                    self.err(w, f"proved_by '{e.get('proved_by')}' is not a registered asset: an unproved refinement is an ASSUMPTION")
                else:
                    self.refines_statement(w, e)
                for c in e.get("conditional_on", []):
                    if self.nodes.get(c, {}).get("kind") != "ASSUMPTION":
                        self.err(w, f"conditional_on '{c}' is not an ASSUMPTION")
                for c in sorted(set(e.get("required_conditions", [])) - set(e.get("conditional_on", []))):
                    self.err(w, f"omits the necessary condition {c}: {e['proved_by']}'s trust items require it")
                for c in sorted(set(e.get("conditional_on", [])) - set(e.get("required_conditions", []))):
                    if self.nodes.get(c, {}).get("kind") == "ASSUMPTION":
                        self.err(w, f"condition {c} has no basis in {e['proved_by']}'s trust items (a replaced or invented condition)")
            if e["type"] == "MODELS" and e["from"] in self.nodes and not self.nodes[e["from"]].get("repository"):
                self.err(w, "only a repository definition can model an external object")
        self.cycles("REFINES")
        self.cycles("PROOF_DEPENDS_ON", only=lambda e: e["to"].startswith("AR-"))
        into = collections.Counter(e["to"] for e in self.edges)
        for nid, n in self.nodes.items():
            if n["kind"] == "ASSUMPTION" and not into[nid]:
                self.warn(nid, "no edge leads to this assumption")
            if n["kind"] == "CONSTANT" and n.get("def_kind") == "UNRESOLVED":
                self.err(nid, "the definition graph could not resolve this name")
        # every asset with a strong status has dependency data, and vice versa
        for q, e in self.by_q.items():
            n = self.nodes[e["id"]]
            if n["deps"] == "UNKNOWN" and n["status"]["kernel"] == "CHECKED":
                self.err(e["id"], "kernel CHECKED but no dependency data")
            for i, t in enumerate(e["trust"]):
                for ref in t.get("ref", []):
                    if self.nodes.get(ref, {}).get("kind") != "ASSUMPTION":
                        self.err(f"{e['id']}.trust[{i}].ref", f"'{ref}' is not an ASSUMPTION of {SEMANTIC}")
        return self

    def refines_statement(self, w, e):
        """The proving asset's statement must mention both sides (when the
        sides are constants and its dependencies are known)."""
        a = self.by_id[e["proved_by"]]
        if self.nodes[a["id"]]["deps"] != "KNOWN":
            e["statement_link"] = "UNKNOWN"
            return
        clo = self.statement_closure(a["id"])
        for end in ("from", "to"):
            n = self.nodes.get(e[end], {})
            if n.get("kind") == "CONSTANT" and e[end] not in clo:
                self.err(w, f"{e['proved_by']}'s statement does not mention {e[end]}: it does not state this refinement")
        e["statement_link"] = "CHECKED"

    def cycles(self, typ, only=lambda e: True):
        adj = collections.defaultdict(list)
        for e in self.edges:
            if e["type"] == typ and only(e):
                adj[e["from"]].append(e["to"])
        color = {}

        def dfs(u, stack):
            color[u] = 1
            for v in adj[u]:
                if color.get(v) == 1:
                    self.err(f"{typ} cycle", " -> ".join(stack[stack.index(v):] + [v]) if v in stack else f"{u} -> {v}")
                elif v not in color:
                    dfs(v, stack + [v])
            color[u] = 2
        for u in list(adj):
            if u not in color:
                dfs(u, [u])

    # -- AR17: closure ------------------------------------------------------
    def out(self, nid, types):
        return [e for e in self.edges if e["from"] == nid and e["type"] in types]

    def statement_closure(self, aid):
        """Constants the statement means: statement constants and what their
        definitions mention, with one shortest path to each (for explanations)."""
        if not hasattr(self, "_adj"):
            self._adj = collections.defaultdict(list)
            for e in self.edges:
                self._adj[(e["from"], e["type"])].append(e["to"])
        key = ("clo", aid)
        if key in self._text:
            return self._text[key]
        prev = {n: [aid, n] for n in self._adj[(aid, "STATEMENT_DEPENDS_ON")]}
        queue = list(prev)
        while queue:
            u = queue.pop(0)
            for v in self._adj[(u, "DEFINED_USING")]:
                if v not in prev:
                    prev[v] = prev[u] + [v]
                    queue.append(v)
        self._text[key] = prev
        return prev

    # -- AR18: trust-base summary --------------------------------------------
    def summary(self, aid):
        e = self.by_id[aid]
        n = self.nodes[aid]
        q = e["qualified_name"]
        rec = (self.local or {}).get("entries", {}).get(q)
        fr = n["freshness"]
        unknown = []
        s = {"id": aid, "qualified_name": q}
        # Q1 statement
        s["statement"] = {"text": e["statement"]["text"], "printed": (rec or {}).get("printed"),
                          "file": e["source"]["file"], "line": e["source"]["line"], "as_of": e["version"]["as_of"],
                          "statement_sha256": e["version"]["statement_sha256"]}
        if not s["statement"]["printed"]:
            unknown.append({"item": "statement.printed", "why": "the kernel statement was not collected (no machine evidence for this asset)"})
        # Q2 dependencies
        if n["deps"] == "KNOWN":
            d = rec["deps"]
            repo = [x for x in d["proof_direct"] if x.startswith(REPO_LIBS)]
            s["dependencies"] = {
                "status": "KNOWN", "freshness": fr, "citable_now": fr == "FRESH",
                "proof_direct_repository": repo,
                "proof_direct_library_count": len(d["proof_direct"]) - len(repo),
                "statement_direct": d["statement"],
                "registered_assets_reached": sorted(self.by_q[a]["id"] for a in d.get("transitive_assets", []) if a in self.by_q and a != q),
                "transitive_count": d["transitive_count"],
                "transitive_modules": len(d["transitive_modules"]),
                "statement_closure_repository": len(self.statement_closure(aid)),
                "inputs_fingerprint": d["inputs_fingerprint"],
            }
            if fr != "FRESH":
                unknown.append({"item": "dependencies", "why": f"collected on other sources ({fr}): history, not the current version"})
        else:
            s["dependencies"] = {"status": "UNKNOWN",
                                 "why": "no Print All Dependencies for this asset (built by another toolchain, not collected); an unknown set, not an empty one"}
            unknown.append({"item": "dependencies", "why": s["dependencies"]["why"]})
        # Q3 logical axioms
        st = e["proof_status"]["assumptions"]["status"]
        ax = {"status": st, "used": e["proof_status"]["assumptions"].get("axioms", []) if st in ("CLOSED", "AXIOMS") else None}
        if st in ("CLOSED", "AXIOMS"):
            ax["used"] = [] if st == "CLOSED" else e["proof_status"]["assumptions"]["axioms"]
            if e["proof_status"]["kernel"]["status"] == "CHECKED":
                env = (self.local or {}).get("rocqchk", {}).get("axioms", [])
                ax["environment_not_used"] = [x for x in env if x not in ax["used"]]
            ax["note"] = "CLOSED 只说明没有逻辑公理；模型与实现对应假设见 premises / unproved_assumptions"
        else:
            unknown.append({"item": "axioms", "why": f"assumptions {st}: Print Assumptions was not run on this asset"})
        s["axioms"] = ax
        # Q4 explicit premises (own; premises of proof dependencies are discharged in the proof)
        s["premises"] = [{"node": f"{aid}#t{i}", "form": t["form"], "class": t["class"], "text": t["text"],
                          **({"premise": t["premise"]} if "premise" in t else {})}
                         for i, t in enumerate(e["trust"]) if t["form"] in EXPLICIT_FORMS]
        # Q5 unproved model / correspondence assumptions
        own, scope_notes = [], []
        for i, t in enumerate(e["trust"]):
            if t["form"] in CONDITION_FORMS or (t["form"] in EXPLICIT_FORMS and t["class"] in ("IMPL_CORRESPONDENCE", "EXTERNAL_EVIDENCE")):
                d = t.get("disposition", "UNRESOLVED")
                item = {"node": f"{aid}#t{i}", "form": t["form"], "class": t["class"], "text": t["text"],
                        "disposition": d, "assumptions": t.get("ref", [])}
                if d == "SCOPE_NOTE":
                    scope_notes.append(item)
                    continue
                if d == "DISCHARGED":
                    by = t.get("discharged_by", [])
                    weak = [f"{b}: " + ", ".join(self.weakness(b)) for b in by if self.weakness(b)]
                    item["discharged_by"] = by
                    item["discharge"] = "ESTABLISHED" if not weak else "UNKNOWN"
                    if weak:
                        unknown.append({"item": f"{aid}#t{i}", "why": "claimed discharged by " + ", ".join(by)
                                        + ", but " + "; ".join(weak) + ": the premise stays"})
                    else:
                        continue
                own.append(item)
                if d == "UNRESOLVED":
                    unknown.append({"item": f"{aid}#t{i}", "why": "UNRESOLVED: no assumption node and no evidence; the condition stays open"})
        via, models = {}, []
        if n["deps"] == "KNOWN":
            clo = self.statement_closure(aid)
            for c in sorted(clo):
                for me in self.out(c, {"MODELS"}):
                    ref = [r for r in self.edges if r["type"] == "REFINES" and r["to"] == c]
                    models.append({"definition": c, "models": me["to"], "path": clo[c],
                                   "refinement": [{"from": r["from"], "status": r["status"], "proved_by": r["proved_by"],
                                                   "conditional_on": r.get("conditional_on", []), **({"why": r["why"]} if "why" in r else {})}
                                                  for r in ref] or None})
                    for r in ref:
                        for a in r.get("conditional_on", []):
                            via.setdefault(a, {"assumption": a, "path": clo[c] + [f"REFINES<-{r['from']}"], "edge": "REFINES.conditional_on"})
                        for ae in self.out(r["from"], {"ASSUMES_CORRESPONDENCE"}):
                            via.setdefault(ae["to"], {"assumption": ae["to"], "path": clo[c] + [f"REFINES<-{r['from']}"], "edge": "ASSUMES_CORRESPONDENCE"})
                    for ae in self.out(me["to"], {"ASSUMES_CORRESPONDENCE"}):
                        via.setdefault(ae["to"], {"assumption": ae["to"], "path": clo[c] + [me["to"]], "edge": "ASSUMES_CORRESPONDENCE"})
                for ae in self.out(c, {"ASSUMES_CORRESPONDENCE"}):
                    via.setdefault(ae["to"], {"assumption": ae["to"], "path": clo[c], "edge": "ASSUMES_CORRESPONDENCE"})
            anchors = {x["from"] for x in self.edges if x["type"] in ("MODELS", "ASSUMES_CORRESPONDENCE")}
            if not (set(clo) & anchors):
                unknown.append({"item": "statement.semantics",
                                "why": "no definition the statement unfolds to has a semantic record (MODELS / ASSUMES_CORRESPONDENCE): "
                                       "whether it stands for an external object is not recorded"})
        else:
            unknown.append({"item": "unproved_assumptions.via_statement", "why": "the statement's definitions are not known, so the model assumptions it relies on are not known"})
        s["unproved_assumptions"] = {"own": own, "via_statement": sorted(via.values(), key=lambda v: v["assumption"]),
                                     "models": models}
        s["scope_notes"] = scope_notes
        s["discharged"] = [{"node": f"{aid}#t{i}", "text": t["text"], "discharged_by": t["discharged_by"]}
                           for i, t in enumerate(e["trust"]) if t.get("disposition") == "DISCHARGED"
                           and not any(self.weakness(b) for b in t["discharged_by"])]
        all_a = sorted({a for o in own for a in o["assumptions"]} | set(via))
        # Q6 independent evidence (AR-III registry): listed, never an upgrade
        sup = []
        vers = lambda nid: sorted({x.get("version") for x in self.out(nid, {"VALID_FOR_VERSION"})})
        for a in all_a:
            evs = []
            for x in self.out(a, {"SUPPORTED_BY", "CHALLENGED_BY", "SCOPE_LIMITED_BY"}):
                va, ve = vers(a), vers(x["to"])
                same = "UNKNOWN" if not va or not ve else ("YES" if set(va) & set(ve) else "NO")
                evs.append({"evidence": x["to"], "relation": x.get("relation"), "ekind": self.nodes[x["to"]].get("ekind"),
                            "label": self.nodes[x["to"]].get("label"), "lifecycle": x.get("lifecycle"),
                            "same_version": same, **({"note": x["note"]} if x.get("note") else {})})
                if same == "NO" and x.get("relation") == "SUPPORTS":
                    unknown.append({"item": f"{a} <- {x['to']}",
                                    "why": f"the evidence is about {', '.join(ve)}, the assumption about {', '.join(va)}: it is not carried over"})
            n = self.nodes.get(a, {})
            sup.append({"assumption": a, "label": n.get("label"), "status": "ASSUMED", "claim": n.get("claim"),
                        "claim_status": n.get("claim_status", "UNKNOWN"), "evidence": evs})
            if not any(e["relation"] == "SUPPORTS" and e["lifecycle"] == "VALID" for e in evs):
                unknown.append({"item": a, "why": "no valid supporting evidence is recorded for this assumption"})
        s["assumption_evidence"] = sup
        # Q7 versions
        mv = []
        if rec:
            mv.append({"evidence": "E:AR-LOCAL", "rocq": self.local.get("rocq"), "git_head": self.local.get("git_head"),
                       "freshness": fr, "citable_now": fr == "FRESH"})
        for asp in ("compile",):
            for r in e["proof_status"][asp].get("evidence", []):
                if r.get("kind") == "ci-run":
                    rr = self.ci.get(r.get("job_id"))
                    f = self.chk.ci_freshness(rr) if rr and r.get("verification") == "CI_VERIFIED" else "UNKNOWN"
                    mv.append({"evidence": f"E:CI:{r.get('job_id')}", "job": r.get("job"), "commit": r.get("commit"),
                               "conclusion": r.get("conclusion"), "verification": r.get("verification"),
                               "freshness": f, "citable_now": f == "FRESH" and r.get("verification") == "CI_VERIFIED"})
        av = []
        for a in all_a + sorted({x["evidence"] for y in sup for x in y["evidence"]}):
            vs = [x.get("version") for x in self.out(a, {"VALID_FOR_VERSION"})]
            av.append({"node": a, "versions": vs})
            if not vs:
                unknown.append({"item": a, "why": "no version is recorded: the versions it holds for are unknown"})
        s["versions"] = {"machine_evidence": mv, "assumptions_and_evidence": av}
        # Q8 unknowns from the registry
        for k in ("compile", "kernel", "assumptions"):
            v = e["proof_status"][k]["status"]
            if v in ("UNKNOWN", "NOT_RUN", "NOT_AUDITED") and not (k == "assumptions" and v != "CLOSED" and any(u["item"] == "axioms" for u in unknown)):
                unknown.append({"item": f"proof_status.{k}", "why": v})
        if e["computability"]["class"] == "UNKNOWN":
            unknown.append({"item": "computability", "why": "UNKNOWN"})
        if e["guarantee_scope"] == "UNKNOWN":
            unknown.append({"item": "guarantee_scope", "why": "UNKNOWN"})
        for i, t in enumerate(e["trust"]):
            if t["class"] == "UNKNOWN":
                unknown.append({"item": f"{aid}#t{i}", "why": "trust class UNKNOWN"})
        s["unknown"] = unknown
        s["evidence_levels"] = {"own": [[l["system"], l["value"]] for l in e.get("evidence_levels", [])],
                                "note": "只是本资产自己的等级；不从依赖继承，也不传给依赖它的资产"}
        return s

    def summaries(self):
        sums = {e["id"]: self.summary(e["id"]) for e in self.reg["entries"] if not e.get("withdrawn")}
        self.trust_items_accounted(sums)
        return sums

    def trust_items_accounted(self, sums):
        """AR-F04: every trust item of an asset (axioms aside) appears exactly
        once in its summary: as a premise, an unproved assumption, a scope note
        or a discharged item; none disappears."""
        for aid, s in sums.items():
            seen = [p["node"] for p in s["premises"]] + [o["node"] for o in s["unproved_assumptions"]["own"]] \
                + [x["node"] for x in s["scope_notes"]] + [x["node"] for x in s["discharged"]]
            want = [f"{aid}#t{i}" for i, t in enumerate(self.by_id[aid]["trust"]) if t["form"] != "GLOBAL_AXIOM"]
            premises_and_own = set(p["node"] for p in s["premises"]) & set(o["node"] for o in s["unproved_assumptions"]["own"])
            missing = sorted(set(want) - set(seen))
            if missing:
                self.err(aid, f"trust items missing from the summary: {', '.join(missing)}")
            dup = [x for x in set(seen) if seen.count(x) > 1 and x not in premises_and_own]
            if dup:
                self.err(aid, f"trust items counted twice in the summary: {', '.join(sorted(dup))}")

    # -- AR20: statistics -------------------------------------------------------
    def stats(self, sums):
        loc = self.local or {}
        ents = [e for e in self.reg["entries"] if not e.get("withdrawn")]
        chk = loc.get("rocqchk", {})
        mods = set(chk.get("modules", []))
        own_mods = {e["source"]["library"] + "." + os.path.splitext(os.path.basename(e["source"]["file"]))[0] for e in ents}
        dep_mods = set()
        for r in loc.get("entries", {}).values():
            dep_mods |= set((r.get("deps") or {}).get("transitive_modules", {}))
        fr = collections.Counter(self.nodes[e["id"]]["freshness"] for e in ents)
        et = collections.Counter(e["type"] for e in self.edges)
        nk = collections.Counter(n["kind"] for n in self.nodes.values())
        st_unmodelled = 0
        anchors = {e["from"] for e in self.edges if e["type"] in ("MODELS", "ASSUMES_CORRESPONDENCE")}
        for e in ents:
            if self.nodes[e["id"]]["deps"] != "KNOWN":
                continue
            clo = self.statement_closure(e["id"])
            if not (set(clo) & anchors):
                st_unmodelled += 1
        a_nodes = [n for n in self.nodes.values() if n["kind"] == "ASSUMPTION"]
        a_sup = {e["from"] for e in self.edges if e["type"] == "SUPPORTED_BY" and e["from"].startswith("A:") and e.get("lifecycle") == "VALID"}
        return collections.OrderedDict([
            ("登记条目", len(ents)),
            ("登记条目所在的模块（不同的 .v 文件）", len(own_mods)),
            ("rocqchk 直接检查的模块", len(mods)),
            ("rocqchk 连同依赖检查的模块", chk.get("checked_modules_total")),
            ("登记条目的证明依赖所及模块（Print All Dependencies）", len(dep_mods)),
            ("有本地机器证据的条目", len(loc.get("entries", {}))),
            ("没有本地机器证据的条目（not_run）", len(loc.get("not_run", []))),
            ("本地证据 FRESH / STALE / UNKNOWN", f"{fr['FRESH']} / {fr['STALE']} / {fr['UNKNOWN']}"),
            ("CI 作业记录（ci-runs.json）", len(self.ci)),
            ("依赖已知 / UNKNOWN 的条目", f"{sum(1 for e in ents if self.nodes[e['id']]['deps'] == 'KNOWN')} / {sum(1 for e in ents if self.nodes[e['id']]['deps'] != 'KNOWN')}"),
            ("定义展开图中的名字", len(self.defs)),
            ("陈述展开后没有到达任何语义锚点的条目", st_unmodelled),
            ("假设节点（全部 ASSUMED）", len(a_nodes)),
            ("有独立证据的假设", len([n for n in a_nodes if n["id"] in a_sup])),
            ("节点（按种类）", ", ".join(f"{k} {v}" for k, v in sorted(nk.items()))),
            ("边（按类型）", ", ".join(f"{k} {v}" for k, v in sorted(et.items()))),
        ])


def stats_md(st, sums=None):
    lines = [STATS_BEGIN, "", "| 统计 | 值 |", "|---|---|"]
    lines += [f"| {k} | {v} |" for k, v in st.items()]
    if sums:
        lines += ["", "| 资产 | 依赖 | 证据新鲜度 | 公理 | 显式前提 | 未证明假设（自身 + 经陈述） | 有独立证据 | UNKNOWN 项 |",
                  "|---|---|---|---|---|---|---|---|"]
        for aid, s in sums.items():
            d = s["dependencies"]
            own = sorted({a for o in s["unproved_assumptions"]["own"] for a in o["assumptions"]})
            via = [v["assumption"] for v in s["unproved_assumptions"]["via_statement"] if v["assumption"] not in own]
            ids = own + via
            n_own_free = sum(1 for o in s["unproved_assumptions"]["own"] if not o["assumptions"])
            ev = [a["assumption"] for a in s["assumption_evidence"]
                  if any(x["relation"] == "SUPPORTS" and x["lifecycle"] == "VALID" for x in a["evidence"])]
            lines.append(f"| {aid} | {d['status']}" + (f"（{len(d['proof_direct_repository'])} 个仓库直接依赖）" if d["status"] == "KNOWN" else "")
                         + f" | {d.get('freshness', 'UNKNOWN')} | {s['axioms']['status']} | {len(s['premises'])} | "
                         + (", ".join(ids) or "—") + (f"（另有 {n_own_free} 条未建节点）" if n_own_free else "")
                         + f" | {', '.join(ev) or '—'} | {len(s['unknown'])} |")
    lines += ["", "以上数字由 `python3 scripts/ar-graph.py write` 从登记表与机器证据生成，`ar-graph.py check` 核对；不要手改。", "", STATS_END]
    return "\n".join(lines)


def replace_region(text, region):
    i, j = text.find(STATS_BEGIN), text.find(STATS_END)
    if i < 0 or j < 0:
        return None
    return text[:i] + region + text[j + len(STATS_END):]


def explain_text(s):
    out = [f"{s['id']}  {s['qualified_name']}"]
    st = s["statement"]
    out += ["", "1. 陈述", f"   {st['text']}", f"   内核打印：{st['printed'] or 'UNKNOWN'}", f"   {st['file']}:{st['line']} @ {st['as_of']}"]
    d = s["dependencies"]
    out += ["", "2. 依赖的定义与定理"]
    if d["status"] == "KNOWN":
        out += [f"   证明直接引用的仓库常量 {len(d['proof_direct_repository'])} 个（库常量 {d['proof_direct_library_count']} 个）：" + ", ".join(d["proof_direct_repository"][:12]) + (" …" if len(d["proof_direct_repository"]) > 12 else ""),
                f"   陈述直接引用：{', '.join(d['statement_direct'])}",
                f"   传递到达的登记资产：{', '.join(d['registered_assets_reached']) or '无'}",
                f"   传递依赖 {d['transitive_count']} 个名字、{d['transitive_modules']} 个模块；陈述展开到 {d['statement_closure_repository']} 个仓库名字",
                f"   证据新鲜度：{d['freshness']}（当前版本{'可' if d['citable_now'] else '不可'}引用）"]
    else:
        out += [f"   UNKNOWN：{d['why']}"]
    a = s["axioms"]
    out += ["", "3. 逻辑公理", f"   {a['status']}：{', '.join(a['used']) if a.get('used') else ('无' if a.get('used') == [] else 'UNKNOWN')}"]
    if a.get("environment_not_used"):
        out += [f"   环境中加载但本证明未用：{', '.join(a['environment_not_used'])}"]
    out += ["", "4. 显式前提"] + ([f"   {p['node']} [{p['class']}/{p['form']}] {p['text']}" for p in s["premises"]] or ["   无"])
    u = s["unproved_assumptions"]
    out += ["", "5. 未经证明的模型或实现对应假设"]
    out += [f"   自身 {o['node']} [{o['class']}/{o['form']}] {o['text']}" + (f" -> {', '.join(o['assumptions'])}" if o["assumptions"] else "") for o in u["own"]]
    out += [f"   经陈述 {v['assumption']}：{' -> '.join(v['path'])}" for v in u["via_statement"]]
    for m in u["models"]:
        out += [f"   {m['definition']} MODELS {m['models']}" + ("" if not m["refinement"] else "；" + "；".join(f"REFINES {r['status']}（{r['proved_by']}" + (f"，条件 {', '.join(r['conditional_on'])}" if r["conditional_on"] else "") + (f"，{'、'.join(r['why'])}" if r.get("why") else "") + "）" for r in m["refinement"]))]
    if not (u["own"] or u["via_statement"] or u["models"]):
        out += ["   无登记"]
    out += ["", "6. 假设的独立证据（证据不改变 ASSUMED；主张状态由 ar-evidence.py 计算）"]
    for x in s["assumption_evidence"]:
        out += [f"   {x['assumption']}（{x['claim'] or '无主张'}：{x['claim_status']}）：" + ("; ".join(
            f"{e['relation']} {e['evidence']}（{e['ekind']}，{e['lifecycle']}，同一版本：{e['same_version']}）" for e in x["evidence"]) or "没有")]
    out += ["", "7. 证据适用版本"]
    for m in s["versions"]["machine_evidence"]:
        out += [f"   {m['evidence']}：" + ", ".join(f"{k}={v}" for k, v in m.items() if k != "evidence")]
    for v in s["versions"]["assumptions_and_evidence"]:
        out += [f"   {v['node']}：{'; '.join(v['versions']) or 'UNKNOWN'}"]
    out += ["", "8. 仍为 UNKNOWN"] + ([f"   {x['item']}：{x['why']}" for x in s["unknown"]] or ["   无"])
    out += ["", f"自身证据等级（不传播）：{', '.join('='.join(l) for l in s['evidence_levels']['own']) or '无'}"]
    return "\n".join(out)


def trust_base(g, sums):
    return {"schema": "ar-trust-base/1",
            "note": "由 scripts/ar-graph.py write 生成，不要手改。每条资产的八个问题的机器答案（docs/ar-ii.md 第 4 节）。",
            "as_of": g.reg.get("as_of"), "machine_evidence_git_head": (g.local or {}).get("git_head"),
            "assets": sums}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["check", "write", "explain", "dump", "stats"])
    ap.add_argument("target", nargs="?")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--root", default=os.path.normpath(os.path.join(HERE, "..")))
    a = ap.parse_args()
    g = Graph(a.root).build().validate()
    if a.cmd == "dump":
        json.dump({"nodes": list(g.nodes.values()), "edges": g.edges}, sys.stdout, ensure_ascii=False, indent=1)
        return 0
    sums = g.summaries()
    st = g.stats(sums)
    if a.cmd == "stats":
        print(stats_md(st, sums))
        return 0
    if a.cmd == "explain":
        t = a.target
        aid = t if t in g.by_id else (g.by_q.get(t) or next((e for q, e in g.by_q.items() if q.endswith("." + str(t))), {})).get("id")
        if aid not in sums:
            print(f"error: no asset {t}", file=sys.stderr)
            return 2
        print(json.dumps(sums[aid], ensure_ascii=False, indent=1) if a.json else explain_text(sums[aid]))
        return 0
    tb = trust_base(g, sums)
    region = stats_md(st, sums)
    tb_path = os.path.join(a.root, TRUST_BASE)
    if a.cmd == "write":
        with open(tb_path, "w", encoding="utf-8") as f:
            json.dump(tb, f, ensure_ascii=False, indent=1)
            f.write("\n")
        for d in STATS_DOCS:
            p = os.path.join(a.root, d)
            if os.path.exists(p):
                t = open(p, encoding="utf-8").read()
                n = replace_region(t, region)
                if n is not None and n != t:
                    open(p, "w", encoding="utf-8").write(n)
    else:
        try:
            with open(tb_path, encoding="utf-8") as f:
                old = json.load(f)
            if old != tb:
                g.err(TRUST_BASE, "is not what the inputs give: run scripts/ar-graph.py write")
        except (OSError, ValueError):
            g.err(TRUST_BASE, "missing or unreadable: run scripts/ar-graph.py write")
        for d in STATS_DOCS:
            p = os.path.join(a.root, d)
            if os.path.exists(p):
                t = open(p, encoding="utf-8").read()
                n = replace_region(t, region)
                if n is None:
                    g.err(d, "has no generated statistics region")
                elif n != t:
                    g.err(d, "statistics region is out of date: run scripts/entry-docs.py generate; do not commit it: main regenerates it after the merge")
    for w in g.warnings:
        print(f"warning: {w}")
    for e in g.errors:
        print(f"error: {e}", file=sys.stderr)
    print(f"{len(g.nodes)} nodes, {len(g.edges)} edges, {len(sums)} assets; {len(g.errors)} errors, {len(g.warnings)} warnings")
    return 1 if g.errors else 0


if __name__ == "__main__":
    sys.exit(main())
