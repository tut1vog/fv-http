#!/usr/bin/env python3
"""Final acceptance of the asset registry (AR-FINAL, AR-F08 to AR-F14;
docs/ar-final.md).

AR-I to AR-IV built four stages: the registry of proved assets
(ar-check.py), the trusted-premise dependency graph (ar-graph.py), the
external evidence registry (ar-evidence.py) and the change audit with its
CI gate (ar-delta.py).  This script audits them together and adds no new
evidence theory:

  audit             AR-F08  every asset traced through the four stages; the
                            joint rules J01-J07 and the coverage matrix
  trace ID          AR-F08  one asset, claim, evidence record, assumption or
                            conclusion, followed through all four stages
  replay            AR-F09  merged PRs replayed with today's tools, plus
                            counterfactual edits of a merged tree
  boundary          AR-F11  what the evidence does not reach: UNKNOWN,
                            UNRESOLVED, correspondences no machine checks
  conclusions               the four kinds of research conclusion
                            (registry/conclusions.json) and their levels
  compat --base REV AR-F12  the frozen consumer interface
                            (registry/interface.json) against REV
  check                     audit + conclusions + interface self-test;
                            exit 1 on any FAIL
  write                     regenerate the generated regions of
                            docs/ar-final.md
  --root DIR                use the tree under DIR (tests)

Levels are always computed here; registry/conclusions.json names what a
conclusion rests on, never how strong it is.
"""
import argparse, collections, importlib.util, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)


def _load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


D = _load("ar_delta", "ar-delta.py")
G, E = D.G, D.E
finding = D.finding
CONCL = "registry/conclusions.json"
IFACE = "registry/interface.json"
REPORT = "docs/ar-final.md"
KINDS = {
    "PROFILE_EXPRESSIVENESS": {"describes", "limits"},
    "PROFILE_CONFORMANCE": {"implementation", "profile", "basis"},
    "ES_APPLICABILITY": {"contract", "environment", "observation"},
    "SD_SECURITY": {"property"},
}
COMMON = {"id", "kind", "text", "assets"}
OPTIONAL = {"claims", "applies_via", "note"}
# implementation-guarantee levels of a conformance basis, strongest first
LEVEL = {"PROVED": 4, "CONDITIONAL": 3, "ASSUMED": 2, "UNKNOWN": 1, "BROKEN": 0}
MODEL_SCOPES = ("ABSTRACT", "HTTP_MODEL")
HOLD = ("SUPPORTED", "SINGLE_SOURCE", "NOT_INDEPENDENT", "CONDITIONAL")


# -- the four stages, loaded once ------------------------------------------------------
class State:
    def __init__(self, root):
        self.root = root
        self.snap = D.snapshot(root)
        self.g = G.Graph(root).build().validate()
        self.sums = self.g.summaries()
        self.R = E.Registry(root).check() if os.path.exists(os.path.join(root, E.EXTERNAL)) else None
        self.st = self.R.statuses() if self.R else {}
        self.reg = {e["id"]: e for e in self.g.reg["entries"]}
        p = os.path.join(root, CONCL)
        self.concl = json.load(open(p, encoding="utf-8")) if os.path.exists(p) else {"conclusions": []}
        self.cons = {c["id"]: c for c in self.concl.get("conclusions", []) if isinstance(c, dict) and "id" in c}
        self.findings = D.consistency(self.snap)
        self.trust = {t["node"]: (aid, t) for aid, a in self.snap["assets"].items() for t in a["trust"]}
        self.trust_text = {f"{aid}#t{i}": t for aid, e in self.reg.items() for i, t in enumerate(e.get("trust", []))}
        self.refines = {k: v for k, v in self.snap["refines"].items()}


def claims_of_asset(S, aid):
    """Claims that speak about an asset: named on the claim, the claims of the
    assumptions the asset relies on, and claims derived from either."""
    a = S.snap["assets"].get(aid, {})
    sm = S.sums.get(aid, {})
    assumptions = set(a.get("assumptions", [])) | {x for o in sm.get("unproved_assumptions", {}).get("own", []) for x in o["assumptions"]}
    direct = {cid for cid, c in S.snap["claims"].items() if aid in c.get("assets", []) or (c.get("assumption") in assumptions)}
    for k, r in S.refines.items():
        if r.get("proved_by") == aid:
            direct |= {cid for cid, c in S.snap["claims"].items() if c.get("layer") == "IMPLEMENTATION" and
                       any(x in c.get("direct_conditions", []) for x in r.get("required", []))}
    out, todo = set(direct), list(direct)
    while todo:
        x = todo.pop()
        for cid, c in S.snap["claims"].items():
            if x in c.get("derived_from", []) and cid not in out:
                out.add(cid)
                todo.append(cid)
    return sorted(out), sorted(assumptions)


def findings_about(S, ids):
    ids = set(ids)
    return [f for f in S.findings if f["object"] in ids or f["object"].split("#")[0] in ids
            or any(re.search(rf"\b{re.escape(i)}\b", f["message"]) for i in ids)]


def gate_of(F):
    sev = {f["severity"] for f in F if not (f["severity"] == "INFO")}
    return "FAIL" if "FAIL" in sev else ("REVIEW" if "REVIEW" in sev else "PASS")


# -- AR-F08: trace -----------------------------------------------------------------------
def trace_asset(S, aid):
    e, a, sm = S.reg[aid], S.snap["assets"].get(aid), S.sums.get(aid, {})
    gaps = []
    ps = e["proof_status"]
    stage1 = {"qualified_name": e["qualified_name"], "file": e["source"]["file"], "line": e["source"].get("line"),
              "guarantee_scope": e["guarantee_scope"],
              "status": {k: ps[k]["status"] for k in ("source", "compile", "kernel", "assumptions")},
              "machine_evidence": [{"status": k, "kind": r.get("kind"), "verification": r.get("verification"), "job_id": r.get("job_id")}
                                   for k in ("compile", "kernel", "assumptions") for r in ps[k].get("evidence", [])
                                   if r.get("kind") in ("ar-local", "ci-run")]}
    node = S.g.nodes.get(aid, {})
    stage2 = {"deps": node.get("deps"), "freshness": node.get("freshness"),
              "axioms": (sm.get("axioms") or {}).get("status"),
              "trust": [{"node": t["node"], "class": t["class"], "form": t["form"], "disposition": t["disposition"]} for t in (a or {}).get("trust", [])],
              "refines": sorted(k for k, r in S.refines.items() if r.get("proved_by") == aid),
              "unknown_constants": (a or {}).get("unknown", 0)}
    cl, assumptions = claims_of_asset(S, aid)
    ev = sorted({x for c in cl for x in S.snap["claims"][c]["evidence"]})
    stage3 = {"assumptions": [{"node": x, "claim": S.snap["assumptions"].get(x, {}).get("claim"),
                               "claim_status": S.snap["assumptions"].get(x, {}).get("claim_status")} for x in assumptions],
              "claims": [{"id": c, "layer": S.snap["claims"][c]["layer"], "status": S.snap["claims"][c]["status"],
                          "grade": S.snap["claims"][c].get("grade"), "conditions": S.snap["claims"][c]["conditions"]} for c in cl],
              "evidence": [{"id": x, "type": S.snap["evidence"][x]["type"], "lifecycle": S.snap["evidence"][x]["lifecycle"],
                            "machine_freshness": S.snap["evidence"][x]["machine_freshness"]} for x in ev]}
    for x in assumptions:
        if not S.snap["assumptions"].get(x, {}).get("claim"):
            gaps.append(finding("FAIL", "J01", aid, f"relies on {x}, which has no claim in the evidence registry"))
    for r in stage1["machine_evidence"]:
        if r["kind"] == "ci-run" and r["verification"] == "CI_VERIFIED":
            rec = [eid for eid, x in S.snap["evidence"].items() if (x.get("machine") or {}).get("job_id") == r["job_id"]]
            if not rec:
                gaps.append(finding("FAIL", "J02", aid, f"{r['status']} cites CI job {r['job_id']}, which has no evidence record"))
            elif not any(S.snap["evidence"][x]["lifecycle"] == "VALID" for x in rec):
                gaps.append(finding("FAIL", "J02", aid, f"{r['status']} cites CI job {r['job_id']}, whose record {rec[0]} is not VALID"))
    for t in stage2["trust"]:
        if t["disposition"] == "LINKED" and not any(o["node"] == t["node"] and o["assumptions"]
                                                   for o in sm.get("unproved_assumptions", {}).get("own", [])):
            gaps.append(finding("FAIL", "J03", t["node"], "LINKED trust item reaches no assumption node"))
    concl = sorted(cid for cid, c in S.cons.items() if aid in c.get("assets", []))
    if e["guarantee_scope"] not in MODEL_SCOPES and not stage2["refines"] and not any(
            S.cons[c]["kind"] == "PROFILE_CONFORMANCE" or S.cons[c].get("applies_via") for c in concl):
        gaps.append(finding("REVIEW", "J04", aid, f"{e['guarantee_scope']} asset is connected to no refinement and no conformance record"))
    if not concl:
        gaps.append(finding("INFO", "J05", aid, "not cited by any of the four kinds of conclusion"))
    stage4 = findings_about(S, [aid] + [t["node"] for t in stage2["trust"]])
    return {"id": aid, "type": "asset", "stage_i": stage1, "stage_ii": stage2, "stage_iii": stage3,
            "stage_iv": {"gate": gate_of(stage4), "findings": stage4}, "conclusions": concl, "gaps": gaps}


def trace_claim(S, cid):
    c = S.snap["claims"][cid]
    rel = [{"evidence": eid, "relation": e["relations"].get(cid), "lifecycle": e["lifecycle"], "type": e["type"]}
           for eid, e in S.snap["evidence"].items() if cid in e["relations"]]
    assets = sorted(a for a in S.snap["assets"] if cid in claims_of_asset(S, a)[0])
    F = findings_about(S, [cid])
    return {"id": cid, "type": "claim", "layer": c["layer"], "status": c["status"], "grade": c.get("grade"),
            "conditions": {"direct": c.get("direct_conditions", []), "inherited": c.get("inherited_conditions", [])},
            "derived_from": c["derived_from"], "assumption": c.get("assumption"), "evidence": rel, "assets": assets,
            "why": S.st.get(cid, {}).get("why", []), "stage_iv": {"gate": gate_of(F), "findings": F},
            "conclusions": sorted(k for k, x in S.cons.items() if cid in x.get("claims", []) or
                                  any(b.get("claim") == cid for b in x.get("basis", []) if isinstance(b, dict)))}


def trace_evidence(S, eid):
    e = S.snap["evidence"][eid]
    claims = sorted(e["relations"])
    assets = sorted({a for c in claims for a in trace_claim(S, c)["assets"]})
    F = findings_about(S, [eid])
    return {"id": eid, "type": "evidence", "kind": e["type"], "lifecycle": e["lifecycle"], "machine_freshness": e["machine_freshness"],
            "fingerprint_ok": e["fingerprint_ok"], "relations": e["relations"], "assets": assets,
            "stage_iv": {"gate": gate_of(F), "findings": F}}


def trace_assumption(S, nid):
    n = S.snap["assumptions"][nid]
    users = sorted(a for a, x in S.snap["assets"].items() if nid in claims_of_asset(S, a)[1])
    return {"id": nid, "type": "assumption", "claim": n.get("claim"), "claim_status": n.get("claim_status"), "assets": users,
            "conditions_of": sorted(c for c, x in S.snap["claims"].items() if nid in x.get("direct_conditions", []))}


def trace(S, x):
    if x in S.reg:
        return trace_asset(S, x)
    if x in S.snap["claims"]:
        return trace_claim(S, x)
    if x in S.snap["evidence"]:
        return trace_evidence(S, x)
    if x in S.snap["assumptions"]:
        return trace_assumption(S, x)
    if x in S.cons:
        return conclusion_view(S, S.cons[x])
    return None


# -- the four kinds of conclusion ----------------------------------------------------------
def ref_view(S, r):
    """A reference inside a conclusion: a trust item, an assumption, a claim or free text."""
    if r in S.trust_text:
        t = S.trust_text[r]
        return {"ref": r, "type": "trust", "form": t["form"], "class": t["class"], "disposition": t.get("disposition"), "text": t["text"]}
    if r in S.snap["assumptions"]:
        return {"ref": r, "type": "assumption", "claim": S.snap["assumptions"][r].get("claim"),
                "claim_status": S.snap["assumptions"][r].get("claim_status")}
    if r in S.snap["claims"]:
        return {"ref": r, "type": "claim", "status": S.snap["claims"][r]["status"]}
    return {"ref": r, "type": "text"}


def basis_level(S, b):
    if "refines" in b:
        r = S.refines.get(b["refines"])
        if r is None:
            return "BROKEN", f"no REFINES edge {b['refines']}"
        return {"PROVED": "PROVED", "CONDITIONAL": "CONDITIONAL"}.get(r["status"], "UNKNOWN"), f"REFINES {r['status']}"
    if "claim" in b:
        s = S.snap["claims"].get(b["claim"], {}).get("status")
        if s == "REFUTED":
            return "BROKEN", f"claim {s}"
        if s == "CONDITIONAL":
            return "CONDITIONAL", f"claim {s}"
        return ("ASSUMED", f"claim {s} (evidence, not proof)") if s in HOLD else ("UNKNOWN", f"claim {s}")
    if "assumption" in b:
        s = S.snap["assumptions"].get(b["assumption"], {}).get("claim_status")
        return ("BROKEN" if s == "REFUTED" else "ASSUMED"), f"assumption, claim {s}"
    return "BROKEN", "basis names nothing"


def conformance_level(S, c):
    lv = [basis_level(S, b) for b in c.get("basis", []) if isinstance(b, dict)]
    if not lv:
        return "UNKNOWN", []
    return min((l for l, _ in lv), key=LEVEL.get), lv


def conclusion_view(S, c):
    v = {"id": c["id"], "type": "conclusion", "kind": c["kind"], "text": c["text"], "assets": c["assets"]}
    scopes = sorted({S.reg[a]["guarantee_scope"] for a in c["assets"] if a in S.reg})
    kern = sorted({S.reg[a]["proof_status"]["kernel"]["status"] for a in c["assets"] if a in S.reg})
    v["proof"] = {"guarantee_scopes": scopes, "kernel": kern}
    if c["kind"] == "PROFILE_EXPRESSIVENESS":
        v["describes"] = c["describes"]
        v["limits"] = [ref_view(S, r) for r in c["limits"]]
        v["level"] = "MODEL"
    elif c["kind"] == "PROFILE_CONFORMANCE":
        lvl, parts = conformance_level(S, c)
        v.update(implementation=c["implementation"], profile=c["profile"],
                 basis=[dict(b, level=l, why=w) for b, (l, w) in zip(c["basis"], parts)], level=lvl)
    elif c["kind"] == "ES_APPLICABILITY":
        v.update(contract=[ref_view(S, r) for r in c["contract"]], environment=[ref_view(S, r) for r in c["environment"]],
                 observation=[ref_view(S, r) for r in c["observation"]], level="MODEL")
    elif c["kind"] == "SD_SECURITY":
        conds, deps, unknown = [], set(), 0
        for a in c["assets"]:
            for i, t in enumerate(S.reg.get(a, {}).get("trust", [])):
                if t["form"] in ("PREMISE", "SECTION_HYPOTHESIS", "SCOPE"):
                    conds.append({"ref": f"{a}#t{i}", "form": t["form"], "text": t["text"]})
            deps |= set(S.snap["assets"].get(a, {}).get("assumptions", []))
            deps |= {x for o in S.sums.get(a, {}).get("unproved_assumptions", {}).get("own", []) for x in o["assumptions"]}
            unknown += S.snap["assets"].get(a, {}).get("unknown", 0)
        impl = [conformance_level(S, S.cons[x])[0] for x in c.get("applies_via", []) if x in S.cons]
        v.update(property=c["property"], conditions=conds, dependencies=sorted(deps), unknown_constants=unknown,
                 level="MODEL", implementation_level=(min(impl, key=LEVEL.get) if impl else None))
    return v


def check_conclusions(S):
    F = []
    C = S.concl
    if C.get("schema") != "ar-conclusions/1":
        F.append(finding("FAIL", "K01", CONCL, "schema must be ar-conclusions/1"))
    seen = set()
    for i, c in enumerate(C.get("conclusions", [])):
        w = c.get("id", f"conclusions[{i}]") if isinstance(c, dict) else f"conclusions[{i}]"
        if not isinstance(c, dict):
            F.append(finding("FAIL", "K01", w, "not an object"))
            continue
        k = c.get("kind")
        if k not in KINDS:
            F.append(finding("FAIL", "K01", w, f"kind '{k}' is not one of {sorted(KINDS)}"))
            continue
        need, keys = COMMON | KINDS[k], set(c)
        if need - keys:
            F.append(finding("FAIL", "K01", w, f"missing {sorted(need - keys)}"))
            continue
        if keys - need - OPTIONAL:
            F.append(finding("FAIL", "K01", w, f"unknown keys {sorted(keys - need - OPTIONAL)} (a level is computed, never declared)"))
        if not re.fullmatch(r"ARCN-[A-Z]+-\d{2}", c["id"]) or c["id"] in seen:
            F.append(finding("FAIL", "K01", w, "id must be a new ARCN-<KIND>-NN"))
        seen.add(c["id"])
        for a in c["assets"]:
            if a not in S.reg:
                F.append(finding("FAIL", "K02", w, f"asset {a} is not registered"))
        for x in c.get("claims", []):
            if x not in S.snap["claims"]:
                F.append(finding("FAIL", "K02", w, f"claim {x} is not registered"))
        refs = [r for f in ("limits", "contract", "environment", "observation") for r in c.get(f, [])]
        for r in refs:
            if re.match(r"^(AR-[A-Z]+-\d{4}#t\d+|A:[A-Z0-9-]+|ARCL-[A-Z0-9-]+)$", r) and ref_view(S, r)["type"] == "text":
                F.append(finding("FAIL", "K02", w, f"{r} is not a trust item, assumption or claim"))
        if k == "PROFILE_CONFORMANCE":
            if not c["basis"]:
                F.append(finding("FAIL", "K03", w, "a conformance record needs a basis: a REFINES edge, a claim or an assumption"))
            for b in c["basis"]:
                l, why = basis_level(S, b) if isinstance(b, dict) else ("BROKEN", "not an object")
                if l == "BROKEN":
                    F.append(finding("FAIL" if "no REFINES" in why or "names nothing" in why or "not an object" in why else "REVIEW",
                                     "K03", w, f"basis {b}: {why}"))
        if k == "ES_APPLICABILITY" and (not c["environment"] or not c["observation"]):
            F.append(finding("FAIL", "K04", w, "an applicability record names its environment assumptions and its observation boundary"))
        for x in c.get("applies_via", []):
            if S.cons.get(x, {}).get("kind") != "PROFILE_CONFORMANCE":
                F.append(finding("FAIL", "K05", w, f"applies_via {x} is not a conformance record"))
        if k != "PROFILE_CONFORMANCE" and c.get("applies_via") is None and \
                any(S.reg.get(a, {}).get("guarantee_scope") not in MODEL_SCOPES for a in c["assets"]) and k == "SD_SECURITY":
            F.append(finding("REVIEW", "K05", w, "a security property of an implementation-scope asset with no conformance record to apply it through"))
    return F


# -- AR-F08: joint audit and coverage matrix -----------------------------------------------
def audit(S):
    rows, F = [], []
    for aid in sorted(S.reg):
        if S.reg[aid].get("withdrawn"):
            continue
        t = trace_asset(S, aid)
        F += t["gaps"]
        rows.append({"asset": aid, "scope": t["stage_i"]["guarantee_scope"],
                     "i": "/".join(t["stage_i"]["status"][k] for k in ("source", "compile", "kernel", "assumptions")),
                     "ii": f"deps {t['stage_ii']['deps']}, {len(t['stage_ii']['trust'])} trust, {len(t['stage_iii']['assumptions'])} assumptions",
                     "iii": ", ".join(f"{c['id']} {c['status']}" for c in t["stage_iii"]["claims"]) or "—",
                     "iv": t["stage_iv"]["gate"],
                     "conclusions": ", ".join(f"{c} ({S.cons[c]['kind']})" for c in t["conclusions"]) or "—"})
    for f in S.findings:
        if f["severity"] == "FAIL":
            F.append(finding("FAIL", "J06", f["object"], f"stage IV gate: {f['rule']} {f['message']}"))
    F += check_conclusions(S)
    kinds = collections.Counter(c["kind"] for c in S.cons.values())
    for k in KINDS:
        if not kinds[k]:
            F.append(finding("FAIL", "J07", k, "no registered conclusion of this kind: AR cannot show that it expresses it"))
    return rows, F


# -- AR-F11: evidence boundary -------------------------------------------------------------
MACHINE_TYPES = ("FORMAL_PROOF", "MACHINE_CHECK")


def boundary(S):
    out = {"unknown_claims": [], "unsupported_claims": [], "unresolved_trust": [], "unknown_assets": [],
           "assumptions": [], "unchecked_correspondences": []}
    for cid, c in sorted(S.snap["claims"].items()):
        if c["status"] in ("UNKNOWN", "CONTESTED"):
            out["unknown_claims"].append({"id": cid, "status": c["status"], "why": S.st.get(cid, {}).get("why", [])})
        elif c["status"] in ("UNSUPPORTED", "SCOPE_LIMITED"):
            out["unsupported_claims"].append({"id": cid, "status": c["status"], "layer": c["layer"]})
    for aid, a in sorted(S.snap["assets"].items()):
        for t in a["trust"]:
            if t["disposition"] == "UNRESOLVED":
                out["unresolved_trust"].append({"node": t["node"], "class": t["class"], "form": t["form"],
                                                "text": S.trust_text.get(t["node"], {}).get("text")})
        node = S.g.nodes.get(aid, {})
        sm = S.sums.get(aid, {})
        unk = [k for k, v in (("deps", node.get("deps")), ("axioms", (sm.get("axioms") or {}).get("status")),
                              ("kernel", node.get("status", {}).get("kernel")), ("assumptions", node.get("status", {}).get("assumptions")))
               if v in ("UNKNOWN", "NOT_RUN")]
        if unk:
            out["unknown_assets"].append({"id": aid, "unknown": unk, "why": (sm.get("dependencies") or {}).get("why")})
    for nid, n in sorted(S.snap["assumptions"].items()):
        ev = [x for x, e in S.snap["evidence"].items() if e["lifecycle"] == "VALID" and n.get("claim") in e["relations"]
              and e["relations"][n.get("claim")] == "SUPPORTS"]
        types = sorted({S.snap["evidence"][x]["type"] for x in ev})
        out["assumptions"].append({"node": nid, "claim": n.get("claim"), "claim_status": n.get("claim_status"), "evidence_types": types})
        sem = next((x for x in S.g.sem.get("nodes", []) if x["id"] == nid), {})
        if sem.get("cls") == "IMPL_CORRESPONDENCE" and not any(t in MACHINE_TYPES for t in types):
            out["unchecked_correspondences"].append({"node": nid, "label": sem.get("label"), "claim_status": n.get("claim_status"),
                                                     "evidence_types": types or ["none"]})
    out["counts"] = {k: len(v) for k, v in out.items() if isinstance(v, list)}
    return out


# -- AR-F09: replay ------------------------------------------------------------------------
def _drop_condition(d):
    p = os.path.join(d, E.EXTERNAL)
    x = json.load(open(p, encoding="utf-8"))
    c = next(c for c in x["claims"] if c["id"] == "ARCL-NGX-C-REFINES-SPEC")
    c["derived_from"][0]["conditions"] = [y for y in c["derived_from"][0]["conditions"] if y != "A:NGX-SHIM-LAYOUT"]
    json.dump(x, open(p, "w", encoding="utf-8"), ensure_ascii=False, indent=1)


def _drop_evidence(d):
    p = os.path.join(d, E.EXTERNAL)
    x = json.load(open(p, encoding="utf-8"))
    x["evidence"] = [e for e in x["evidence"] if e["id"] != "AREV-VAL-WITNESS-RECHECK"]
    json.dump(x, open(p, "w", encoding="utf-8"), ensure_ascii=False, indent=1)


def _expire_ci(d):
    p = os.path.join(d, E.EXTERNAL)
    x = json.load(open(p, encoding="utf-8"))
    for e in x["evidence"]:
        if e["id"].startswith("AREV-CI-") and e["lifecycle"]["status"] == "VALID":
            e["lifecycle"] = {"status": "EXPIRED", "history": e["lifecycle"]["history"] + [{"date": "2026-12-21", "to": "EXPIRED", "reason": "replay"}]}
    json.dump(x, open(p, "w", encoding="utf-8"), ensure_ascii=False, indent=1)


# Each replay: a merged PR (base = main before it, head = its merge), or a
# counterfactual edit of a merged tree.  "expect" lists what today's tools
# must find: (where, severity, rule, text) with where = new (in the head,
# not in the base), gone (in the base, not in the head) or change (a
# comparison finding).
REPLAYS = [
    {"id": "RP-01", "label": "#415 EX01–EX10 改动 nginx 请求行单元（真实）", "base": "6a12ac2", "head": "c98b69a",
     "kind": "过期证据",
     "expect": [("new", "FAIL", "G01", "AR-IMPL-0004"), ("new", "FAIL", "G01", "FRESH machine evidence")]},
    {"id": "RP-02", "label": "#423 AR-III/AR-IV 合并与 CI 证据补登记（真实）", "base": "3202373", "head": "66de240",
     "kind": "过期证据的修复；条件集合披露",
     "expect": [("gone", "FAIL", "G01", "FRESH machine evidence"), ("change", "REVIEW", "C18", "required condition"),
                ("change", "INFO", "C12", "AREV-CI-156577137887")]},
    {"id": "RP-03", "label": "反事实：在 #423 合并后的树上删除 ARCL-NGX-C-REFINES-SPEC 的一个必要条件", "base": "66de240", "head": "66de240",
     "mutate": _drop_condition, "kind": "条件变化",
     "expect": [("change", "FAIL", "C16", "A:NGX-SHIM-LAYOUT")]},
    {"id": "RP-04", "label": "反事实：在 #423 合并后的树上删除一条仍被文档引用的证据记录", "base": "66de240", "head": "66de240",
     "mutate": _drop_evidence, "kind": "引用断裂",
     "expect": [("change", "REVIEW", "C14", "AREV-VAL-WITNESS-RECHECK"), ("new", "FAIL", "R01", "AREV-VAL-WITNESS-RECHECK")]},
    {"id": "RP-05", "label": "反事实：在 #423 合并后的树上把当前 CI 证据记为 EXPIRED", "base": "66de240", "head": "66de240",
     "mutate": _expire_ci, "kind": "过期证据",
     "expect": [("new", "FAIL", "G02", "AR-IMPL-0004"), ("change", "REVIEW", "C11", "ARCL-F-NGX-VST")]},
]


def _worktree(rev):
    d = tempfile.mkdtemp(prefix="ar-replay-")
    subprocess.run(["git", "-C", ROOT, "worktree", "add", "--detach", "-q", d, rev], check=True, capture_output=True)
    return d


def _drop(d):
    subprocess.run(["git", "-C", ROOT, "worktree", "remove", "--force", d], capture_output=True)
    shutil.rmtree(d, ignore_errors=True)


def _key(f):
    return (f["severity"], f["rule"], f["object"], f["message"])


def replay_one(rp):
    db, dh = _worktree(rp["base"]), _worktree(rp["head"])
    try:
        if rp.get("mutate"):
            rp["mutate"](dh)
        base, head = D.snapshot(db), D.snapshot(dh)
        files = subprocess.run(["git", "-C", ROOT, "diff", "--name-only", rp["base"], rp["head"]],
                               capture_output=True, text=True).stdout.split() if rp["base"] != rp["head"] else [E.EXTERNAL]
        imp = D.impact(head, base, files)
        fb, fh = D.consistency(base), D.consistency(head)
        kb, kh = {_key(f) for f in fb}, {_key(f) for f in fh}
        new = [f for f in fh if _key(f) not in kb]
        gone = [f for f in fb if _key(f) not in kh]
        change = [f for f in D.compare(base, head, imp) if f["rule"].startswith("C")]
    finally:
        _drop(db)
        _drop(dh)
    pools = {"new": new, "gone": gone, "change": change}
    results = []
    for where, sev, rule, text in rp["expect"]:
        hit = [f for f in pools[where] if f["severity"] == sev and f["rule"] == rule and (text in f["object"] or text in f["message"])]
        results.append({"expect": f"{where} {sev} {rule} {text}", "found": bool(hit), "finding": hit[0] if hit else None})
    gate = "FAIL" if any(f["severity"] == "FAIL" for f in new + change) else ("REVIEW" if any(f["severity"] == "REVIEW" for f in new + change) else "PASS")
    return {"id": rp["id"], "label": rp["label"], "kind": rp["kind"], "base": rp["base"], "head": rp["head"],
            "counterfactual": bool(rp.get("mutate")), "gate": gate, "results": results,
            "counts": {w: dict(collections.Counter(f["severity"] for f in p)) for w, p in pools.items()},
            "ok": all(r["found"] for r in results)}


def replay(ids=None):
    return [replay_one(rp) for rp in REPLAYS if not ids or rp["id"] in ids]


# -- AR-F12: the frozen consumer interface -------------------------------------------------
def load_iface(root):
    p = os.path.join(root, IFACE)
    return json.load(open(p, encoding="utf-8")) if os.path.exists(p) else None


def iface_selftest(S):
    """Every command the interface declares answers with at least its declared keys,
    and every id in the registries matches its declared pattern."""
    F = []
    I = load_iface(S.root)
    if not I:
        return [finding("FAIL", "I01", IFACE, "missing")]
    Q = _load("ar_query", "ar-query.py")
    for cmd, spec in I["commands"].items():
        arg = spec.get("example")
        try:
            out = Q.run(S, cmd, arg)
        except Exception as ex:                               # a command that cannot answer breaks the interface
            F.append(finding("FAIL", "I02", cmd, f"fails on {arg}: {ex}"))
            continue
        missing = [k for k in I["envelope"] if k not in out] + [k for k in spec["keys"] if k not in (out.get("data") or {})]
        if missing:
            F.append(finding("FAIL", "I02", cmd, f"output lacks declared keys {missing}"))
    pats = {k: re.compile(v) for k, v in I["ids"].items()}
    for kind, ids in (("asset", S.reg), ("claim", S.snap["claims"]), ("evidence", S.snap["evidence"]),
                      ("assumption", S.snap["assumptions"]), ("conflict", S.snap["conflicts"]), ("conclusion", S.cons),
                      ("trust", S.trust)):
        for x in ids:
            if not pats[kind].fullmatch(x):
                F.append(finding("FAIL", "I03", x, f"{kind} id does not match {I['ids'][kind]}"))
    F += check_migrations(S.root)
    for path, schema in I["files"].items():
        p = os.path.join(S.root, path)
        got = json.load(open(p, encoding="utf-8")).get("schema") if os.path.exists(p) else None
        if got != schema:
            F.append(finding("FAIL", "I04", path, f"schema {got}, the interface declares {schema}"))
    return F


def compat(base_root, head_root):
    """AR-F12 compatibility: inside one major version the interface only grows."""
    F = []
    B, H = load_iface(base_root), load_iface(head_root)
    if not B:
        return [finding("INFO", "I05", IFACE, "no interface at the base: only the ids are compared")] + id_changes(base_root, head_root)
    if not H:
        return [finding("FAIL", "I05", IFACE, "interface removed")]
    major = lambda v: int(str(v).split(".")[0])
    bump = major(H["version"]) > major(B["version"])
    sev = "REVIEW" if bump else "FAIL"
    for cmd, spec in B["commands"].items():
        if cmd not in H["commands"]:
            F.append(finding(sev, "I05", cmd, "command removed"))
            continue
        gone = sorted(set(spec["keys"]) - set(H["commands"][cmd]["keys"]))
        if gone:
            F.append(finding(sev, "I05", cmd, f"output keys removed: {gone}"))
    for k, v in B["ids"].items():
        if H["ids"].get(k) != v:
            F.append(finding(sev, "I05", k, f"id pattern changed: {v} -> {H['ids'].get(k)}"))
    for k, v in B["files"].items():
        if H["files"].get(k) != v:
            F.append(finding(sev, "I05", k, f"file schema changed: {v} -> {H['files'].get(k)}"))
    if set(B["envelope"]) - set(H["envelope"]):
        F.append(finding(sev, "I05", "envelope", "envelope keys removed"))
    F += id_changes(base_root, head_root, sev)
    if bump and not F:
        F.append(finding("REVIEW", "I05", IFACE, f"major version {B['version']} -> {H['version']} with no breaking change"))
    return F


# -- AR-F16: frozen ids ---------------------------------------------------------------------
MIGR = "registry/id-migrations.json"
ACTIONS = {"RETIRED", "RENAMED", "REBOUND"}


def _json(root, rel):
    p = os.path.join(root, rel)
    return json.load(open(p, encoding="utf-8")) if os.path.exists(p) else {}


def identities(root):
    """Every registered id, with what it is bound to.  An id is rebound when
    this identity changes: an asset's qualified name; a trust item's class,
    form and text; a claim's layer and text; an evidence record's type and
    reference; an assumption node's class and label; a conflict's claim and
    evidence; a conclusion's kind, assets and text (AR v1.0.1)."""
    out = {}
    for e in _json(root, "registry/assets.json").get("entries", []):
        out[e["id"]] = ("asset", e.get("qualified_name"))
        for i, t in enumerate(e.get("trust", [])):
            out[f"{e['id']}#t{i}"] = ("trust", D.sha(f"{t.get('class')}|{t.get('form')}|{t.get('text')}"))
    x = _json(root, E.EXTERNAL)
    for c in x.get("claims", []):
        out[c["id"]] = ("claim", D.sha(f"{c.get('layer')}|{c.get('text')}"))
    for e in x.get("evidence", []):
        r = e.get("ref") or {}
        out[e["id"]] = ("evidence", f"{e.get('type')}|{r.get('path')}|{r.get('pointer') or r.get('key') or r.get('id')}")
    for k in x.get("conflicts", []):
        out[k["id"]] = ("conflict", f"{k.get('claim')}|{','.join(sorted(k.get('evidence', [])))}")
    for n in _json(root, "registry/graph/semantic.json").get("nodes", []):
        if n.get("kind") == "ASSUMPTION":
            out[n["id"]] = ("assumption", D.sha(f"{n.get('cls')}|{n.get('label')}"))
    for c in _json(root, CONCL).get("conclusions", []):
        if isinstance(c, dict) and "id" in c:
            out[c["id"]] = ("conclusion", D.sha(f"{c.get('kind')}|{','.join(sorted(c.get('assets', [])))}|{c.get('text')}"))
    return out


def migrations(root):
    return [m for m in _json(root, MIGR).get("migrations", []) if isinstance(m, dict)]


def check_migrations(root):
    """The migration log itself, and ids that it retired coming back (reuse)."""
    F = []
    x = _json(root, MIGR)
    if x.get("schema") != "ar-id-migrations/1":
        return [finding("FAIL", "I08", MIGR, "schema must be ar-id-migrations/1")]
    ids = identities(root)
    for i, m in enumerate(x.get("migrations", [])):
        w = f"{MIGR}[{i}]"
        if not isinstance(m, dict) or {"id", "kind", "action", "date", "reason"} - set(m) or m.get("action") not in ACTIONS:
            F.append(finding("FAIL", "I08", w, "needs id, kind, action (RETIRED, RENAMED, REBOUND), date and reason"))
            continue
        if m["action"] == "RENAMED" and m.get("to") not in ids:
            F.append(finding("FAIL", "I08", m["id"], f"renamed to {m.get('to')}, which is not registered"))
        if m["action"] in ("RETIRED", "RENAMED") and m["id"] in ids:
            F.append(finding("FAIL", "I08", m["id"], f"{m['action']} in the migration log but registered again: an id is never reused"))
    return F


def id_changes(base_root, head_root, sev="FAIL"):
    """AR-F16: registered ids are kept, never reused, never silently rebound."""
    F = []
    B, H = identities(base_root), identities(head_root)
    mb, mh = migrations(base_root), migrations(head_root)
    key = lambda m: json.dumps(m, ensure_ascii=False, sort_keys=True)   # the whole record: none of its fields may change (AR v1.0.1)
    if [key(m) for m in mh[:len(mb)]] != [key(m) for m in mb]:
        for i, m in enumerate(mb):
            if i >= len(mh) or key(mh[i]) != key(m):
                F.append(finding(sev, "I09", m.get("id"), f"migration record {i} removed, changed or moved: the log only grows at its end, "
                                                       "and a record, reason included, never changes"))
    new = [m for m in mh if key(m) not in {key(y) for y in mb}]
    by = {}
    for m in new:
        by.setdefault(m["id"], []).append(m)
    for x, (kind, ident) in sorted(B.items()):
        ms = by.get(x, [])
        if x not in H:
            m = next((m for m in ms if m["action"] in ("RETIRED", "RENAMED")), None)
            if m:
                F.append(finding("REVIEW", "I06", x, f"{kind} id {m['action'].lower()}" + (f" to {m.get('to')}" if m.get("to") else "") + f": {m['reason']}"))
            else:
                F.append(finding(sev, "I06", x, f"{kind} id removed without a migration record (withdraw it, change its lifecycle, "
                                               f"or record it in {MIGR})"))
        elif H[x] != (kind, ident):
            m = next((m for m in ms if m["action"] == "REBOUND"), None)
            what = "now names a different kind of object" if H[x][0] != kind else f"is bound to a different {kind}"
            if m:
                F.append(finding("REVIEW", "I07", x, f"{what} (recorded: {m['reason']})"))
            else:
                F.append(finding(sev, "I07", x, f"{what} without a REBOUND migration record"))
    retired = {m["id"] for m in mb + mh if m.get("action") in ("RETIRED", "RENAMED")}
    for x in sorted(set(H) & retired):
        F.append(finding("FAIL", "I08", x, "a retired id is registered again: an id is never reused"))
    return F


# -- report (AR-F14) -----------------------------------------------------------------------
def md_table(head, rows):
    out = ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)]
    for r in rows:
        out.append("| " + " | ".join(str(x).replace("|", "\\|").replace("\n", " ") for x in r) + " |")
    return "\n".join(out)


def generated(S, rp=None):
    rows, F = audit(S)
    b = boundary(S)
    parts = {}
    parts["matrix"] = md_table(["资产", "保证范围", "I 源码/编译/内核/假设", "II 依赖与信任项", "III 相关主张", "IV 闸门", "结论"],
                               [[r["asset"], r["scope"], r["i"], r["ii"], r["iii"], r["iv"], r["conclusions"]] for r in rows])
    c = collections.Counter(f["severity"] for f in F)
    parts["audit"] = (f"联合审计：{len(rows)} 条资产；FAIL {c['FAIL']}、REVIEW {c['REVIEW']}、INFO {c['INFO']}。\n\n"
                      + md_table(["级别", "规则", "对象", "说明"], [[f["severity"], f["rule"], f["object"], f["message"]]
                                                               for f in F if f["severity"] != "INFO"] or [["—", "—", "—", "没有 FAIL 或 REVIEW"]]))
    parts["conclusions"] = md_table(["编号", "类别", "结论", "资产", "级别", "实现层级别 / 依据"],
                                    [[v["id"], v["kind"], v["text"], ", ".join(v["assets"]), v["level"],
                                      (v.get("implementation_level") or "—") if v["kind"] == "SD_SECURITY" else
                                      ("; ".join(f"{list(x.keys())[0]}={list(x.values())[0]} → {x['level']}" for x in v["basis"]) if v["kind"] == "PROFILE_CONFORMANCE" else "—")]
                                     for v in (conclusion_view(S, x) for x in S.cons.values())])
    parts["boundary"] = "\n\n".join([
        "计数：" + "，".join(f"{k} {v}" for k, v in b["counts"].items()) + "。",
        md_table(["主张", "状态", "原因"], [[x["id"], x["status"], "; ".join(x["why"])] for x in b["unknown_claims"]] or [["—", "—", "—"]]),
        md_table(["信任项", "类", "形式", "内容"], [[x["node"], x["class"], x["form"], x["text"]] for x in b["unresolved_trust"]] or [["—"] * 4]),
        md_table(["资产", "未知项", "原因"], [[x["id"], ", ".join(x["unknown"]), x["why"] or "—"] for x in b["unknown_assets"]] or [["—"] * 3]),
        md_table(["实现对应假设", "内容", "主张状态", "现有证据类型"],
                 [[x["node"], x["label"], x["claim_status"], ", ".join(x["evidence_types"])] for x in b["unchecked_correspondences"]] or [["—"] * 4]),
    ])
    if rp is not None:
        parts["replay"] = md_table(["回放", "类别", "base → head", "反事实", "闸门", "期望的发现", "结果"],
                                   [[r["id"], r["kind"], f"{r['base']} → {r['head']}", "是" if r["counterfactual"] else "否", r["gate"],
                                     "<br>".join(x["expect"] for x in r["results"]), "全部识别" if r["ok"] else "有遗漏"] for r in rp])
    return parts, F


def write(root, with_replay=True):
    # The audit reads this very report (a retired id still named in a region
    # not yet regenerated is a finding), so repeat until nothing changes.
    p = os.path.join(root, REPORT)
    replayed = replay() if with_replay else None
    for _ in range(4):
        before = t = open(p, encoding="utf-8").read()
        parts, _f = generated(State(root), replayed)
        for k, v in parts.items():
            t, n = re.subn(rf"(<!-- ar-final:{k} -->)\n(?:.*?\n)?(<!-- /ar-final:{k} -->)", lambda m: m.group(1) + "\n" + v + "\n" + m.group(2), t, flags=re.S)
            if not n:
                raise SystemExit(f"{REPORT}: no generated region '{k}'")
        if t == before:
            return
        open(p, "w", encoding="utf-8").write(t)
    raise SystemExit(f"{REPORT}: the generated regions do not settle")


def check(root):
    S = State(root)
    _, F = audit(S)
    F += iface_selftest(S)
    parts, _ = generated(S)
    p = os.path.join(root, REPORT)
    if os.path.exists(p):
        t = open(p, encoding="utf-8").read()
        for k, v in parts.items():
            m = re.search(rf"<!-- ar-final:{k} -->\n(.*?)\n<!-- /ar-final:{k} -->", t, flags=re.S)
            if not m or m.group(1) != v:
                F.append(finding("FAIL", "W01", REPORT, f"generated region '{k}' is out of date (run scripts/entry-docs.py generate; do not commit it: main regenerates it after the merge)"))
    return F


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["audit", "trace", "replay", "boundary", "conclusions", "compat", "check", "write"])
    ap.add_argument("ids", nargs="*")
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--base")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    dump = lambda o: print(json.dumps(o, ensure_ascii=False, indent=1, default=list))
    if a.cmd == "replay":
        rs = replay(a.ids)
        if a.json:
            dump(rs)
        else:
            for r in rs:
                print(f"{'ok  ' if r['ok'] else 'MISS'} {r['id']} {r['label']}: gate {r['gate']}")
                for x in r["results"]:
                    print(f"     {'found' if x['found'] else 'MISSING'}  {x['expect']}")
        return 0 if all(r["ok"] for r in rs) else 1
    if a.cmd == "write":
        write(a.root)
        print(f"wrote {REPORT}")
        return 0
    if a.cmd == "compat":
        if not a.base:
            ap.error("--base is required")
        d = D.worktree(a.base)
        try:
            F = compat(d, a.root)
        finally:
            D.drop_worktree(d)
        for f in F:
            print(f"{f['severity']:<6} {f['rule']} {f['object']}: {f['message']}")
        print(f"interface compatibility: FAIL {sum(f['severity'] == 'FAIL' for f in F)}")
        return 1 if any(f["severity"] == "FAIL" for f in F) else 0
    if a.cmd == "check":
        F = check(a.root)
        for f in F:
            if f["severity"] != "INFO":
                print(f"{f['severity']:<6} {f['rule']} {f['object']}: {f['message']}")
        c = collections.Counter(f["severity"] for f in F)
        print(f"AR-FINAL: FAIL {c['FAIL']}, REVIEW {c['REVIEW']}, INFO {c['INFO']}")
        return 1 if c["FAIL"] else 0
    S = State(a.root)
    if a.cmd == "trace":
        outs = [trace(S, x) for x in a.ids]
        for x, o in zip(a.ids, outs):
            if o is None:
                print(f"{x}: not a registered asset, claim, evidence record, assumption or conclusion", file=sys.stderr)
                return 1
        dump(outs if len(outs) != 1 else outs[0])
        return 0
    if a.cmd == "audit":
        rows, F = audit(S)
        if a.json:
            dump({"matrix": rows, "findings": F})
        else:
            for f in F:
                if f["severity"] != "INFO":
                    print(f"{f['severity']:<6} {f['rule']} {f['object']}: {f['message']}")
            c = collections.Counter(f["severity"] for f in F)
            print(f"joint audit: {len(rows)} assets; FAIL {c['FAIL']}, REVIEW {c['REVIEW']}, INFO {c['INFO']}")
        return 1 if any(f["severity"] == "FAIL" for f in F) else 0
    if a.cmd == "boundary":
        dump(boundary(S))
        return 0
    if a.cmd == "conclusions":
        dump([conclusion_view(S, c) for c in S.cons.values()])
        return 1 if any(f["severity"] == "FAIL" for f in check_conclusions(S)) else 0


if __name__ == "__main__":
    sys.exit(main())
