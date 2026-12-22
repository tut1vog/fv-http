#!/usr/bin/env python3
"""Evidence consistency and continuous audit (AR-IV, AR31-AR40;
docs/ar-iv.md).

AR-I to AR-III built the registry (assets), the dependency graph and the
evidence registry.  This script connects them over time: it takes a
snapshot of every trust state the three compute, checks the global rules
that span them, and compares two commits so that a conclusion is not cited
after the evidence behind it has gone.

Nothing here is stored: a snapshot is computed from the registry files with
the current scripts (scripts/ar-check.py, ar-graph.py, ar-evidence.py).
The base of a comparison is checked out into a temporary git worktree.

Findings carry a gate class (AR38):
  FAIL    the change claims more than its basis: a checker error, withdrawn
          or expired evidence still behind a current status, a conditional
          result made unconditional by deleting its conditions, a broken
          reference, a declaration that disagrees with the machine
  REVIEW  a person should look: a downgrade to UNKNOWN, a newly disclosed
          unresolved premise, evidence leaving VALID, an explanation that no
          longer matches the evidence (honest limitation is allowed: it is
          never FAIL)
  INFO    new evidence, ordinary changes of counts

usage:
  ar-delta.py check                       global consistency of this tree
                                          (AR31, AR34, AR35); fails on FAIL
  ar-delta.py snapshot [--json F]         the trust state of this tree (AR36)
  ar-delta.py impact --base REV           affected assets, claims, evidence for
                                          the files changed since REV (AR32,
                                          AR33) and the checks to re-run (AR37)
  ar-delta.py report --base REV [--json F] [--md F] [--gate]
                                          the PR-level change report (AR40);
                                          with --gate, exit 1 on any FAIL (AR38)
  --root DIR                              use the tree under DIR (tests)
"""
import argparse, collections, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SEVERITY = ["FAIL", "REVIEW", "INFO"]
STRONG = {"compile": {"PASSED"}, "kernel": {"CHECKED"}, "assumptions": {"CLOSED", "AXIOMS"}}
CLAIM_RANK = {"SUPPORTED": 3, "SINGLE_SOURCE": 2, "NOT_INDEPENDENT": 1, "CONDITIONAL": 1}
REFINES_RANK = {"PROVED": 2, "CONDITIONAL": 1, "UNKNOWN": 0}
DOCS_REF = ["docs/ar-i.md", "docs/ar-ii.md", "docs/ar-iii.md", "docs/ar-iv.md", "docs/ar-final.md", "docs/ar-interface.md",
            "docs/ar-maintenance.md", "docs/asset-registry.md", "docs/entry/ar.md"]
CORR_CLASSES = ("IMPL_CORRESPONDENCE", "EXTERNAL_EVIDENCE")


def _load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


C = _load("ar_check", "ar-check.py")
G = _load("ar_graph", "ar-graph.py")
E = _load("ar_evidence", "ar-evidence.py")


def finding(sev, rule, obj, msg, cause=None):
    return {"severity": sev, "rule": rule, "object": obj, "message": msg, **({"cause": cause} if cause else {})}


def sha(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()[:16]


# -- AR36: snapshot ---------------------------------------------------------------
def own_conditions(c, s):
    """A claim's direct conditions: those its derivations keep, and those whose
    discharge is not VALID (they still count, AR-F15)."""
    kept = (s.get("derivation") or {}).get("kept_by_review", [])
    return [x for d in c.get("derived_from", []) if isinstance(d, dict) for x in d.get("conditions", [])] + list(kept)


def snapshot(root):
    """Every trust state of the tree under root, as plain data."""
    out = {"root": root, "errors": {}}
    chk = C.Checker(root)
    try:
        chk.run()
    except Exception as ex:                                   # an unreadable registry is itself a finding
        chk.errors.append(f"ar-check: {ex}")
    out["errors"]["ar-check"] = list(chk.errors)
    g = G.Graph(root).build().validate()
    sums = g.summaries()
    out["errors"]["ar-graph"] = list(g.errors)
    ext = os.path.exists(os.path.join(root, E.EXTERNAL))
    R = E.Registry(root).check() if ext else None
    out["errors"]["ar-evidence"] = list(R.errors) if R else []
    out["warnings"] = {"ar-evidence": list(R.warnings) if R else []}
    reg = g.reg
    assets = {}
    for e in reg["entries"]:
        if e.get("withdrawn"):
            continue
        n = g.nodes.get(e["id"], {})
        s = sums.get(e["id"], {})
        assets[e["id"]] = {
            "qualified_name": e["qualified_name"], "file": e["source"]["file"], "statement_sha": sha(e["statement"]["text"]),
            "status": {k: e["proof_status"][k]["status"] for k in ("compile", "kernel", "assumptions")},
            "freshness": n.get("freshness"), "guarantee_scope": e["guarantee_scope"],
            "ci_jobs": sorted({r.get("job_id") for k in ("compile", "kernel", "assumptions")
                               for r in e["proof_status"][k].get("evidence", []) if r.get("kind") == "ci-run" and r.get("job_id")}),
            "trust": [{"node": f"{e['id']}#t{i}", "class": t["class"], "form": t["form"], "disposition": t.get("disposition"),
                       "ref": t.get("ref", []), "discharged_by": t.get("discharged_by", []), "text_sha": sha(t["text"])}
                      for i, t in enumerate(e["trust"]) if t["form"] != "GLOBAL_AXIOM"],
            "assumptions": sorted({a for o in s.get("unproved_assumptions", {}).get("own", []) for a in o["assumptions"]}
                                  | {v["assumption"] for v in s.get("unproved_assumptions", {}).get("via_statement", [])}),
            "unknown": len(s.get("unknown", [])),
            "inputs": (g.local or {}).get("entries", {}).get(e["qualified_name"], {}).get("deps", {}).get("inputs", []),
            "closure": sorted(g.statement_closure(e["id"])) if n.get("deps") == "KNOWN" else [],
        }
    out["assets"] = assets
    out["refines"] = {f"{x['from']} -> {x['to']}": {"status": x.get("status"), "proved_by": x.get("proved_by"),
                                                     "conditional_on": sorted(x.get("conditional_on", [])),
                                                     "required": sorted(x.get("required_conditions", [])),
                                                     "complete": x.get("conditions_complete"), "why": x.get("why", [])}
                      for x in g.edges if x["type"] == "REFINES"}
    out["assumptions"] = {nid: {"claim": n.get("claim"), "claim_status": n.get("claim_status")}
                          for nid, n in g.nodes.items() if n["kind"] == "ASSUMPTION"}
    claims, evidence, conflicts = {}, {}, {}
    out["discharges"] = []
    if R:
        st = R.statuses()
        for cid, c in R.claims.items():
            s = st[cid]
            claims[cid] = {"layer": c.get("layer"), "status": s["status"], "grade": s.get("grade"), "conditions": s.get("conditions", []),
                           "assumption": c.get("assumption"), "assets": c.get("assets", []),
                           "derived_from": [d.get("from") for d in c.get("derived_from", []) if isinstance(d, dict)],
                           "derivation_conditions": own_conditions(c, s),
                           "direct_conditions": sorted(set(own_conditions(c, s))),
                           "inherited_conditions": sorted(set(s.get("conditions", [])) - set(own_conditions(c, s))),
                           "versions": sorted(c.get("versions", [])),
                           "evidence": sorted(e["id"] for e, r in R.relations_of(cid) if r.get("relation") in ("SUPPORTS", "REFUTES"))}
        for eid, e in R.evidence.items():
            content, why = R.resolve(e.get("ref"))
            app = e.get("applicability") or {}
            evidence[eid] = {"type": e.get("type"), "lifecycle": R.lifecycle(e), "machine": e.get("machine"),
                             "machine_freshness": R.machine_freshness(e),
                             "fingerprint_ok": (not why) and E.sha(content) == e.get("fingerprint"),
                             "paths": sorted({(e.get("ref") or {}).get("path", "")} | set((e.get("reproducibility") or {}).get("materials", []))),
                             "relations": {r["claim"]: r["relation"] for r in e.get("relations", []) if isinstance(r, dict) and "claim" in r},
                             "versions": app.get("versions", [])}
        out["discharges"] = [{"claim": cid, "from": frm, "condition": x.get("condition"), "by": x.get("by"),
                              "verdict": R.discharge_verdict(cid, frm, x, lambda k: st.get(k, {}).get("status"))[0]}
                             for cid, frm, x in R.discharges()]
        conflicts = {k: {"claim": v.get("claim"), "evidence": v.get("evidence", []), "resolution": v.get("resolution"),
                         "reading": v.get("reading")} for k, v in R.conflicts.items()}
    out["claims"], out["evidence"], out["conflicts"] = claims, evidence, conflicts
    cp = os.path.join(root, "registry/conclusions.json")
    out["conclusions"] = sorted(c["id"] for c in json.load(open(cp, encoding="utf-8")).get("conclusions", [])
                                if isinstance(c, dict) and "id" in c) if os.path.exists(cp) else []
    out["ci_objects"] = {str(j): [f for f, _ in r.get("object", {}).get("files", [])] for j, r in g.ci.items()}
    out["semantic_sources"] = sorted({n.get("source", {}).get("path") for n in g.sem.get("nodes", [])}
                                     | {x.get("source", {}).get("path") for x in g.sem.get("edges", [])} - {None})
    out["metrics"] = metrics(out)
    return out


def metrics(s):
    a = s["assets"].values()
    impl_types = {"SOURCE_INSPECTION", "DIFFERENTIAL_TEST", "VERSION_RECORD", "IMPLEMENTATION_OBSERVATION", "PUBLISHED_CASE", "MACHINE_CHECK"}
    impl_claims = {c for c, x in s["claims"].items() if x["layer"] == "IMPLEMENTATION"}
    cs = collections.Counter(x["status"] for x in s["claims"].values())
    return collections.OrderedDict([
        ("登记资产", len(s["assets"])),
        ("编译通过（PASSED）", sum(1 for x in a if x["status"]["compile"] == "PASSED")),
        ("内核检查通过（CHECKED）", sum(1 for x in a if x["status"]["kernel"] == "CHECKED")),
        ("公理封闭（CLOSED）", sum(1 for x in a if x["status"]["assumptions"] == "CLOSED")),
        ("本地机器证据 FRESH", sum(1 for x in a if x["freshness"] == "FRESH")),
        ("有效的实现层证据", sum(1 for e in s["evidence"].values() if e["lifecycle"] == "VALID" and e["type"] in impl_types
                             and any(c in impl_claims and r in ("SUPPORTS", "REFUTES") for c, r in e["relations"].items()))),
        ("有效证据 / 全部证据", f"{sum(1 for e in s['evidence'].values() if e['lifecycle'] == 'VALID')} / {len(s['evidence'])}"),
        ("未解决的可信前提（UNRESOLVED）", sum(1 for x in a for t in x["trust"] if t["disposition"] == "UNRESOLVED")),
        ("未证明假设节点", len(s["assumptions"])),
        ("精化 PROVED / CONDITIONAL / UNKNOWN", "{} / {} / {}".format(*[sum(1 for r in s["refines"].values() if r["status"] == k)
                                                                        for k in ("PROVED", "CONDITIONAL", "UNKNOWN")])),
        ("当前支持的主张（SUPPORTED）", cs["SUPPORTED"]),
        ("主张状态", ", ".join(f"{k} {cs[k]}" for k in E.STATUSES if cs[k])),
        ("校验器错误", sum(len(v) for v in s["errors"].values())),
    ])


# -- AR31, AR34, AR35: global consistency ------------------------------------------------
def consistency(s):
    root = s["root"]
    F = []
    for tool, errs in s["errors"].items():
        for m in errs:
            F.append(finding("FAIL", "G01", tool, m))
    # G02: a status still rests on evidence the evidence registry no longer holds valid
    ci_rec = {str((e.get("machine") or {}).get("job_id")): (eid, e) for eid, e in s["evidence"].items()
              if (e.get("machine") or {}).get("kind") == "ci-run"}
    for aid, a in s["assets"].items():
        for j in a["ci_jobs"]:
            hit = ci_rec.get(str(j))
            if hit and hit[1]["lifecycle"] in ("WITHDRAWN", "EXPIRED", "SUPERSEDED") \
                    and any(a["status"][k] in STRONG[k] for k in ("compile",)):
                F.append(finding("FAIL", "G02", aid, f"compile status {a['status']['compile']} cites CI job {j}, which the evidence registry holds {hit[1]['lifecycle']} ({hit[0]})"))
    for eid, e in s["evidence"].items():
        m = e.get("machine") or {}
        if m.get("kind") == "ar-local" and e["lifecycle"] in ("WITHDRAWN",):
            for aid, a in s["assets"].items():
                if a["status"]["kernel"] == "CHECKED":
                    F.append(finding("FAIL", "G02", aid, f"kernel CHECKED rests on local machine evidence that {eid} records as WITHDRAWN"))
    # G03: a claim of a current guarantee derived from a claim that has lost all support
    for cid, c in s["claims"].items():
        if c["status"] in CLAIM_RANK:
            for p in c["derived_from"]:
                ps = s["claims"].get(p, {}).get("status")
                if ps in ("REFUTED", "UNSUPPORTED", "UNKNOWN"):
                    F.append(finding("FAIL", "G03", cid, f"{c['status']} although its premise {p} is {ps}"))
    # G04: an assumption an asset relies on is refuted
    for aid, a in s["assets"].items():
        for x in a["assumptions"]:
            st = s["assumptions"].get(x, {}).get("claim_status")
            if st in ("REFUTED", "CONTESTED"):
                F.append(finding("REVIEW", "G04", aid, f"relies on {x}, whose claim is {st}: the theorem stands, its application does not"))
    # G05: unresolved trust items and explanations that need review are disclosed
    for aid, a in s["assets"].items():
        for t in a["trust"]:
            if t["disposition"] == "UNRESOLVED":
                F.append(finding("INFO", "G05", t["node"], "unresolved trust item (disclosed)"))
    for w in s["warnings"].get("ar-evidence", []):
        F.append(finding("REVIEW", "G06", w.split(":", 1)[0], w.split(":", 1)[1].strip() if ":" in w else w))
    F += references(s)
    F += declarations(s)
    return F


ID_PATTERNS = [
    (re.compile(r"\b(AR-[A-Z]+-\d{4})\b"), "assets", "registry asset"),
    (re.compile(r"\b(AREV-[A-Z0-9]+(?:-[A-Z0-9]+)*)\b"), "evidence", "evidence record"),
    (re.compile(r"\b(ARCL-[A-Z0-9]+(?:-[A-Z0-9]+)*)\b"), "claims", "claim"),
    (re.compile(r"`(A:[A-Z0-9]+(?:-[A-Z0-9]+)*)`"), "assumptions", "assumption node"),
    (re.compile(r"\b(CONF-\d{2})\b"), "conflicts", "conflict"),
    (re.compile(r"\b(ARCN-[A-Z]+-\d{2})\b"), "conclusions", "conclusion record"),
]
LINK = re.compile(r"\]\(([^)\s#]+)(?:#[^)]*)?\)")
IGNORE_IDS = {"AR-IMPL-0999", "AR-HTTP-9999"}           # used in the docs as examples of a missing id


def references(s):
    """AR34: registry ids and relative links in the AR documents resolve."""
    root, F = s["root"], []
    known = {"assets": set(s["assets"]), "evidence": set(s["evidence"]), "claims": set(s["claims"]),
             "assumptions": set(s["assumptions"]), "conflicts": set(s["conflicts"]), "conclusions": set(s.get("conclusions", []))}
    for doc in DOCS_REF:
        p = os.path.join(root, doc)
        if not os.path.exists(p):
            continue
        text = open(p, encoding="utf-8").read()
        # the audit region of docs/ar-final.md quotes findings, which would cite themselves
        text = re.sub(r"<!-- ar-final:audit -->.*?<!-- /ar-final:audit -->", "", text, flags=re.S)
        for rx, kind, label in ID_PATTERNS:
            for m in sorted(set(rx.findall(text))):
                if m not in known[kind] and m not in IGNORE_IDS:
                    F.append(finding("FAIL", "R01", doc, f"names {label} {m}, which is not registered"))
        for m in sorted(set(LINK.findall(text))):
            if re.match(r"^[a-z]+:", m):
                continue
            here = os.path.join(root, "docs") if doc.startswith("docs/entry/") else os.path.dirname(p)   # fragments are rendered in docs/
            q = os.path.normpath(os.path.join(here, m))
            if not os.path.exists(q):
                F.append(finding("FAIL", "R02", doc, f"link {m} does not resolve"))
    for aid, a in s["assets"].items():
        if not os.path.exists(os.path.join(root, a["file"])):
            F.append(finding("FAIL", "R03", aid, f"source file {a['file']} does not exist"))
    return F


def entry_values(root, s=None):
    """The counts the entry fragments name as {{ar.<key>}} placeholders
    (scripts/entry-docs.py fills them in), computed as D01 computes them."""
    s = s or snapshot(root)
    cs = collections.Counter(x["status"] for x in s["claims"].values())
    return collections.OrderedDict([
        ("ar.evidence", len(s["evidence"])),
        ("ar.claims", len(s["claims"])),
        ("ar.conflicts", len(s["conflicts"])),
        ("ar.unresolved_trust", sum(1 for a in s["assets"].values() for t in a["trust"] if t["disposition"] == "UNRESOLVED")),
        ("ar.supported_claims", cs["SUPPORTED"]),
        ("ar.assets", len(s["assets"])),
    ])


def declarations(s):
    """AR35: numbers the AR documents state, against what the machine computes.
    The entry fragments describe the current state: they must not state these
    numbers by hand at all but name them as placeholders ({{ar.evidence}}
    ...), which scripts/entry-docs.py fills in, so registering evidence never
    means editing a count (FAIL on a hand-written number).  Stage reports
    describe their stage (INFO on a mismatch)."""
    root, F = s["root"], []
    cs = collections.Counter(x["status"] for x in s["claims"].values())
    v = entry_values(root, s)
    checks = [
        ("docs/entry/ar.md", r"(\d+) 条证据、(\d+) 条分层主张", ("ar.evidence", "ar.claims"), "evidence and claims"),
        ("docs/entry/ar.md", r"分层主张（形式化、模型、实现、系统）、(\d+) 条冲突", ("ar.conflicts",), "conflicts"),
        ("docs/entry/ar.md", r"(\d+) 条信任项 UNRESOLVED", ("ar.unresolved_trust",), "unresolved trust items"),
        ("docs/entry/ar.md", r"(\d+) 条主张中只有 (\d+) 条 SUPPORTED", ("ar.claims", "ar.supported_claims"), "supported claims"),
        ("docs/ar-iii.md", r"(\d+) 条证据、(\d+) 条主张、(\d+) 条冲突登记完毕", ("ar.evidence", "ar.claims", "ar.conflicts"), "registry size"),
        ("docs/ar-iii.md", r"SUPPORTED (\d+)、SINGLE_SOURCE (\d+)、NOT_INDEPENDENT (\d+)、CONDITIONAL (\d+)、SCOPE_LIMITED (\d+)、UNKNOWN (\d+)、REFUTED (\d+)、UNSUPPORTED (\d+)",
         lambda: tuple(cs[k] for k in ("SUPPORTED", "SINGLE_SOURCE", "NOT_INDEPENDENT", "CONDITIONAL", "SCOPE_LIMITED", "UNKNOWN", "REFUTED", "UNSUPPORTED")),
         "claim status counts"),
        ("docs/ar-i.md", r"对已登记的 (\d+) 条", ("ar.assets",), "registered assets"),
        ("docs/ar-ii.md", r"对已登记的 (\d+) 条结论", ("ar.assets",), "registered assets"),
    ]
    for doc, rx, want, what in checks:
        p = os.path.join(root, doc)
        if not os.path.exists(p):
            continue
        t = open(p, encoding="utf-8").read()
        exp = tuple(want()) if callable(want) else tuple(v[k] for k in want)
        for m in re.finditer(rx, t):
            got = tuple(int(x) for x in m.groups())
            if doc.startswith("docs/entry/"):
                # the entry fragments state the current state, and only through placeholders
                names = "、".join("{{" + k + "}}" for k in want)
                F.append(finding("FAIL", "D01", doc, f"states {what} by hand"
                                 + (f" {got}, the machine computes {exp}" if got != exp else "")
                                 + f"; write {names} instead (scripts/entry-docs.py fills them in)"))
            elif got != exp:
                # a stage report states the state when its stage closed
                F.append(finding("INFO", "D01", doc, f"states {what} {got}, the machine computes {exp} ('{m.group(0)}')"
                                 ": a stage report records its own stage; check that the text says so"))
    for aid, a in s["assets"].items():
        if a["guarantee_scope"] not in ("ABSTRACT", "HTTP_MODEL", "IMPLEMENTATION_MODEL", "SOURCE_CODE_CONDITIONAL", "UNKNOWN"):
            F.append(finding("FAIL", "D02", aid, f"guarantee scope {a['guarantee_scope']} claims more than a model or conditional code result"))
    return F


# -- AR32, AR33, AR37: impact ------------------------------------------------------------
def changed_files(root, base):
    out = subprocess.run(["git", "-C", root, "diff", "--name-only", f"{base}...HEAD"], capture_output=True, text=True, check=True).stdout
    work = subprocess.run(["git", "-C", root, "diff", "--name-only", "HEAD"], capture_output=True, text=True, check=True).stdout
    return sorted(set(out.split()) | set(work.split()))


def module_of(path, assets):
    """The Rocq module prefix of a changed source file, from the registry's
    own (library, file) pairs."""
    if not path.endswith(".v"):
        return None
    base = os.path.splitext(os.path.basename(path))[0]
    libs = {a["qualified_name"].split(".", 1)[0] for a in assets.values()}
    return [f"{lib}.{base}." for lib in libs]


def impact(head, base_snap, files):
    """AR32-AR33: what the changed files and the changed evidence reach.

    Categories per asset: DIRECT (its own source or statement changed),
    PROOF (a file its proof depends on changed: re-check the proof),
    SEMANTIC (a definition its statement unfolds to, or a semantic record,
    changed: re-evaluate what it means), EVIDENCE (evidence on an
    assumption it relies on changed: re-compute the evidence status),
    UNAFFECTED.  Proof facts are never withdrawn by an evidence change; the
    layers say what has to be redone."""
    files = set(files)
    A = head["assets"]
    res = {"files": sorted(files), "assets": {}, "evidence": {}, "claims": {}, "refines": {}, "plan": []}
    # evidence reached: cited material changed, lifecycle or fingerprint changed
    ev_hit = {}
    for eid, e in head["evidence"].items():
        why = [p for p in e["paths"] if p and any(f == p or f.startswith(p.rstrip("/") + "/") for f in files)]
        if why:
            ev_hit[eid] = f"cited material changed: {', '.join(why)}"
        if not e["fingerprint_ok"]:
            ev_hit[eid] = "cited content no longer matches the fingerprint"
        b = (base_snap or {}).get("evidence", {}).get(eid)
        if b is None and base_snap is not None:
            ev_hit[eid] = "new record"
        elif b and b["lifecycle"] != e["lifecycle"]:
            ev_hit[eid] = f"lifecycle {b['lifecycle']} -> {e['lifecycle']}"
        elif b and b["relations"] != e["relations"]:
            ev_hit[eid] = "relations changed"
        if (e.get("machine") or {}).get("kind") == "ci-run":
            obj = head["ci_objects"].get(str(e["machine"]["job_id"]), [])
            if files & set(obj):
                ev_hit[eid] = "files of the CI job's object changed: " + ", ".join(sorted(files & set(obj)))
    res["evidence"] = ev_hit
    # claims reached through evidence and derivation
    cl_hit = {}
    for cid, c in head["claims"].items():
        r = [e for e in c["evidence"] if e in ev_hit]
        if r:
            cl_hit[cid] = "evidence " + ", ".join(r)
        b = (base_snap or {}).get("claims", {}).get(cid)
        if b and (b["status"], b.get("grade")) != (c["status"], c.get("grade")):
            cl_hit[cid] = (cl_hit.get(cid, "") + "; " if cid in cl_hit else "") + f"status {b['status']} -> {c['status']}"
    changed = True
    while changed:                                  # derivation closure
        changed = False
        for cid, c in head["claims"].items():
            if cid not in cl_hit and any(p in cl_hit for p in c["derived_from"]):
                cl_hit[cid] = "premise " + ", ".join(p for p in c["derived_from"] if p in cl_hit)
                changed = True
    res["claims"] = cl_hit
    assum_hit = {a: c for a, x in head["assumptions"].items() for c in [x.get("claim")] if c in cl_hit}
    sem_changed = any(f in head["semantic_sources"] for f in files) or "registry/graph/semantic.json" in files
    for aid, a in A.items():
        cats, cause = [], []
        if a["file"] in files:
            cats.append("DIRECT")
            cause.append(f"source {a['file']} changed")
        b = (base_snap or {}).get("assets", {}).get(aid)
        if b and b["statement_sha"] != a["statement_sha"]:
            cats.append("DIRECT")
            cause.append("statement changed")
        hit_inputs = sorted(files & set(a["inputs"]) - {a["file"]})
        if hit_inputs:
            cats.append("PROOF")
            cause.append("proof inputs changed: " + ", ".join(hit_inputs[:5]) + (" …" if len(hit_inputs) > 5 else ""))
        mods = [m for f in files for m in (module_of(f, A) or [])]
        hit_defs = sorted({n for n in a["closure"] if any(n.startswith(m) for m in mods)})
        if hit_defs:
            cats.append("SEMANTIC")
            cause.append("statement unfolds to definitions of a changed file: " + ", ".join(hit_defs[:4]) + (" …" if len(hit_defs) > 4 else ""))
        if sem_changed and a["assumptions"]:
            cats.append("SEMANTIC")
            cause.append("semantic layer changed")
        ah = [x for x in a["assumptions"] if x in assum_hit]
        if ah:
            cats.append("EVIDENCE")
            cause.append("evidence on " + ", ".join(f"{x} ({assum_hit[x]}: {cl_hit[assum_hit[x]]})" for x in ah))
        for j in a["ci_jobs"]:
            if files & set(head["ci_objects"].get(str(j), [])):
                cats.append("DIRECT")
                cause.append(f"CI job {j} checked files that changed")
        cats = sorted(set(cats), key=["DIRECT", "PROOF", "SEMANTIC", "EVIDENCE"].index) or ["UNAFFECTED"]
        layers = {
            "proof_fact": "recheck" if {"DIRECT", "PROOF"} & set(cats) else "kept",
            "model_conclusion": "recheck" if {"DIRECT", "PROOF", "SEMANTIC"} & set(cats) else "kept",
            "correspondence": "reverify" if "EVIDENCE" in cats else "kept",
            "history": "kept",
        }
        res["assets"][aid] = {"categories": cats, "cause": cause, "layers": layers}
    for k, r in head["refines"].items():
        b = (base_snap or {}).get("refines", {}).get(k)
        hit = [c for c in r["conditional_on"] if c in assum_hit]
        by = res["assets"].get(r["proved_by"], {}).get("categories", ["UNAFFECTED"])
        if hit or by != ["UNAFFECTED"] or (b and b["status"] != r["status"]):
            res["refines"][k] = {"status": r["status"], "before": b["status"] if b else None,
                                 "implementation_guarantee": "suspended" if r["status"] == "UNKNOWN" or (b and REFINES_RANK.get(r["status"], 0) < REFINES_RANK.get(b["status"], 0))
                                 else ("reverify" if hit or by != ["UNAFFECTED"] else "kept"),
                                 "cause": ([f"evidence on {', '.join(hit)}"] if hit else []) + ([f"{r['proved_by']}: {', '.join(by)}"] if by != ["UNAFFECTED"] else [])}
    res["plan"] = plan(head, res, files)
    return res


def plan(head, imp, files):
    """AR37: the checks a change calls for, from its impact."""
    P = []
    recheck = sorted(a for a, x in imp["assets"].items() if {"DIRECT", "PROOF"} & set(x["categories"]))
    if recheck:
        P.append({"check": "python3 scripts/ar-collect.py --check", "why": "proof facts of " + ", ".join(recheck), "where": "CI audit job"})
    units = set()
    for f in files:
        m = re.match(r"implementations/nginx/(?:proofs|clight|model|difftest)/([^/]+)", f)
        if m:
            units.add(m.group(1))
    for j, obj in head["ci_objects"].items():
        if set(files) & set(obj):
            units.add(f"CI job {j} object")
    for u in sorted(units):
        P.append({"check": f"nginx-unit ({u})", "why": "files of the unit changed", "where": "CI nginx-unit job"})
    for eid, why in sorted(imp["evidence"].items()):
        e = head["evidence"][eid]
        if not e["fingerprint_ok"] or why.startswith("cited"):
            P.append({"check": f"re-read, then python3 scripts/ar-evidence.py pin {eid}", "why": why, "where": "by hand"})
    if imp["claims"] or imp["evidence"]:
        P.append({"check": "python3 scripts/ar-evidence.py check", "why": f"{len(imp['claims'])} claims, {len(imp['evidence'])} evidence records reached", "where": "scripts/pr-check.py records"})
    if any(f.startswith(("registry/", "theories/", "implementations/nginx/bridge", "implementations/nginx/model")) for f in files) or imp["refines"]:
        P.append({"check": "python3 scripts/ar-graph.py check", "why": "registry, sources or refinements changed", "where": "scripts/pr-check.py records"})
    if any(f.startswith("docs/") for f in files):
        P.append({"check": "python3 scripts/entry-docs.py check-pr", "why": "documents changed", "where": "CI entry-docs job"})
    if not P:
        P.append({"check": "none", "why": "no registered asset, claim or evidence is reached", "where": "—"})
    return P


# -- AR36, AR38: comparison and gate -------------------------------------------------------
HOLDING = ("CONDITIONAL", "SUPPORTED", "SINGLE_SOURCE", "NOT_INDEPENDENT")


def ancestors(cid, head):
    """Claims cid is derived from, transitively, in the head tree."""
    out, todo = set(), [cid]
    while todo:
        for p in head["claims"].get(todo.pop(), {}).get("derived_from", []):
            if p not in out:
                out.add(p)
                todo.append(p)
    return out


def discharged(cid, cond, kind, head):
    """AR-F15: the one judgement C10 and C16 share.  A condition that left
    claim cid is discharged only by a VALID discharge record (ar-evidence.py:
    discharge_verdict) on the dependency path it left from: on cid itself for
    a direct condition, on a claim cid is derived from for an inherited one.
    A record of the same condition elsewhere does not count."""
    path = {cid} if kind == "direct" else ancestors(cid, head)
    return [d for d in head.get("discharges", []) if d["condition"] == cond and d["claim"] in path
            and d.get("verdict", "VALID" if d.get("current") else "INVALID") == "VALID"]


def condition_changes(cid, b, c, head):
    """AR-F07: the condition sets of a claim are compared on their own,
    whatever happened to its status and grade.  Direct conditions are the
    claim's own derivation conditions (with those whose discharge is not
    VALID); inherited ones come from its premises.  A condition may leave
    only with a VALID discharge record on its own dependency path
    (discharged()); otherwise the claim's scope grew without a basis: FAIL.
    A new condition narrows the claim honestly: REVIEW.  When the claim no
    longer holds at all (UNKNOWN, UNSUPPORTED, ...) its conditions are gone
    with it, which is no promotion."""
    F = []
    if c["status"] not in HOLDING:
        return F
    for kind in ("direct", "inherited"):
        k = f"{kind}_conditions"
        if k not in b or k not in c:
            continue
        gone, new = sorted(set(b[k]) - set(c[k])), sorted(set(c[k]) - set(b[k]))
        if kind == "inherited":                               # moved from inherited to direct (or back) is no loss
            gone = [x for x in gone if x not in c.get("direct_conditions", [])]
        else:
            gone = [x for x in gone if x not in c.get("inherited_conditions", [])]
        what = "replaced" if gone and new else "removed"
        for x in gone:
            ok = discharged(cid, x, kind, head)
            if ok:
                F.append(finding("INFO", "C16", cid, f"{kind} condition discharged by {ok[0]['by']} (on {ok[0]['claim']}): {x}"))
            else:
                F.append(finding("FAIL", "C16", cid, f"{kind} condition {what} with {c['status']}"
                                 + (f"/{c['grade']}" if c.get("grade") else "") + f" unchanged and no VALID discharge on its dependency path: {x}"
                                 + (f" (now: {'; '.join(new)})" if new else ""),
                                 cause="the claim's scope grew without a basis"))
        for x in new:
            if kind == "direct" and x in b.get("inherited_conditions", []):
                continue
            if kind == "inherited" and x in b.get("direct_conditions", []):
                continue
            F.append(finding("REVIEW", "C17", cid, f"{kind} condition added (a disclosed limitation): {x}"))
    return F


def compare(base, head, imp):
    F = []
    for f in consistency(head):
        F.append(f)
    # assets
    for aid, a in head["assets"].items():
        b = base["assets"].get(aid)
        if b is None:
            F.append(finding("INFO", "C01", aid, "new registered asset"))
            continue
        for k in ("compile", "kernel", "assumptions"):
            if a["status"][k] != b["status"][k]:
                up = a["status"][k] in STRONG[k] and b["status"][k] not in STRONG[k]
                F.append(finding("INFO" if up else "REVIEW", "C02", aid, f"{k} {b['status'][k]} -> {a['status'][k]}",
                                 cause=imp["assets"].get(aid, {}).get("cause")))
        bt = {t["node"]: t for t in b["trust"]}
        at = {t["node"]: t for t in a["trust"]}
        same_stmt = a["statement_sha"] == b["statement_sha"]
        for n, t in bt.items():
            if t["class"] not in CORR_CLASSES and t["form"] not in ("SCOPE", "OBLIGATION"):
                continue
            nt = next((x for x in at.values() if x["text_sha"] == t["text_sha"]), None)
            if nt is None:
                F.append(finding("FAIL" if same_stmt else "REVIEW", "C03", n,
                                 "trust item removed" + (" while the statement is unchanged: a condition was deleted, not discharged" if same_stmt else " (the statement changed)")))
            elif nt["disposition"] != t["disposition"]:
                sev = "REVIEW" if nt["disposition"] in ("UNRESOLVED", "DISCHARGED") else "INFO"
                F.append(finding(sev, "C04", n, f"disposition {t['disposition']} -> {nt['disposition']}"))
        for n, t in at.items():
            if not any(x["text_sha"] == t["text_sha"] for x in bt.values()):
                F.append(finding("REVIEW" if t["disposition"] == "UNRESOLVED" else "INFO", "C05", n,
                                 f"new trust item ({t['class']}/{t['form']}, {t['disposition']})"))
    for aid, a in head["assets"].items():
        b = base["assets"].get(aid)
        if b and b["guarantee_scope"] != a["guarantee_scope"]:
            F.append(finding("REVIEW", "C19", aid, f"guarantee scope {b['guarantee_scope']} -> {a['guarantee_scope']}"))
    for aid in base["assets"]:
        if aid not in head["assets"]:
            F.append(finding("REVIEW", "C06", aid, "asset removed or withdrawn"))
    # refinements: conditional -> unconditional only with a basis
    for k, r in head["refines"].items():
        b = base["refines"].get(k)
        if not b:
            continue
        if REFINES_RANK.get(r["status"], 0) > REFINES_RANK.get(b["status"], 0):
            gone = sorted(set(b["required"]) - set(r["required"]))
            basis = [c for c in gone if head["assumptions"].get(c, {}).get("claim_status") == "SUPPORTED"]
            if gone and len(basis) < len(gone):
                F.append(finding("FAIL", "C07", k, f"{b['status']} -> {r['status']} by dropping {', '.join(c for c in gone if c not in basis)}, with no discharging proof or support"))
            else:
                F.append(finding("INFO", "C07", k, f"{b['status']} -> {r['status']}"))
        elif r["status"] == b["status"]:
            for key, what in (("conditional_on", "recorded condition"), ("required", "required condition")):
                gone, new_ = sorted(set(b[key]) - set(r[key])), sorted(set(r[key]) - set(b[key]))
                bad = [x for x in gone if head["assumptions"].get(x, {}).get("claim_status") != "SUPPORTED"]
                if bad:
                    F.append(finding("FAIL", "C18", k, f"{what}s removed with the status unchanged ({r['status']}): {', '.join(bad)}"
                                     + (f"; replaced by {', '.join(new_)}" if new_ else "") + ", with no discharging proof or support"))
                elif gone:
                    F.append(finding("INFO", "C18", k, f"{what}s discharged: {', '.join(gone)}"))
                if new_:
                    F.append(finding("REVIEW", "C18", k, f"{what}s added (disclosed): {', '.join(new_)}"))
        if r["status"] != b["status"] and REFINES_RANK.get(r["status"], 0) <= REFINES_RANK.get(b["status"], 0):
            F.append(finding("REVIEW", "C08", k, f"{b['status']} -> {r['status']}: the implementation guarantee is suspended until re-verified",
                             cause=imp["refines"].get(k, {}).get("cause")))
    # claims
    for cid, c in head["claims"].items():
        b = base["claims"].get(cid)
        if not b:
            F.append(finding("INFO", "C09", cid, f"new claim ({c['status']})"))
            continue
        promoted = False
        if (b["status"], b.get("grade")) != (c["status"], c.get("grade")):
            r0, r1 = CLAIM_RANK.get(b["status"], 0), CLAIM_RANK.get(c["status"], 0)
            lost = sorted((set(b.get("direct_conditions", b["derivation_conditions"])) - set(c.get("direct_conditions", c["derivation_conditions"])))
                          | (set(b.get("inherited_conditions", [])) - set(c.get("inherited_conditions", []))))
            bad = [x for x in lost if not discharged(cid, x, "direct" if x in b.get("direct_conditions", b["derivation_conditions"]) else "inherited", head)]
            if b["status"] == "CONDITIONAL" and c["status"] in ("SUPPORTED", "SINGLE_SOURCE", "NOT_INDEPENDENT") and lost \
                    and not (set(c["evidence"]) - set(b["evidence"])):
                if bad:
                    F.append(finding("FAIL", "C10", cid, f"CONDITIONAL -> {c['status']} by dropping conditions {', '.join(bad)} with no VALID discharge"))
                else:
                    F.append(finding("INFO", "C10", cid, f"CONDITIONAL -> {c['status']}: every dropped condition is discharged ({', '.join(lost)})"))
                promoted = True
            elif r1 > r0:
                F.append(finding("INFO", "C11", cid, f"{b['status']} -> {c['status']}", cause=imp["claims"].get(cid)))
            else:
                F.append(finding("REVIEW", "C11", cid, f"{b['status']} -> {c['status']}" + ("（主张本身未被反驳）" if c["status"] == "UNSUPPORTED" else ""),
                                 cause=imp["claims"].get(cid)))
        if not promoted:
            F.extend(condition_changes(cid, b, c, head))
        if b.get("versions") is not None and c.get("versions") is not None and b["versions"] != c["versions"]:
            F.append(finding("REVIEW", "C19", cid, f"applicable versions {b['versions']} -> {c['versions']}"))
    # evidence
    for eid, e in head["evidence"].items():
        b = base["evidence"].get(eid)
        if not b:
            F.append(finding("INFO", "C12", eid, f"new evidence ({e['type']}, {e['lifecycle']})"))
        elif b["lifecycle"] != e["lifecycle"]:
            F.append(finding("REVIEW" if b["lifecycle"] == "VALID" else "INFO", "C13", eid, f"lifecycle {b['lifecycle']} -> {e['lifecycle']}",
                             cause="claims " + ", ".join(c for c in e["relations"] if c in imp["claims"]) or None))
    for eid in base["evidence"]:
        if eid not in head["evidence"]:
            F.append(finding("REVIEW", "C14", eid, "evidence record removed (history is kept by changing the lifecycle, not by deleting)"))
    for a in head["assumptions"]:
        if a not in base["assumptions"]:
            F.append(finding("REVIEW", "C15", a, "new unproved assumption (disclosed)"))
    return F


def needs_review(F, imp):
    ids = {f["object"] for f in F if f["severity"] in ("FAIL", "REVIEW")}
    out = set()
    for aid, x in imp["assets"].items():
        if aid in ids or any(n.startswith(aid + "#") for n in ids) or (set(x["categories"]) & {"DIRECT", "PROOF", "EVIDENCE"}):
            out.add(aid)
    return sorted(out)


def worktree(base):
    d = tempfile.mkdtemp(prefix="ar-delta-base-")
    subprocess.run(["git", "-C", ROOT, "worktree", "add", "--detach", "-q", d, base], check=True)
    return d


def drop_worktree(d):
    subprocess.run(["git", "-C", ROOT, "worktree", "remove", "--force", d], capture_output=True)
    shutil.rmtree(d, ignore_errors=True)


def report(base_snap, head, imp, F):
    mb, mh = base_snap["metrics"], head["metrics"]
    rev = needs_review(F, imp)
    mb = collections.OrderedDict(list(mb.items()) + [("需要人工复核的资产", "—")])
    mh = collections.OrderedDict(list(mh.items()) + [("需要人工复核的资产", len(rev))])
    counts = collections.Counter(f["severity"] for f in F)
    gate = "FAIL" if counts["FAIL"] else ("REVIEW" if counts["REVIEW"] else "PASS")
    return {"schema": "ar-delta-report/1", "gate": gate, "counts": dict(counts), "metrics": {"before": mb, "after": mh},
            "findings": F, "impact": imp, "review_assets": rev}


def report_md(r):
    L = [f"## 可信度变化报告（AR-IV）：{r['gate']}", "",
         f"FAIL {r['counts'].get('FAIL', 0)}，REVIEW {r['counts'].get('REVIEW', 0)}，INFO {r['counts'].get('INFO', 0)}。", "",
         "| 指标 | 变更前 | 变更后 |", "|---|---:|---:|"]
    for k, v in r["metrics"]["after"].items():
        L.append(f"| {k} | {r['metrics']['before'].get(k, '—')} | {v} |")
    for sev in SEVERITY:
        fs = [f for f in r["findings"] if f["severity"] == sev and not (sev == "INFO" and f["rule"] == "G05")]
        if fs:
            L += ["", f"### {sev}", ""]
            L += [f"- `{f['rule']}` {f['object']}：{f['message']}" + (f"（原因：{f['cause'] if isinstance(f['cause'], str) else '；'.join(f['cause'])}）" if f.get("cause") else "")
                  for f in fs[:200]]
    imp = r["impact"]
    hit = {a: x for a, x in imp["assets"].items() if x["categories"] != ["UNAFFECTED"]}
    L += ["", "### 受影响的资产", ""]
    if hit:
        L += ["| 资产 | 类别 | 证明事实 | 模型结论 | 实现对应 | 原因 |", "|---|---|---|---|---|---|"]
        L += [f"| {a} | {', '.join(x['categories'])} | {x['layers']['proof_fact']} | {x['layers']['model_conclusion']} | {x['layers']['correspondence']} | {'；'.join(x['cause'])} |"
              for a, x in sorted(hit.items())]
    else:
        L.append("无。")
    if imp["refines"]:
        L += ["", "| 精化 | 变更前 | 变更后 | 实现层保证 | 原因 |", "|---|---|---|---|---|"]
        L += [f"| {k} | {x['before']} | {x['status']} | {x['implementation_guarantee']} | {'；'.join(x['cause'])} |" for k, x in imp["refines"].items()]
    L += ["", "### 需要重新执行的检查", ""] + [f"- {p['check']}（{p['why']}；{p['where']}）" for p in imp["plan"]]
    return "\n".join(L) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["check", "snapshot", "impact", "report"])
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--base")
    ap.add_argument("--json")
    ap.add_argument("--md")
    ap.add_argument("--gate", action="store_true")
    a = ap.parse_args()
    head = snapshot(a.root)
    if a.cmd == "snapshot":
        t = json.dumps(head, ensure_ascii=False, indent=1, default=list)
        open(a.json, "w", encoding="utf-8").write(t) if a.json else print(t)
        return 0
    if a.cmd == "check":
        F = consistency(head)
        for f in F:
            if f["severity"] != "INFO":
                print(f"{f['severity']:<6} {f['rule']} {f['object']}: {f['message']}")
        c = collections.Counter(f["severity"] for f in F)
        print(f"global consistency: FAIL {c['FAIL']}, REVIEW {c['REVIEW']}, INFO {c['INFO']}")
        return 1 if c["FAIL"] else 0
    if not a.base:
        ap.error("--base is required")
    d = worktree(a.base)
    try:
        base = snapshot(d)
    finally:
        drop_worktree(d)
    files = changed_files(a.root, a.base)
    imp = impact(head, base, files)
    if a.cmd == "impact":
        print(json.dumps(imp, ensure_ascii=False, indent=1))
        return 0
    F = compare(base, head, imp)
    r = report(base, head, imp, F)
    if a.json:
        open(a.json, "w", encoding="utf-8").write(json.dumps(r, ensure_ascii=False, indent=1, default=list))
    md = report_md(r)
    if a.md:
        open(a.md, "a", encoding="utf-8").write(md)
    else:
        print(md)
    return 1 if a.gate and r["gate"] == "FAIL" else 0


if __name__ == "__main__":
    sys.exit(main())
