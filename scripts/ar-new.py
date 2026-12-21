#!/usr/bin/env python3
"""Scaffold of a new proof asset registry entry (docs/asset-registry.md).

Prints the JSON of one entry for Module.name: the identity, source pointer,
statement and its mechanical reading are read from the source; everything
that needs evidence or judgement is UNKNOWN (statuses, trust classes,
computability), so nothing unverified enters the registry as a fact.
Review it, classify what you can support, and add it to
registry/assets.json; then run scripts/ar-check.py.

usage: ar-new.py Module.name --id AR-SD-0042 --line SD [--file theories/X.v]
"""
import argparse, glob, json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ar_rocq  # noqa: E402

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))


def locate(mod):
    hits = [os.path.relpath(p, ROOT) for p in
            glob.glob(os.path.join(ROOT, "theories", mod + ".v"))
            + glob.glob(os.path.join(ROOT, "implementations", "nginx", "bridge", mod + ".v"))
            + glob.glob(os.path.join(ROOT, "implementations", "nginx", "model", mod + ".v"))
            + glob.glob(os.path.join(ROOT, "implementations", "nginx", "proofs", "*", mod + ".v"))]
    return hits


def scaffold(name, eid, line, rel=None, as_of=None):
    mod, short = name.split(".", 1)
    if rel is None:
        hits = locate(mod)
        if len(hits) != 1:
            raise SystemExit(f"error: {mod}.v found {len(hits)} times: {hits}; pass --file")
        rel = hits[0]
    d = ar_rocq.find(ROOT, rel, short)
    if isinstance(d, str):
        raise SystemExit("error: " + d)
    lib, staged = ar_rocq.library_of(rel)
    sp = ar_rocq.split_statement(d.statement)
    ctx = [c for _, cs in d.sections for c in cs]
    st = {"text": d.statement, "form": "SOURCE_WITH_SECTION" if ctx else "SOURCE",
          "parse": "MECHANICAL" if sp else "UNKNOWN",
          "binders": sp["binders"] if sp else [], "premises": sp["premises"] if sp else [],
          "conclusion": sp["conclusion"] if sp else d.statement}
    if ctx:
        st["section_context"] = ctx
    src = {"repo": "tut1vog/fv-http", "file": rel, "line": d.line, "library": lib,
           "module_path": ".".join([mod] + d.modules)}
    if staged:
        src["staged"] = True
        src["build"] = "implementations/nginx/tools/build-unit.sh（VST 工具链）"
    unknown = {"status": "UNKNOWN", "evidence": []}
    end = {"Qed": "QED", "Defined": "DEFINED", "BODY": "BODY", "Admitted": "ADMITTED",
           "Abort": "ABORTED", "UNKNOWN": "UNKNOWN"}[d.end]
    return {
        "id": eid, "line": line, "kind": d.kind, "qualified_name": ar_rocq.qualified(rel, d),
        "source": src,
        "version": {"as_of": as_of or "0000000", "statement_sha256": ar_rocq.sha256(d.statement)},
        "statement": st,
        "proof_status": {"source": {"status": end, "evidence": [{"kind": "doc", "path": rel, "note": "scripts/ar_rocq.py 读出的证明结束句"}]},
                         "compile": dict(unknown), "kernel": dict(unknown), "assumptions": dict(unknown)},
        "trust": [{"class": "UNKNOWN", "form": "PREMISE", "premise": i, "text": p} for i, p in enumerate(st["premises"])],
        "computability": {"class": "UNKNOWN", "basis": "未分类", "checks": []},
        "guarantee_scope": "UNKNOWN",
        "evidence_levels": [],
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("--id", required=True)
    ap.add_argument("--line", required=True)
    ap.add_argument("--file")
    a = ap.parse_args()
    reg = os.path.join(ROOT, "registry", "assets.json")
    as_of = json.load(open(reg, encoding="utf-8"))["as_of"] if os.path.exists(reg) else None
    print(json.dumps(scaffold(a.name, a.id, a.line, a.file, as_of), ensure_ascii=False, indent=1))


if __name__ == "__main__":
    main()
