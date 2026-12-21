#!/usr/bin/env python3
"""PES70 (docs/pes-v7.md) and PES90 (docs/pes-v9.md): each contract source
matrix lists each of the 16 fields of ESE2E.E2EContracts exactly once, with
the nine columns, and every Module.name it cites is defined in
theories/Module.v; derivation_kind (PES-F08) is one of DERIVED, DECOMPOSED,
EQUIVALENT, ASSUMED, POLICY.  For PES90 the stated counts match the rows."""
import re, sys, pathlib

root = pathlib.Path(__file__).resolve().parent.parent
src = (root / "theories/ESE2E.v").read_text()
rec = src[src.index("Record E2EContracts"):]
rec = rec[:rec.index("}.")]
fields = re.findall(r"\b(c_[a-z_]+)\s*:", rec)
if len(fields) != 16:
    sys.exit(f"error: expected 16 fields in E2EContracts, found {len(fields)}")

cols = ["contract_field", "semantic_owner", "source_profile", "derivation_theorem", "derivation_kind",
        "additional_assumptions", "refinement_preservation", "status", "evidence_level"]


def check(doc, tag):
    sec = doc[doc.index(f"## {tag}"):]
    sec = sec[:sec.index("\n## ", 1)]
    head = [c.strip() for c in sec[sec.index("| contract_field"):].split("\n")[0].strip("|").split("|")]
    if head != cols:
        sys.exit(f"error: {tag} matrix header is {head}")
    rows = [l for l in sec.split("\n") if l.startswith("| `c_")]
    seen = [re.match(r"\| `(c_[a-z_]+)`", l).group(1) for l in rows]
    if sorted(seen) != sorted(fields):
        sys.exit(f"error: {tag} matrix fields {sorted(seen)} != {sorted(fields)}")
    for l in rows:
        cells = [c.strip() for c in l.strip().strip("|").split("|")]
        if len(cells) != 9:
            sys.exit(f"error: {tag} row has wrong column count: {l[:60]}")
        if cells[4] not in ("DERIVED", "DECOMPOSED", "EQUIVALENT", "ASSUMED", "POLICY"):
            sys.exit(f"error: {tag} derivation_kind {cells[4]!r} not in the enum")

    bad = []
    for mod, name in set(re.findall(r"`([A-Z][A-Za-z0-9]*)\.([a-z_][A-Za-z0-9_']*)`", sec)):
        f = root / "theories" / f"{mod}.v"
        if not f.exists() or not re.search(rf"\b(Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive|Record)\s+{re.escape(name)}\b", f.read_text()):
            bad.append(f"{mod}.{name}")
    if bad:
        sys.exit(f"error: {tag} matrix cites undefined names: " + ", ".join(sorted(bad)))
    return rows


check((root / "docs/pes-v7.md").read_text(), "PES70")
print("ok: pes-v7 PES70 matrix: 16 fields, 16 rows")

doc9 = (root / "docs/pes-v9.md").read_text()
rows = check(doc9, "PES90")
kinds = {}
for l in rows:
    k = [c.strip() for c in l.strip().strip("|").split("|")][4]
    kinds[k] = kinds.get(k, 0) + 1
want = {"DERIVED": 9, "DECOMPOSED": 2, "EQUIVALENT": 1, "ASSUMED": 3, "POLICY": 1}
if kinds != want:
    sys.exit(f"error: PES90 derivation_kind counts {kinds} != {want}")
stated = "DERIVED 9 项" in doc9 and "DECOMPOSED 2 项" in doc9 and "EQUIVALENT 1 项" in doc9 and "ASSUMED 3 项" in doc9 and "POLICY 1 项" in doc9
if not stated:
    sys.exit("error: PES90 stated counts do not match the rows")
print("ok: pes-v9 PES90 matrix: 16 fields, 16 rows, " + ", ".join(f"{k} {v}" for k, v in want.items()))
