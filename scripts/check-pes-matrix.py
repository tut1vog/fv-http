#!/usr/bin/env python3
"""PES70 (docs/pes-v7.md), PES90 (docs/pes-v9.md) PES100 (docs/pes-v10.md) and PES110 (docs/pes-v11.md) and PES-F11-A (docs/pes-v12.md): each contract source
matrix lists each of the 16 fields of ESE2E.E2EContracts exactly once, with
the nine columns, and every Module.name it cites is defined in
theories/Module.v; derivation_kind (PES-F08) is one of DERIVED, DECOMPOSED,
EQUIVALENT, ASSUMED, POLICY.  For PES90, PES100, PES110 and PES-F11-A the stated counts match the rows.
PES-F11-B (docs/pes-v12.md): the ES-FINAL dependency matrix lists the same 16
fields with eight columns, field_kind agrees with PES-F11-A, conclusion_kind is
one of DERIVED, DECOMPOSED, EQUIVALENT, ASSUMED, LEGAL_DOMAIN, POLICY, and the
stated counts match the rows."""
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

def check_counts(path, tag, want):
    doc = (root / path).read_text()
    rows = check(doc, tag)
    kinds = {}
    for l in rows:
        k = [c.strip() for c in l.strip().strip("|").split("|")][4]
        kinds[k] = kinds.get(k, 0) + 1
    if kinds != want:
        sys.exit(f"error: {tag} derivation_kind counts {kinds} != {want}")
    if not all(f"{k} {v} 项" in doc for k, v in want.items()):
        sys.exit(f"error: {tag} stated counts do not match the rows")
    print(f"ok: {path} {tag} matrix: 16 fields, 16 rows, " + ", ".join(f"{k} {v}" for k, v in want.items()))


check_counts("docs/pes-v9.md", "PES90", {"DERIVED": 9, "DECOMPOSED": 2, "EQUIVALENT": 1, "ASSUMED": 3, "POLICY": 1})
check_counts("docs/pes-v10.md", "PES100", {"DERIVED": 11, "DECOMPOSED": 2, "EQUIVALENT": 1, "ASSUMED": 1, "POLICY": 1})
check_counts("docs/pes-v11.md", "PES110", {"DERIVED": 11, "DECOMPOSED": 2, "EQUIVALENT": 1, "ASSUMED": 1, "POLICY": 1})
check_counts("docs/pes-v12.md", "PES-F11-A", {"DERIVED": 11, "DECOMPOSED": 2, "EQUIVALENT": 1, "ASSUMED": 1, "POLICY": 1})

dcols = ["contract_field", "field_kind", "safe_b", "safe_s", "dcount", "conclusion_kind", "restricted_replacement",
         "remaining_assumptions"]


def check_dep(path, tag, ftag, want):
    doc = (root / path).read_text()
    fkind = {re.match(r"\| `(c_[a-z_]+)`", l).group(1): [c.strip() for c in l.strip().strip("|").split("|")][4]
             for l in check(doc, ftag)}
    sec = doc[doc.index(f"## {tag}"):]
    sec = sec[:sec.index("\n## ", 1)]
    head = [c.strip() for c in sec[sec.index("| contract_field"):].split("\n")[0].strip("|").split("|")]
    if head != dcols:
        sys.exit(f"error: {tag} matrix header is {head}")
    rows = [l for l in sec.split("\n") if l.startswith("| `c_")]
    seen = [re.match(r"\| `(c_[a-z_]+)`", l).group(1) for l in rows]
    if sorted(seen) != sorted(fields):
        sys.exit(f"error: {tag} matrix fields {sorted(seen)} != {sorted(fields)}")
    kinds = {}
    for l, f in zip(rows, seen):
        cells = [c.strip() for c in l.strip().strip("|").split("|")]
        if len(cells) != len(dcols):
            sys.exit(f"error: {tag} row has wrong column count: {l[:60]}")
        if cells[1] != fkind[f]:
            sys.exit(f"error: {tag} field_kind of {f} is {cells[1]}, {ftag} says {fkind[f]}")
        if cells[5] not in ("DERIVED", "DECOMPOSED", "EQUIVALENT", "ASSUMED", "LEGAL_DOMAIN", "POLICY"):
            sys.exit(f"error: {tag} conclusion_kind {cells[5]!r} not in the enum")
        kinds[cells[5]] = kinds.get(cells[5], 0) + 1
    if kinds != want:
        sys.exit(f"error: {tag} conclusion_kind counts {kinds} != {want}")
    stated = dict(want, ASSUMED=want.get("ASSUMED", 0))
    if not all(f"{k} {v} 项" in sec for k, v in stated.items()):
        sys.exit(f"error: {tag} stated counts do not match the rows")
    print(f"ok: {path} {tag} dependency matrix: 16 fields, " + ", ".join(f"{k} {v}" for k, v in stated.items()))


check_dep("docs/pes-v12.md", "PES-F11-B", "PES-F11-A", {"DERIVED": 11, "DECOMPOSED": 2, "EQUIVALENT": 1, "LEGAL_DOMAIN": 1, "POLICY": 1})
