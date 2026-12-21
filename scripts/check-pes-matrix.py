#!/usr/bin/env python3
"""PES70: the contract source matrix in docs/pes-v7.md lists each of the
16 fields of ESE2E.E2EContracts exactly once, with the eight columns, and
every Module.name it cites is defined in theories/Module.v; derivation_kind
(PES-F08) is one of DERIVED, DECOMPOSED, EQUIVALENT, ASSUMED, POLICY."""
import re, sys, pathlib

root = pathlib.Path(__file__).resolve().parent.parent
doc = (root / "docs/pes-v7.md").read_text()
src = (root / "theories/ESE2E.v").read_text()
rec = src[src.index("Record E2EContracts"):]
rec = rec[:rec.index("}.")]
fields = re.findall(r"\b(c_[a-z_]+)\s*:", rec)
if len(fields) != 16:
    sys.exit(f"error: expected 16 fields in E2EContracts, found {len(fields)}")

sec = doc[doc.index("## PES70"):]
sec = sec[:sec.index("\n## ", 1)]
cols = ["contract_field", "semantic_owner", "source_profile", "derivation_theorem", "derivation_kind",
        "additional_assumptions", "refinement_preservation", "status", "evidence_level"]
head = [c.strip() for c in sec[sec.index("| contract_field"):].split("\n")[0].strip("|").split("|")]
if head != cols:
    sys.exit(f"error: PES70 matrix header is {head}")
rows = [l for l in sec.split("\n") if l.startswith("| `c_")]
seen = [re.match(r"\| `(c_[a-z_]+)`", l).group(1) for l in rows]
if sorted(seen) != sorted(fields):
    sys.exit(f"error: PES70 matrix fields {sorted(seen)} != {sorted(fields)}")
for l in rows:
    cells = [c.strip() for c in l.strip().strip("|").split("|")]
    if len(cells) != 9:
        sys.exit(f"error: PES70 row has wrong column count: {l[:60]}")
    if cells[4] not in ("DERIVED", "DECOMPOSED", "EQUIVALENT", "ASSUMED", "POLICY"):
        sys.exit(f"error: PES70 derivation_kind {cells[4]!r} not in the enum")

bad = []
for mod, name in set(re.findall(r"`([A-Z][A-Za-z0-9]*)\.([a-z_][A-Za-z0-9_']*)`", sec)):
    f = root / "theories" / f"{mod}.v"
    if not f.exists() or not re.search(rf"\b(Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive|Record)\s+{re.escape(name)}\b", f.read_text()):
        bad.append(f"{mod}.{name}")
if bad:
    sys.exit("error: PES70 matrix cites undefined names: " + ", ".join(sorted(bad)))
print(f"ok: pes-v7 PES70 matrix: 16 fields, {len(rows)} rows")
