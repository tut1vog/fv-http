#!/usr/bin/env python3
"""Check docs/pes-f001-review.md (PES-R07): every F001 item carries the
required fields with allowed values, and every qualified Rocq name the
report cites (Module.name, Module a file in theories/) is defined there."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOC = ROOT / "docs" / "pes-f001-review.md"
FIELDS = ["id", "claim", "claim_level", "baseline_commit", "current_commit", "definitions", "theorems",
          "proved_conclusions", "required_assumptions", "undischarged_obligations", "evidence_source",
          "evidence_level", "baseline_verdict", "current_verdict", "affects_frozen_theory", "recommended_action"]
VERDICTS = {"COVERED", "CONDITIONAL", "OUT_OF_SCOPE", "EVIDENCE_GAP", "DEFINITION_ERROR", "UNKNOWN"}
LEVELS = {"A1", "A2", "A3", "A4", "A5", "A6"}
ITEMS = {"F001-G1", "F001-G2", "F001-G3", "F001-G4"}

errors = []
text = DOC.read_text(encoding="utf-8")
blocks = re.findall(r"```yaml\n(.*?)```", text, re.S)
seen = set()
for b in blocks:
    kv = {}
    for line in b.splitlines():
        m = re.match(r"([a-z_]+):\s*(.*)$", line)
        if m:
            kv[m.group(1)] = m.group(2).strip()
    if [k for k in kv] != FIELDS:
        errors.append(f"{kv.get('id', '?')}: fields {list(kv)} differ from the required list")
    seen.add(kv.get("id"))
    for f in ("baseline_verdict", "current_verdict"):
        if kv.get(f) not in VERDICTS:
            errors.append(f"{kv.get('id')}: {f} = {kv.get(f)!r} is not an allowed verdict")
    lv = set(re.split(r"[、,\s]+", kv.get("claim_level", ""))) - {""}
    if not lv or not lv <= LEVELS:
        errors.append(f"{kv.get('id')}: claim_level {kv.get('claim_level')!r}")
    if kv.get("baseline_commit") != "6a12ac2":
        errors.append(f"{kv.get('id')}: baseline_commit must be 6a12ac2")
if seen != ITEMS:
    errors.append(f"items {sorted(x for x in seen if x)} != {sorted(ITEMS)}")

mods = {p.stem: p.read_text(encoding="utf-8") for p in (ROOT / "theories").glob("*.v")}
names = set(re.findall(r"`([A-Z][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_']*)`", text))
for b in blocks:
    for m in re.finditer(r"\b([A-Z][A-Za-z0-9_]*)\.([A-Za-z_][A-Za-z0-9_']*)", b):
        names.add((m.group(1), m.group(2)))
checked = 0
for mod, name in sorted(names):
    if mod not in mods or name in ("v", "md"):
        continue
    checked += 1
    pat = r"(?:Theorem|Lemma|Corollary|Definition|Fixpoint|Inductive|Record|Abbreviation|Notation|Let|Example)\s+" + re.escape(name) + r"\b|\|\s*" + re.escape(name) + r"\b|\b" + re.escape(name) + r"\s*:"
    if not re.search(pat, mods[mod]):
        errors.append(f"{mod}.{name}: not defined in theories/{mod}.v")

for e in errors:
    print("error:", e, file=sys.stderr)
if errors:
    sys.exit(1)
print(f"ok: pes-f001-review: {len(seen)} F001 items, {checked} qualified names defined")
