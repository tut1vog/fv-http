#!/usr/bin/env python3
"""BQ08: audit of the conclusions that rest on a refuted premise.

BP and BQ prove that the premise [ImplContract.AcceptBound] holds for no
profile on the HAProxy model ([be_hap]) and on the nginx model
([be_ngx lim0]): [BlindCompare.hap_accept_bound_false],
[ngx_accept_bound_false], [Expressiveness.hap_vacuous], [ngx_vacuous].
So [ImplContract.hap_contract] and [ngx_contract] are vacuous on all
inputs.  This script lists every use of those two theorems and of the
premise in theories/ and bridge/theories/, and fails if any file outside
the expected ones uses them: a new use would carry a vacuous conclusion
into another result.

Rocq names a constant in the source text where it is used, unless it is
reached through a hint database or an Ltac definition; the script also
fails on any Hint or Ltac line that mentions one of the names.

Usage: scripts/check-vacuous.py
"""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent
VACUOUS = ["hap_contract", "ngx_contract"]
PREMISE = ["AcceptBound"]
# where the names may appear: the definitions and the theorems that refute them
EXPECTED = {
    "theories/ImplContract.v": "definitions: AcceptBound, backend_contract (kept, conditional), "
                               "accept_bound_obs (kept, refutes the premise), hap_contract, ngx_contract (vacuous)",
    "theories/BlindCompare.v": "BP: hap_accept_bound_false, ngx_accept_bound_false",
    "theories/Expressiveness.v": "BQ: residual_refutes_accept_bound, hap_vacuous, ngx_vacuous",
}
pat = re.compile(r"\b(" + "|".join(VACUOUS + PREMISE) + r")\b")
bad = 0
uses = {}
files = sorted(list((root / "theories").glob("*.v")) + list((root / "bridge" / "theories").glob("*.v")))
for f in files:
    rel = str(f.relative_to(root))
    for n, line in enumerate(f.read_text().splitlines(), 1):
        if pat.search(line):
            uses.setdefault(rel, []).append((n, line.strip()))
            if re.match(r"\s*(#\[.*\]\s*)?(Global\s+|Local\s+|Export\s+)?(Hint|Ltac)\b", line):
                print(f"error: {rel}:{n}: a hint or Ltac mentions a refuted name", file=sys.stderr); bad = 1
for rel, ls in uses.items():
    if rel not in EXPECTED:
        for n, l in ls:
            print(f"error: {rel}:{n}: uses a vacuous theorem or the refuted premise: {l}", file=sys.stderr)
        bad = 1
for rel, why in EXPECTED.items():
    print(f"check-vacuous: {rel}: {len(uses.get(rel, []))} lines ({why})")
if not bad:
    print(f"check-vacuous: {len(files)} files scanned; no other file uses hap_contract, ngx_contract or AcceptBound")
sys.exit(bad)
