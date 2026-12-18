#!/usr/bin/env python3
"""SD47: verdicts from a coding sheet, and agreement between two sheets.

A coding sheet (docs/review/coding-*.csv) gives, for each published
technique class C1-C16 of docs/smuggling-eval-protocol.md, the attributes
a1-a5.  The effect a3 is a '+'-separated list of variant shapes:

  E_b  downstream ends inside the body       -> control p_clte
  E_0  downstream ends at the end of the head -> control p_cl0
  E_h  downstream ends inside the head        -> control p_split
  L    downstream reads into the next request -> control p_0cl
  H    message ends agree, head ends do not   -> control p_head
  N    the framing does not change            -> control n_pipe
  F    field-level only                       -> undecidable (no control)
  X    a part outside the model (e.g. the response direction)

The verdict of each control is read from the `ctl_*` theorems of
theories/SDControls.v (proved by vm_compute), not restated here.  For a
candidate K and a class: covered (every variant true), partial (some
true), not a violation (every variant false), undecidable (no variant
decidable).

Usage:
  scripts/sd-review.py SHEET                 verdict table of SHEET
  scripts/sd-review.py SHEET OTHER           agreement of OTHER with SHEET
                                             (field by field, Cohen's kappa
                                             on a5 and on the K3 verdict)
"""
import csv, pathlib, re, sys
from collections import Counter

root = pathlib.Path(__file__).resolve().parent.parent
src = (root / "theories" / "SDControls.v").read_text()
VEC = {}
for name, bits in re.findall(r"classify (\w+) = V ((?:(?:true|false) ?){7})", src):
    VEC[name] = [b == "true" for b in bits.split()][:5]
SHAPE = {"E_b": "p_clte", "E_0": "p_cl0", "E_h": "p_split", "L": "p_0cl", "H": "p_head", "N": "n_pipe"}
for s, c in SHAPE.items():
    if c not in VEC:
        sys.exit(f"error: no ctl theorem for {c} in SDControls.v")
CANDS = ["K1", "K2", "K3", "K4", "K5"]


def load(p):
    with open(p, newline="") as f:
        return {r["class"]: r for r in csv.DictReader(f)}


def verdict(a3, k):
    vals = []
    for v in filter(None, a3.split("+")):
        v = v.strip()
        if v in SHAPE:
            vals.append(VEC[SHAPE[v]][k])
        elif v in ("F", "X"):
            vals.append(None)
        else:
            sys.exit(f"error: unknown effect code {v!r}")
    dec = [x for x in vals if x is not None]
    if not dec:
        return "undecidable" if vals else "-"
    if all(dec) and len(dec) == len(vals):
        return "covered"
    if any(dec):
        return "partial"
    return "not a violation" if len(dec) == len(vals) else "none in model"


def table(rows):
    out = ["| class | name | a3 | a5 | " + " | ".join(CANDS) + " |", "| --- | --- | --- | --- |" + " --- |" * 5]
    for c, r in rows.items():
        out.append(f"| {c} | {r['name']} | {r['a3_effect'] or '-'} | {r['a5_literature'] or '-'} | "
                   + " | ".join(verdict(r["a3_effect"], k) for k in range(5)) + " |")
    return "\n".join(out)


def kappa(xs, ys):
    n = len(xs)
    if n == 0:
        return float("nan")
    po = sum(x == y for x, y in zip(xs, ys)) / n
    cx, cy = Counter(xs), Counter(ys)
    pe = sum(cx[l] * cy[l] for l in set(cx) | set(cy)) / (n * n)
    return 1.0 if pe == 1 else (po - pe) / (1 - pe)


a = load(sys.argv[1])
if len(sys.argv) == 2:
    print(table(a))
    sys.exit(0)
b = load(sys.argv[2])
common = [c for c in a if c in b and b[c]["a3_effect"]]
print(f"{len(common)} classes coded in both sheets.\n")
print("| field | agreement |\n| --- | --- |")
for fld in ["a1_hop", "a2_direction", "a3_effect", "a4_cause", "a5_literature"]:
    if fld == "a3_effect":
        same = sum(set(a[c][fld].split("+")) == set(b[c][fld].split("+")) for c in common)
    else:
        same = sum(a[c][fld].strip() == b[c][fld].strip() for c in common)
    print(f"| {fld} | {same}/{len(common)} |")
print(f"\nCohen's kappa, a5: {kappa([a[c]['a5_literature'] for c in common], [b[c]['a5_literature'] for c in common]):.2f}")
v3a = [verdict(a[c]["a3_effect"], 2) for c in common]
v3b = [verdict(b[c]["a3_effect"], 2) for c in common]
print(f"Cohen's kappa, K3 verdict: {kappa(v3a, v3b):.2f}\n")
diff = [c for c, x, y in zip(common, v3a, v3b) if x != y]
print("K3 verdicts that differ: " + (", ".join(f"{c} ({x} / {y})" for c, x, y in zip(common, v3a, v3b) if x != y) or "none"))
