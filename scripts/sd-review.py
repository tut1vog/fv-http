#!/usr/bin/env python3
"""SD47, SD54: verdicts from a coding sheet, and agreement between two sheets.

A coding sheet (docs/review/coding-*.csv) gives, for each published
technique class C1-C16 of docs/smuggling-eval-protocol.md, the attributes
a1-a5.  The effect a3 is a '+'-separated set of variant shapes:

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
true), not a violation (every variant false), none in model (no variant
true, some outside the model), undecidable (no variant decidable).

Normalisation (the same for agreement and for kappa): values are
stripped; a3 and a4 are sets ('+'-separated, order and spaces ignored).
A field left empty in either sheet is missing for that class and is left
out of that field's agreement and kappa; the number compared is printed.
A class listed twice in a sheet is an error.  Cohen's kappa is undefined
when there is nothing to compare or the expected agreement is 1 (both
sheets use one and the same label); it is then reported as undefined.

Usage:
  scripts/sd-review.py SHEET                 verdict table of SHEET
  scripts/sd-review.py SHEET OTHER           agreement of OTHER with SHEET
Tests: scripts/test_sd_review.py.
"""
import csv, pathlib, re, sys
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parent.parent
SHAPE = {"E_b": "p_clte", "E_0": "p_cl0", "E_h": "p_split", "L": "p_0cl", "H": "p_head", "N": "n_pipe"}
CANDS = ["K1", "K2", "K3", "K4", "K5"]
FIELDS = ["a1_hop", "a2_direction", "a3_effect", "a4_cause", "a5_literature"]
SETS = {"a3_effect", "a4_cause"}


class SheetError(Exception):
    pass


def control_vectors(src=None):
    """name -> [K1..K5] read from the ctl_* theorems."""
    if src is None:
        src = (ROOT / "theories" / "SDControls.v").read_text()
    vec = {}
    for name, bits in re.findall(r"classify (\w+) = V ((?:(?:true|false) ?){7})", src):
        vec[name] = [b == "true" for b in bits.split()][:5]
    for c in SHAPE.values():
        if c not in vec:
            raise SheetError(f"no ctl theorem for {c} in SDControls.v")
    return vec


def norm(field, value):
    v = (value or "").strip()
    if field in SETS:
        return "+".join(sorted({x.strip() for x in v.split("+") if x.strip()}))
    return v


def load_rows(rows):
    out = {}
    for r in rows:
        c = (r.get("class") or "").strip()
        if not c:
            raise SheetError("row without a class")
        if c in out:
            raise SheetError(f"class {c} listed twice")
        out[c] = {k: (v or "") for k, v in r.items()}
    return out


def load(path):
    with open(path, newline="") as f:
        return load_rows(csv.DictReader(f))


def verdict(a3, k, vec):
    vals = []
    for v in filter(None, norm("a3_effect", a3).split("+")):
        if v in SHAPE:
            vals.append(vec[SHAPE[v]][k])
        elif v in ("F", "X"):
            vals.append(None)
        else:
            raise SheetError(f"unknown effect code {v!r}")
    if not vals:
        return "-"
    dec = [x for x in vals if x is not None]
    if not dec:
        return "undecidable"
    if all(dec) and len(dec) == len(vals):
        return "covered"
    if any(dec):
        return "partial"
    return "not a violation" if len(dec) == len(vals) else "none in model"


def kappa(xs, ys):
    """Cohen's kappa; None when undefined (no items, or expected agreement 1)."""
    n = len(xs)
    if n == 0 or n != len(ys):
        return None
    po = sum(x == y for x, y in zip(xs, ys)) / n
    cx, cy = Counter(xs), Counter(ys)
    pe = sum(cx[l] * cy[l] for l in set(cx) | set(cy)) / (n * n)
    if pe == 1:
        return None
    return (po - pe) / (1 - pe)


def agreement(a, b, vec):
    """Per-field (agree, compared), a5 kappa and count, K3 kappa and count,
    differing K3 verdicts, classes in one sheet only."""
    common = [c for c in a if c in b]
    only = sorted(set(a) ^ set(b))
    fields = {}
    for f in FIELDS:
        pairs = [(norm(f, a[c].get(f)), norm(f, b[c].get(f))) for c in common]
        pairs = [(x, y) for x, y in pairs if x and y]
        fields[f] = (sum(x == y for x, y in pairs), len(pairs))
    p5 = [(norm("a5_literature", a[c].get("a5_literature")), norm("a5_literature", b[c].get("a5_literature")))
          for c in common]
    p5 = [(x, y) for x, y in p5 if x and y]
    k5 = kappa([x for x, _ in p5], [y for _, y in p5])
    p3 = [(c, verdict(a[c].get("a3_effect"), 2, vec), verdict(b[c].get("a3_effect"), 2, vec)) for c in common]
    p3 = [(c, x, y) for c, x, y in p3 if x != "-" and y != "-"]
    k3 = kappa([x for _, x, _ in p3], [y for _, _, y in p3])
    diff = [(c, x, y) for c, x, y in p3 if x != y]
    return fields, k5, len(p5), k3, len(p3), diff, only


def table(rows, vec):
    out = ["| class | name | a3 | a5 | " + " | ".join(CANDS) + " |", "| --- | --- | --- | --- |" + " --- |" * 5]
    for c, r in rows.items():
        out.append(f"| {c} | {r.get('name', '')} | {norm('a3_effect', r.get('a3_effect')) or '-'} | "
                   f"{norm('a5_literature', r.get('a5_literature')) or '-'} | "
                   + " | ".join(verdict(r.get("a3_effect"), k, vec) for k in range(5)) + " |")
    return "\n".join(out)


def fmt(k):
    return "undefined" if k is None else f"{k:.2f}"


def main(argv):
    vec = control_vectors()
    a = load(argv[1])
    if len(argv) == 2:
        print(table(a, vec))
        return 0
    b = load(argv[2])
    fields, k5, n5, k3, n3, diff, only = agreement(a, b, vec)
    if only:
        print("classes in one sheet only: " + ", ".join(only) + "\n")
    print("| field | agreement |\n| --- | --- |")
    for f in FIELDS:
        s, n = fields[f]
        print(f"| {f} | {s}/{n} |")
    print(f"\nCohen's kappa, a5 ({n5} classes): {fmt(k5)}")
    print(f"Cohen's kappa, K3 verdict ({n3} classes): {fmt(k3)}\n")
    print("K3 verdicts that differ: " + (", ".join(f"{c} ({x} / {y})" for c, x, y in diff) or "none"))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except SheetError as e:
        sys.stderr.write(f"error: {e}\n")
        sys.exit(1)
