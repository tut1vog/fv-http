#!/usr/bin/env bash
# SD35: premise matrix of the SD branch.  For every Theorem, Lemma and
# Corollary in theories/SD*.v, print the reader, syntax and offset
# contracts that occur in its *checked* type.  The type is the one Rocq
# gives after the sections close: a section hypothesis that a proof does
# not use is not in it, so the matrix lists what the proofs depend on,
# not what the sources declared.  Witness theorems (concrete
# counterexamples) also mention contracts in their conclusions.
set -euo pipefail
cd "$(dirname "$0")/.."
dune build $(for f in theories/SD*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
{
  echo "From FvHttp Require $(for f in theories/SD*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  echo "Set Printing Width 100000."
  for f in theories/SD*.v; do
    m=$(basename "${f%.v}")
    grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" | awk -v m="$m" '{print "Check " m "." $2 "."}'
  done
} > "$tmp/Prem.v"
rocq c -R _build/default/theories FvHttp "$tmp/Prem.v" > "$tmp/out.txt" 2>&1
python3 - "$tmp/out.txt" <<'PY'
import re, sys
toks = ["Exec", "Reach", "RunRec", "faithful_tr", "accept_stable", "StableOn", "MsgFaithful", "MsgStable",
        "HeadFaithful", "WHead", "UWF", "DWF", "InRange", "HeadAgree", "Incr", "Within"]
text = open(sys.argv[1]).read()
entries = re.findall(r'^(\S+)\n\s+: (.*?)(?=^\S|\Z)', text, re.S | re.M)
print("| theorem | " + " | ".join(toks) + " |")
print("| --- |" + " --- |" * len(toks))
rows = 0
for name, ty in entries:
    ty = " ".join(ty.split())
    marks = ["✓" if re.search(r'\b' + t + r'\b', ty) else "" for t in toks]
    if any(marks):
        rows += 1
        print("| `" + name + "` | " + " | ".join(marks) + " |")
print(f"\n{rows} of {len(entries)} SD results mention a contract.", file=sys.stderr)
PY
