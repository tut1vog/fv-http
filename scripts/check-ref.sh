#!/usr/bin/env bash
# REF, the executable reference implementation (ref/README.md):
# - no unfinished proof or axiom in theories/Ref*.v;
# - HF does not rest on REF, so its final baseline stands without it;
# - every entry of HF's final role entry list has a verdict in
#   ref/CONFORMANCE.md, and Rocq knows the declarations cited there and the
#   statement of ref_conforms;
# - ref/check.sh: build and extraction, `rocq check` of REF and all it rests
#   on, Print Assumptions of the main theorems, and the loopback experiments
#   over HTTP/1.1, HTTP/2 and HTTP/3 with the conversions between versions.
# Needs curl, Node.js and the Python packages of ref/quic-requirements.txt
# (QUIC_PYTHON, default _build/ref-quic/bin/python).
set -euo pipefail
cd "$(dirname "$0")/.."

if grep -nE '^[[:space:]]*(Admitted|Abort|Axioms?|Parameters?|Conjectures?)\b|\badmit\.' theories/Ref[A-Z]*.v; then
  echo "error: unfinished proof or axiom in theories/Ref*.v" >&2
  exit 1
fi
if grep -nE '\bRequire\b.*\bRef[A-Z]' theories/HF*.v; then
  echo "error: HF must not rest on REF" >&2
  exit 1
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 scripts/ref-conformance.py --self-test
python3 scripts/ref-conformance.py --rocq "$tmp/CheckRef.v"
ref/check.sh
rocq c -R _build/default/theories FvHttp "$tmp/CheckRef.v" > "$tmp/CheckRef.log"
echo "ok: $(grep -c '^Check ' "$tmp/CheckRef.v") REF declarations checked by Rocq"
