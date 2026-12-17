#!/usr/bin/env bash
# Rerun the independent-source cases of validation/xcheck against the
# extracted model and compare with the recorded results in
# validation/results/xcheck-*.txt.  Any change -- a case that newly
# passes or newly fails -- fails the check, so the recorded results and
# the three documented exceptions (docs/validation.md, fourth round) stay
# what the model actually does.  Needs `dune build` first.
set -euo pipefail
cd "$(dirname "$0")/.."
X=_build/default/validation/xcheck/xcheck.exe
[ -x "$X" ] || { echo "missing $X: run dune build first" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0
for s in h2spec grpc qpack h3msg h3q; do
  python3 "validation/xcheck/${s}_cases.py" "$X" > "$tmp/$s.txt"
  if diff -u "validation/results/xcheck-$s.txt" "$tmp/$s.txt" > "$tmp/$s.diff"; then
    echo "ok: xcheck $s: $(grep -m1 -E "^[0-9]+ cases" "$tmp/$s.txt")"
  else
    echo "xcheck $s differs from validation/results/xcheck-$s.txt:" >&2
    cat "$tmp/$s.diff" >&2
    fail=1
  fi
done
exit $fail
