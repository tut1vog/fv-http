#!/usr/bin/env bash
# I05: the end-to-end assumption audit (docs/assurance-e2e.md).
#
#   scripts/e2e-manifest.txt   the top-level theorems the audit covers
#   docs/e2e-statements.txt    their statements as Rocq prints them
#
# 1. Every manifest theorem is named in docs/assurance-e2e.md.
# 2. Every manifest theorem is closed under the global context.
# 3. The statements Rocq prints now are the committed ones: a premise
#    added to or dropped from a top-level theorem changes the file, so
#    the audit's premise column cannot silently fall out of date.
#
# Run after `dune build theories`.  `--update` rewrites the statements
# file (review the diff: each changed premise needs a row change in the
# audit).
set -euo pipefail
cd "$(dirname "$0")/.."
manifest=scripts/e2e-manifest.txt
stmts=docs/e2e-statements.txt
doc=docs/assurance-e2e.md

fail=0
while read -r t; do
  [ -n "$t" ] || continue
  grep -qF "\`$t\`" "$doc" || { echo "error: $t is not named in $doc" >&2; fail=1; }
done < "$manifest"
[ "$fail" -eq 0 ] || exit 1

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
{
  echo "From FvHttp Require $(cut -d. -f1 "$manifest" | sort -u | tr '\n' ' ')."
  echo "Set Printing Width 100."
  sed 's/^/Check /; s/$/./' "$manifest"
} > "$tmp/S.v"
rocq c -R _build/default/theories FvHttp "$tmp/S.v" > "$tmp/S.out" 2> "$tmp/S.err" || { cat "$tmp/S.err" >&2; exit 1; }

if [ "${1:-}" = "--update" ]; then
  cp "$tmp/S.out" "$stmts"; echo "wrote $stmts"
else
  if ! diff -u "$stmts" "$tmp/S.out" > "$tmp/S.diff"; then
    echo "error: top-level theorem statements changed; update $doc and run $0 --update:" >&2
    cat "$tmp/S.diff" >&2; exit 1
  fi
  echo "ok: $(grep -c . "$manifest") end-to-end statements match $stmts"
fi

{
  echo "From FvHttp Require $(cut -d. -f1 "$manifest" | sort -u | tr '\n' ' ')."
  sed 's/^/Print Assumptions /; s/$/./' "$manifest"
} > "$tmp/A.v"
. scripts/closed-lib.sh
check_dirs+=("$tmp")
check_closed "end-to-end" "$tmp/A.v" -R _build/default/theories FvHttp
finish_checks
