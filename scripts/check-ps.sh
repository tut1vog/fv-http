#!/usr/bin/env bash
# PS (protocol security) branch: every Theorem, Lemma and Corollary in
# theories/PS*.v is closed under the global context (no Admitted, no
# axioms).  docs/ps-v1.md.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture)\b' theories/PS*.v; then
  echo "error: unfinished proof or axiom in theories/PS*.v" >&2
  exit 1
fi

dune build $(for f in theories/PS*.v; do echo "./${f%.v}.vo"; done)
# PS-II-F05: the PS-II core definitions and statements are frozen.
python3 scripts/ps-freeze.py --check
# PS-III-F07: the PS-III core definitions and statements are frozen too.
python3 scripts/ps-freeze.py --set iii --check
# PS-IV-FINAL-10: and the PS-IV core definitions and statements.
python3 scripts/ps-freeze.py --set iv --check
tmp=$(mktemp -d)
{
  echo "From FvHttp Require $(for f in theories/PS*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in theories/PS*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckPS.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckPS.v")
[ "$n" -ge 20 ] || { echo "error: only $n PS results found" >&2; exit 1; }
# PS-F04: every count a report states next to a ps-count marker matches the
# same declaration rule as above.
count_decls() { local t=0 f; for f in "$@"; do t=$((t + $(grep -cE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "theories/$f.v" || true))); done; echo "$t"; }
markers=0
while IFS= read -r m; do
  doc=${m%%:*}; body=$(sed -E 's/.*ps-count: (.*) = ([0-9]+) -->.*/\1|\2/' <<<"$m")
  files=${body%|*}; want=${body#*|}
  got=$(count_decls $files)
  [ "$got" = "$want" ] || { echo "error: $doc: ps-count for $files says $want, found $got" >&2; exit 1; }
  markers=$((markers + 1))
done < <(grep -oHE '<!-- ps-count: [A-Za-z0-9 ]+ = [0-9]+ -->' docs/ps-v*.md docs/ps-ii.md docs/ps-iii.md docs/ps-iv.md docs/ps-final.md)
[ "$markers" -ge 1 ] || { echo "error: no ps-count markers in docs/ps-*.md" >&2; exit 1; }
total=$(count_decls $(for f in theories/PS*.v; do basename "${f%.v}"; done))
grep -qE "<!-- ps-count: [A-Za-z0-9 ]+ = $total -->" docs/ps-v*.md docs/ps-ii.md docs/ps-iii.md docs/ps-iv.md docs/ps-final.md ||
  { echo "error: no ps-count marker states the current total $total" >&2; exit 1; }
echo "ps-count: $markers markers match, current total $total"
# PS-FINAL-10: the PS branch is closed.  The file list of the ps-count
# marker in docs/ps-final.md is the whole branch; a new theories/PS*.v file
# fails here until a new branch documents the reopening.
closed=$(grep -oE '<!-- ps-count: [A-Za-z0-9 ]+ = [0-9]+ -->' docs/ps-final.md |
  sed -E 's/.*ps-count: (.*) = [0-9]+ -->.*/\1/' | tr ' ' '\n' | sed '/^$/d' | sort)
present=$(for f in theories/PS*.v; do basename "${f%.v}"; done | sort)
[ -n "$closed" ] && [ "$closed" = "$present" ] ||
  { echo "error: theories/PS*.v differs from the closed PS file list in docs/ps-final.md" >&2; exit 1; }
echo "ps-final: PS branch closed with $(wc -l <<<"$present") files"
check_closed "protocol-security" "$tmp/CheckPS.v" -R _build/default/theories FvHttp
finish_checks
