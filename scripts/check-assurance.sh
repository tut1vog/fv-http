#!/usr/bin/env bash
# Checks the theorems behind docs/assurance.md against a fixed manifest.
#
#   scripts/assurance-manifest.txt  one "Module.theorem" per line, sorted
#
# 1. Every manifest entry exists and is closed under the global context
#    (Print Assumptions): no axiom, no Admitted.
# 2. The manifest has exactly the expected number of entries (EXPECTED
#    below), so a deleted line shows up as a count change in review.
# 3. The theorems the name pattern finds in theories/*.v are exactly the
#    manifest: a renamed or deleted theorem fails step 1, and a new claim
#    that matches the pattern but is not in the manifest fails here.
#
# Run after `dune build theories`.  `--update` rewrites the manifest from
# the pattern (then update EXPECTED by hand, in the same commit).
set -euo pipefail
cd "$(dirname "$0")/.."
EXPECTED=245
manifest=scripts/assurance-manifest.txt
pat='^(Theorem|Corollary) ((r?pair|trans_pair|waf_no_bypass|msn_no_bypass|msa_no_bypass|coraza_no_bypass)[A-Za-z_0-9]*|(ngx|hap|node|pg)_req_agree[a-z_]*|(ngx|pg|curl|node)_resp_agree|curl_exchange_agree|node_exchange_agree|compose[a-z_]*|nosmuggle_[a-z_]*|gamma_[a-z_]*|under_approx_front_unsound|allowed_accept_req_iff|rfc_req_top|raw_not_rfc_req|real_req_rfc|real_accept_allowed|(hap|node)_one_profile_all_inputs|live_[a-z_]*|[a-z]+_front_w0|[a-z]+_be_accepts|tomcat_be_live|ngx_hap_chain_nonvacuous|tunnel_not_stored|range_416_[a-z_]*)\b'

found=$(for f in theories/*.v; do
  mod=$(basename "$f" .v)
  { grep -oE "$pat" "$f" || true; } | awk -v m="$mod" '{print m "." $2}'
done | sort -u)

if [ "${1:-}" = "--update" ]; then
  printf '%s\n' "$found" > "$manifest"
  echo "wrote $(wc -l < "$manifest") entries to $manifest; set EXPECTED to match"
  exit 0
fi

n=$(grep -c . "$manifest")
if [ "$n" != "$EXPECTED" ]; then
  echo "error: $manifest has $n entries, expected $EXPECTED" >&2; exit 1
fi
if ! diff <(sort -u "$manifest") <(printf '%s\n' "$found") > /tmp/assurance-diff.txt; then
  echo "error: theorems matching the pattern differ from the manifest (< manifest only, > found only):" >&2
  cat /tmp/assurance-diff.txt >&2; exit 1
fi

tmp=$(mktemp -d)
out="$tmp/Check.v"
cut -d. -f1 "$manifest" | sort -u | sed 's/^/From FvHttp Require /; s/$/./' > "$out"
sed 's/^/Print Assumptions /; s/$/./' "$manifest" >> "$out"
log="$tmp/check.log"
rocq compile -R _build/default/theories FvHttp "$out" > "$log" 2>&1 || { cat "$log"; exit 1; }
closed=$(grep -c "Closed under the global context" "$log" || true)
echo "$n manifest theorems, $closed closed under the global context"
if [ "$closed" != "$n" ]; then
  grep -v "Closed under the global context" "$log" | head -50
  exit 1
fi
