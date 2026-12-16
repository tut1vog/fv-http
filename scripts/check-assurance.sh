#!/usr/bin/env bash
# Print Assumptions for every security claim listed in docs/assurance.md:
# the pair theorems (request and response direction), the agreement
# theorems, the WAF no-bypass theorems and the composition framework
# (Refine.v, ProfileSets.v).  Fails if any of them depends on an axiom or
# on an Admitted proof.  Run after `dune build theories`.
set -euo pipefail
cd "$(dirname "$0")/.."
pat='^(Theorem|Corollary) ((r?pair|trans_pair|waf_no_bypass|msn_no_bypass|msa_no_bypass|coraza_no_bypass)[A-Za-z_0-9]*|(ngx|hap|node|pg)_req_agree[a-z_]*|(ngx|pg|curl|node)_resp_agree|curl_exchange_agree|node_exchange_agree|compose[a-z_]*|nosmuggle_[a-z_]*|gamma_[a-z_]*|under_approx_front_unsound|allowed_accept_req_iff|rfc_req_top|raw_not_rfc_req|real_req_rfc|real_accept_allowed|(hap|node)_one_profile_all_inputs)\b'
tmp=$(mktemp -d)
out="$tmp/Check.v"
: > "$out"
n=0
for f in theories/*.v; do
  mod=$(basename "$f" .v)
  names=$(grep -oE "$pat" "$f" | awk '{print $2}' | sort -u || true)
  [ -z "$names" ] && continue
  echo "From FvHttp Require $mod." >> "$out"
  for t in $names; do
    echo "Print Assumptions $mod.$t." >> "$out"
    n=$((n+1))
  done
done
log="$tmp/check.log"
rocq compile -R _build/default/theories FvHttp "$out" > "$log" 2>&1 || { cat "$log"; exit 1; }
closed=$(grep -c "Closed under the global context" "$log" || true)
echo "$n theorems checked, $closed closed under the global context"
if [ "$closed" != "$n" ]; then
  grep -v "Closed under the global context" "$log" | head -50
  exit 1
fi
