#!/usr/bin/env bash
# Fails unless every claimed result is proved without Admitted or extra axioms.
set -euo pipefail
cd "$(dirname "$0")/.."

if grep -nE '\b(Admitted|admit|Axiom|Parameter|Conjecture)\b' theories/*.v; then
  echo "error: unfinished proof or axiom in theories/" >&2
  exit 1
fi

dune build theories
tmp=$(mktemp -d)
cat > "$tmp/Check.v" <<'V'
From FvHttp Require Import Main Prefix Catalogue Ambiguity.
Print Assumptions spec_sound.
Print Assumptions spec_complete.
Print Assumptions spec_prefix_accept.
Print Assumptions spec_prefix_reject.
Print Assumptions view_build.
Print Assumptions build_view.
Print Assumptions allowed_accept_iff.
Print Assumptions req_unique.
Print Assumptions no_rfc_framing_ambiguity.
Print Assumptions allowed_reject_not_complete.
V
log=$(rocq c -R _build/default/theories FvHttp "$tmp/Check.v" 2>&1)
rm -rf "$tmp"
n=$(grep -c 'Closed under the global context' <<<"$log" || true)
if [ "$n" -ne 10 ]; then
  echo "$log" >&2
  echo "error: expected 10 assumption-free theorems, got $n" >&2
  exit 1
fi
echo "ok: 10 main theorems closed under the global context"
