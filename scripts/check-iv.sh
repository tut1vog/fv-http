#!/usr/bin/env bash
# IV (implementation verification) line, docs/iv-v1.md to docs/iv-v8.md and docs/iv-hap-v1.md: every
# Theorem, Lemma and Corollary in theories/IV*.v, implementations/nginx/bridge/IV*.v,
# implementations/haproxy/model/ and implementations/haproxy/bridge/ is
# closed under the global context (no Admitted, no axioms).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh

# IV11: the assignments behind the keep-alive decision (against the source when NGINX_SRC is set).
python3 scripts/check-keepalive-writes.py
# IV22, IV26: the table of header handlers, in the model, the .tsv and (with NGINX_SRC) the source.
python3 scripts/check-headers-in-table.py
# IV-F03: the interface shared by the dune build and the one-kernel build.
python3 scripts/check-cross-build.py
# IV45, IV55, IV56: the C copies of three header handlers.
python3 scripts/check-host-copy.py
# IV-F14, IV79, IV93, IV99: the implementation layers of nginx and HAProxy load no candidate, and build without one.
python3 scripts/check-iv-layers.py
MAKE_JOBS=2 implementations/nginx/tools/build-semantics.sh core
implementations/haproxy/tools/build-semantics.sh core
# IV159: both can be loaded by one file that loads nothing else.
scripts/check-iv-clients.sh

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' theories/IV*.v implementations/nginx/bridge/IV*.v implementations/haproxy/model/*.v implementations/haproxy/bridge/*.v implementations/interfaces/*.v \
    implementations/nginx/model/SpecUpstream.v; then
  echo "error: unfinished proof or axiom in the IV files" >&2
  exit 1
fi

# prints_of FILE.v...  one Print Assumptions line per result.
prints_of() {
  local f m
  for f in "$@"; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
}
mods() { local f; for f in "$@"; do basename "${f%.v}"; done | tr '\n' ' '; }

dune build $(for f in theories/IV*.v implementations/nginx/bridge/IV*.v implementations/haproxy/bridge/*.v implementations/nginx/model/SpecUpstream.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{ echo "From FvHttp Require $(mods theories/IV*.v)."; prints_of theories/IV*.v; } > "$tmp/CheckIV.v"
{ echo "From FvNgxBridge Require $(mods implementations/nginx/bridge/IV*.v)."; prints_of implementations/nginx/bridge/IV*.v; } > "$tmp/CheckIVBridge.v"
{ echo "From FvHapBridge Require $(mods implementations/haproxy/bridge/*.v)."; prints_of implementations/haproxy/bridge/*.v; } > "$tmp/CheckIVHap.v"
{ echo "From NginxFV Require SpecUpstream."; prints_of implementations/nginx/model/SpecUpstream.v; } > "$tmp/CheckIVUp.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIV.v"); nb=$(grep -c '^Print Assumptions' "$tmp/CheckIVBridge.v")
[ "$n" -ge 15 ] && [ "$nb" -ge 40 ] || { echo "error: only $n + $nb IV results found" >&2; exit 1; }
check_closed "implementation verification" "$tmp/CheckIV.v" -R _build/default/theories FvHttp
# The bridge loads both staged connection models (as PCFinal does): checked alone.
CHECK_ALONE=1 check_closed "implementation verification bridge" "$tmp/CheckIVBridge.v" -R _build/default/theories FvHttp -R _build/default/implementations/nginx/model NginxFV \
  -R _build/default/common/compcert compcert.lib -R _build/default/implementations/nginx/bridge FvNgxBridge
check_closed "implementation verification, HAProxy adapter" "$tmp/CheckIVHap.v" -R _build/default/theories FvHttp \
  -R _build/default/implementations/haproxy/model HapFV -R _build/default/implementations/haproxy/bridge FvHapBridge
# IV171-IV177: nginx's writer; fv-http is not on this load path, so nothing of it can be used.
check_closed "implementation verification, nginx's writer" "$tmp/CheckIVUp.v" -R _build/default/implementations/nginx/model NginxFV
finish_checks
