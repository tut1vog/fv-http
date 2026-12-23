#!/usr/bin/env bash
# TD-Σ v0.5 (TDS72): IV's interfaces used by the candidate in one kernel.
# implementations/td-sigma/*.v load IV's interfaces (implementations/interfaces/)
# and fv-http's theories together; IV's files themselves load nothing of fv-http
# (scripts/check-iv-clients.sh).  Run first, inside nix develop:
#   dune build theories/TSET.vo
#   implementations/nginx/tools/build-semantics.sh core
#   implementations/haproxy/tools/build-semantics.sh core
# Every Theorem of implementations/td-sigma/*.v must be closed.
set -euo pipefail
cd "$(dirname "$0")/.."
D=$PWD/_build/default
for f in "$D/theories/TSET.vo" implementations/nginx/_build/semantics-core/br/IVNgxSemObs.vo implementations/haproxy/_build/semantics-core/md/HapFinal.vo; do
  [ -e "$f" ] || { echo "check-td-sigma-iv: $f is missing: build it first (see the head of this script)" >&2; exit 2; }
done
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/iv" "$tmp/td"
Q=(-Q "$D/common/compcert" compcert.lib -Q "$D/implementations/nginx/model" NginxFV
   -Q "$PWD/implementations/nginx/_build/semantics-core/br" FvNgxBridge
   -Q "$PWD/implementations/haproxy/_build/semantics-core/md" HapFV
   -Q "$tmp/iv" IVClients -R "$D/theories" FvHttp -Q "$tmp/td" TDIV)
for m in IVBoth IVConsume IVSettled; do cp "implementations/interfaces/$m.v" "$tmp/iv/"; rocq c "${Q[@]}" "$tmp/iv/$m.v"; done
n=0; : > "$tmp/Audit.v"
for f in implementations/td-sigma/*.v; do
  m=$(basename "$f" .v); cp "$f" "$tmp/td/"; rocq c "${Q[@]}" "$tmp/td/$m.v"
  echo "From TDIV Require $m." >> "$tmp/Audit.v"
  for t in $(sed -nE 's/^ *(Theorem|Lemma|Corollary) ([A-Za-z_0-9]+).*/\2/p' "$f"); do echo "Print Assumptions TDIV.$m.$t." >> "$tmp/Audit.v"; n=$((n + 1)); done
done
rocq c "${Q[@]}" "$tmp/Audit.v" > "$tmp/audit.out"
closed=$(grep -c '^Closed under the global context' "$tmp/audit.out" || true)
[ "$closed" = "$n" ] || { cat "$tmp/audit.out" >&2; echo "check-td-sigma-iv: $n results, $closed closed" >&2; exit 1; }
echo "TD-Σ with IV: $n results in one kernel with IV's interfaces, all closed"
