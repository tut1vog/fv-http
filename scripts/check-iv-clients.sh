#!/usr/bin/env bash
# IV159: the interfaces of the two implementation semantics can be used
# together, by a file that loads nothing else of this repository
# (docs/iv-iv.md).  implementations/interfaces/*.v are compiled on the core
# builds that implementations/{nginx,haproxy}/tools/build-semantics.sh core
# leave: run those first.  The results must be exactly those of EXPECTED, so
# that none can disappear unnoticed, and all are closed.
set -euo pipefail
EXPECTED='IVBoth.hap_leaves IVBoth.hap_leaves_past IVBoth.hap_settled IVBoth.ngx_leaves IVBoth.ngx_leaves_used IVConsume.body_ahead IVConsume.hap_consumes IVConsume.hap_quiet_consumes IVConsume.hi_star IVConsume.len_ahead IVConsume.ngx_consumes IVConsume.ngx_line09 IVConsume.start_ok IVSettled.accepted_octets IVSettled.accepted_reading IVSettled.after_app IVSettled.answer_obs IVSettled.body_end IVSettled.body_fun IVSettled.field_buf IVSettled.hrun_det IVSettled.hrun_more IVSettled.hstar_hrun IVSettled.kdec_adjust IVSettled.kdec_take IVSettled.kstar_kdec IVSettled.kstep_kdec IVSettled.ngx_settled IVSettled.ngx_settled_models IVSettled.ngx_settled_used IVSettled.pos_buf IVSettled.reading_fun IVSettled.run_buf IVSettled.run_kdec IVSettled.skip_first IVSettled.stands_star IVSettled.stands_step IVSettled.step_shift IVSettled.stream_buf'
cd "$(dirname "$0")/.."
D=$PWD/_build/default
Q=(-Q "$D/common/compcert" compcert.lib -Q "$D/implementations/nginx/model" NginxFV
   -Q "$PWD/implementations/nginx/_build/semantics-core/br" FvNgxBridge
   -Q "$PWD/implementations/haproxy/_build/semantics-core/md" HapFV)
for f in implementations/nginx/_build/semantics-core/br/IVNgxSemObs.vo implementations/haproxy/_build/semantics-core/md/HapFinal.vo; do
  [ -e "$f" ] || { echo "check-iv-clients: $f is missing: run tools/build-semantics.sh core of nginx and HAProxy first" >&2; exit 2; }
done
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
n=0; found=; : > "$tmp/Audit.v"
for f in implementations/interfaces/*.v; do
  m=$(basename "$f" .v); cp "$f" "$tmp/"
  rocq c "${Q[@]}" -Q "$tmp" IVClients "$tmp/$m.v"
  echo "From IVClients Require $m." >> "$tmp/Audit.v"
  for t in $(sed -nE 's/^ *(Theorem|Lemma|Corollary) ([A-Za-z_0-9]+).*/\2/p' "$f"); do echo "Print Assumptions IVClients.$m.$t." >> "$tmp/Audit.v"; n=$((n + 1)); found+="$m.$t"$'\n'; done
done
found=$(printf '%s' "$found" | LC_ALL=C sort | tr '\n' ' ')
[ "$found" = "$EXPECTED " ] || { echo "check-iv-clients: expected $EXPECTED, found $found" >&2; exit 1; }
# No candidate, no reference parser: fv-http is absent, not just unused.
echo 'From FvHttp Require Bytes.' > "$tmp/Absent.v"
if rocq c "${Q[@]}" "$tmp/Absent.v" > "$tmp/absent.log" 2>&1; then echo "check-iv-clients: FvHttp is on the load path" >&2; exit 1; fi
grep -q FvHttp "$tmp/absent.log" || { cat "$tmp/absent.log" >&2; exit 1; }
rocq c "${Q[@]}" -Q "$tmp" IVClients "$tmp/Audit.v" > "$tmp/audit.out"
closed=$(grep -c '^Closed under the global context' "$tmp/audit.out" || true)
[ "$closed" = "$n" ] || { cat "$tmp/audit.out" >&2; echo "check-iv-clients: $n results, $closed closed" >&2; exit 1; }
echo "IV clients: nginx's and HAProxy's semantics loaded together, without fv-http; $n results, all closed"
