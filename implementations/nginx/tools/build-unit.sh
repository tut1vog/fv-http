#!/bin/sh
# Build one ported nginx proof unit (implementations/nginx/units.tsv) the way
# fv-nginx's results/<unit>/scripts/check.sh did, from fv-http's files only:
#   1. stage _build/<unit>/theories/ with the unit's files (model/, proofs/_shared/,
#      proofs/<unit>/), each with the sha256 units.tsv records (checked here);
#   2. stage c/ (clight/<unit>/); a unit with extract.sh cuts its C verbatim from
#      the nginx 1.31.10 source tree in $NGINX_SRC (tools/nginx-src.sh);
#   3. generate theories/X.v from c/X.c with clightgen for every module X the
#      theories name (the Clight AST is generated, as in fv-nginx);
#   4. compile every .v, then audit the statements of result.json (tools/audit.py);
#   a unit whose inputs are unchanged since its last passing build is reused (below).
# Toolchain: `nix develop .#nginx` (Rocq 9.1.1, VST 2.17, CompCert 3.18 arm64-macosx).
# usage: tools/build-unit.sh UNIT
set -eu
U=$1
ROOT=$(cd "$(dirname "$0")/.." && pwd)
B=$ROOT/_build/$U
# Reuse (CI caches _build/): the stamp is the unit's units.tsv rows (every
# file it stages, with its sha256), the toolchain lock, the pinned nginx
# source, this script and the audit tool.  A unit whose stamp equals the one
# its last passing build recorded is not rebuilt: its audit line is printed
# again.  FV_NO_REUSE=1 (pushes to main) rebuilds every unit from scratch.
STAMP=$({ awk -F'\t' -v u="$U" '$1 == u' "$ROOT/units.tsv"
          cat "$ROOT/../../flake.lock" "$ROOT/tools/nginx-src.sha256" "$ROOT/tools/build-unit.sh" "$ROOT/tools/audit.py"
        } | sha256sum | cut -d' ' -f1)
if [ -z "${FV_NO_REUSE:-}" ] && [ -f "$B/.stamp" ] && [ "$(cat "$B/.stamp")" = "$STAMP" ] && [ -f "$B/audit.line" ]; then
  echo "$U: inputs unchanged since its last passing build (stamp $STAMP), audit reused"
  cat "$B/audit.line"
  exit 0
fi
rm -rf "$B"; mkdir -p "$B/theories" "$B/c" "$B/scripts"
awk -F'\t' -v u="$U" '$1 == u && $2 != "not-ported" && $2 != "replaced" && $2 != "difftest" { print $2 "\t" $3 "\t" $4 "\t" $5 }' "$ROOT/units.tsv" |
while IFS="$(printf '\t')" read -r role orig ported sum; do
  case $role in
    model|shared|unit) dst=theories/$(basename "$ported") ;;
    c) dst=c/$(basename "$ported") ;;
    extract) dst=scripts/extract.sh ;;
    meta) dst=result.json ;;
    *) echo "unknown role $role" >&2; exit 1 ;;
  esac
  cp "$ROOT/$ported" "$B/$dst"
  got=$(sha256sum "$B/$dst" | cut -d' ' -f1)
  [ "$got" = "$sum" ] || { echo "$U: $ported does not have the sha256 units.tsv records" >&2; exit 1; }
done
cd "$B"
if [ -e scripts/extract.sh ]; then
  : "${NGINX_SRC:?$U cuts its C from nginx 1.31.10: set NGINX_SRC (tools/nginx-src.sh)}"
  mkdir -p vendor; ln -sfn "$NGINX_SRC" vendor/nginx-1.31.10
  NGX_VERSION=1.31.10 sh scripts/extract.sh
fi
# clightgen target per unit, as each result.json records it
case $U in
  ngx_http_proxy_create_request-proof) CLIGHTGEN=clightgen-x86_64-linux ;;
  *) CLIGHTGEN=clightgen ;;
esac
for c in c/*.c; do
  [ -e "$c" ] || continue
  m=$(basename "$c" .c)
  [ -e "theories/$m.v" ] && continue
  if grep -qw "$m" theories/*.v; then $CLIGHTGEN -normalize -o "theories/$m.v" "$c"; fi
done
{ echo "-Q theories NginxFV"; ls theories/*.v; } > _CoqProject.check
rocq makefile -f _CoqProject.check -o Makefile.check
ulimit -s 65520 2>/dev/null || true
make -f Makefile.check ${MAKE_JOBS:+-j$MAKE_JOBS}
python3 "$ROOT/tools/audit.py" "$B" > "$B/audit.line" || { cat "$B/audit.line"; exit 1; }
cat "$B/audit.line"
echo "$STAMP" > "$B/.stamp"
