#!/bin/sh
# One Rocq environment (Rocq 9.1.1, VST 2.17, CompCert 3.18: `nix develop .#nginx`)
# for the nginx VST proofs and fv-http's composed security theorem (e2e/, docs/vst-link.md):
#   1. stage the fv-http side: the files e2e/closure.txt lists (FvHttp, FvNgxBridge)
#      and every model/ file (NginxFV, compiled once and shared by everything below).
#      The only change to them: `Abbreviation` (Rocq >= 9.2) is spelled `Notation`
#      (the abbreviation syntax of 9.1); e2e/staged.sha256 is written for the record;
#   2. stage each unit of e2e/units.txt as tools/build-unit.sh does (same files,
#      same sha256 checks, same clightgen), minus its model/ files, under the
#      logical prefix NginxFV.<Tag>, so the units' libraries do not clash and all
#      of them see the one NginxFV.Spec* model;
#   3. compile it in layers, each a rocq makefile project on the load paths of
#      the layers below: md (the model), fv (FvHttp), u/<Tag> (each unit, on md),
#      br (FvNgxBridge, on all of them), then e2e/*.v; then run e2e/Audit.v
#      (Print Assumptions of the end-to-end theorems) and check its axioms
#      against e2e/axioms.txt (tools/check-e2e.py --audit).
# Layer cache (docs/ci.md §3): each layer but e2e/ has a key, the sha256 of the
# toolchain's identity, this script, the keys of the layers it builds on and
# every staged .v file of the layer (clightgen's output included).  With
# E2E_LAYER_CACHE=DIR, a layer whose DIR/<layer>.<key>.tar exists, and whose
# lower layers were all taken from DIR too, is unpacked instead of compiled;
# make then finds it up to date.  Rocq refuses a .vo compiled against other
# versions of its dependencies, and e2e/ and the audit always run.  With
# E2E_LAYER_OUT=DIR, every layer of this build (taken or compiled) is left
# there as <layer>.<key>.tar, before e2e/ is compiled.  _build/e2e/layers.tsv says which were taken.
# usage: tools/build-e2e.sh            (MAKE_JOBS=N for parallel compilation)
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
REPO=$(cd "$ROOT/../.." && pwd)
B=$ROOT/_build/e2e
rm -rf "$B"; mkdir -p "$B/fv" "$B/br" "$B/md" "$B/u" "$B/e2e"
to91() { sed -E 's/^([[:space:]]*)((Local|Global)[[:space:]]+)?Abbreviation[[:space:]]/\1\2Notation /' "$1" > "$2"; }
grep -v '^#' "$ROOT/e2e/closure.txt" | while read -r f; do
  case $f in
    theories/*) to91 "$REPO/$f" "$B/fv/${f#theories/}" ;;
    implementations/nginx/bridge/*) to91 "$REPO/$f" "$B/br/$(basename "$f")" ;;
    *) echo "closure.txt: unexpected $f" >&2; exit 1 ;;
  esac
done
for f in "$ROOT"/model/*.v; do to91 "$f" "$B/md/$(basename "$f")"; done
grep -v '^#' "$ROOT/e2e/units.txt" | while IFS="$(printf '\t')" read -r tag u; do
  D=$B/u/$tag; mkdir -p "$D/th" "$D/c" "$D/scripts"
  awk -F'\t' -v u="$u" '$1 == u && ($2 == "shared" || $2 == "unit" || $2 == "c" || $2 == "extract") { print $2 "\t" $4 "\t" $5 }' "$ROOT/units.tsv" |
  while IFS="$(printf '\t')" read -r role ported sum; do
    case $role in
      shared|unit) dst=th/$(basename "$ported") ;;
      c) dst=c/$(basename "$ported") ;;
      extract) dst=scripts/extract.sh ;;
    esac
    cp "$ROOT/$ported" "$D/$dst"
    got=$(sha256sum "$D/$dst" | cut -d' ' -f1)
    [ "$got" = "$sum" ] || { echo "$u: $ported does not have the sha256 units.tsv records" >&2; exit 1; }
  done
  # the unit's model files must be the shared ones (same sha256 as model/)
  awk -F'\t' -v u="$u" '$1 == u && $2 == "model" { print $4 "\t" $5 }' "$ROOT/units.tsv" |
  while IFS="$(printf '\t')" read -r ported sum; do
    got=$(sha256sum "$ROOT/$ported" | cut -d' ' -f1)
    [ "$got" = "$sum" ] || { echo "$u: $ported differs from units.tsv" >&2; exit 1; }
  done
  (
    cd "$D"
    if [ -e scripts/extract.sh ]; then
      : "${NGINX_SRC:?$u cuts its C from nginx 1.31.10: set NGINX_SRC (tools/nginx-src.sh)}"
      mkdir -p vendor; ln -sfn "$NGINX_SRC" vendor/nginx-1.31.10
      NGX_VERSION=1.31.10 sh scripts/extract.sh
    fi
    case $u in
      ngx_http_proxy_create_request-proof) CLIGHTGEN=clightgen-x86_64-linux ;;
      *) CLIGHTGEN=clightgen ;;
    esac
    for c in c/*.c; do
      [ -e "$c" ] || continue
      m=$(basename "$c" .c)
      [ -e "th/$m.v" ] && continue
      if grep -qw "$m" th/*.v; then $CLIGHTGEN -normalize -o "th/$m.v" "$c"; fi
    done
  )
done
cp "$ROOT"/e2e/*.v "$B/e2e/"
(cd "$B" && find fv br md e2e -name '*.v' | sort | xargs sha256sum) > "$B/staged.sha256"
cd "$B"
ulimit -s 65520 2>/dev/null || true

# ---- layers: keys, and the ones taken from E2E_LAYER_CACHE ----
TAGS=$(ls u)
TCID=$( { rocq --version; readlink -f "$(command -v rocq)"; rocq c -where;
          printf 'COQPATH=%s ROCQPATH=%s\n' "${COQPATH:-}" "${ROCQPATH:-}";
          sha256sum < "$ROOT/tools/build-e2e.sh"; } | sha256sum | cut -d' ' -f1)
mkdir -p .layers
key() { # layer, its directory, the layers below it
  l=$1; d=$2; shift 2
  { echo "e2e-layer-1 $TCID $l"; for x in "$@"; do echo "below $x $(cat ".layers/$x.key")"; done
    find "$d" -maxdepth 1 -name '*.v' | sort | xargs sha256sum; } | sha256sum | cut -d' ' -f1 > ".layers/$l.key"
}
outputs() { find "$1" -maxdepth 1 \( -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.glob' -o -name '.*.aux' \) | sort; }
LAYERS="md fv"
key md md; key fv fv
for t in $TAGS; do key "u.$t" "u/$t/th" md; LAYERS="$LAYERS u.$t"; done
# shellcheck disable=SC2046
key br br md fv $(for t in $TAGS; do echo "u.$t"; done); LAYERS="$LAYERS br"
dir_of() { case $1 in u.*) echo "u/${1#u.}/th" ;; *) echo "$1" ;; esac; }
below_of() { case $1 in md|fv) ;; u.*) echo md ;; br) echo "md fv"; for t in $TAGS; do echo "u.$t"; done ;; esac; }
: > layers.tsv
for l in $LAYERS; do
  k=$(cat ".layers/$l.key"); src=${E2E_LAYER_CACHE:+$E2E_LAYER_CACHE/$l.$k.tar}; ok=yes
  for x in $(below_of "$l"); do [ -e ".layers/$x.taken" ] || ok=no; done
  if [ -n "$src" ] && [ -f "$src" ] && [ $ok = yes ] && tar -xf "$src" -C "$B"; then
    : > ".layers/$l.taken"; printf '%s\t%s\ttaken\n' "$l" "$k" >> layers.tsv
  else
    printf '%s\t%s\tbuilt\n' "$l" "$k" >> layers.tsv
  fi
done
# one timestamp, later than every staged .v, for every unpacked file: make
# sees the taken layers up to date (and rebuilds whatever depends on a newer file)
if ls .layers/*.taken > /dev/null 2>&1; then
  sleep 1; now=$(date +%s)
  for l in $LAYERS; do [ -e ".layers/$l.taken" ] && outputs "$(dir_of "$l")"; done | xargs touch -d "@$now"
fi
echo "e2e layers:"; sed 's/^/  /' layers.tsv

# The model first, then each unit on its own load path (the units' files say
# `From NginxFV Require X` for their own X and for the model), then the
# fv-http side and e2e/ with every path.
mk() { # name, then the _CoqProject lines
  n=$1; shift
  printf '%s\n' "$@" > "_CoqProject.$n"
  rocq makefile -f "_CoqProject.$n" -o "Makefile.$n" > /dev/null 2>&1
  make -f "Makefile.$n" ${MAKE_JOBS:+-j$MAKE_JOBS}
}
mk md "-Q md NginxFV" md/*.v
mk fv "-Q fv FvHttp" fv/*.v
# The units are independent of each other: E2E_PAR of them at a time (each
# .v needs 1.5-2.5 GiB).
UQ=""
for D in u/*; do
  tag=$(basename "$D")
  printf '%s\n' "-Q md NginxFV" "-Q $D/th NginxFV.$tag" $D/th/*.v > "_CoqProject.u.$tag"
  rocq makefile -f "_CoqProject.u.$tag" -o "Makefile.u.$tag" > /dev/null 2>&1
  UQ="$UQ -Q $D/th NginxFV.$tag"
done
ls u | xargs -P "${E2E_PAR:-3}" -I{} sh -c 'make -f Makefile.u.{} ${UNIT_JOBS:+-j$UNIT_JOBS} > u/{}.log 2>&1 || { tail -40 u/{}.log; echo "e2e: unit {} failed" >&2; exit 1; }'
# shellcheck disable=SC2086
mk br "-Q md NginxFV" $UQ "-Q fv FvHttp" "-Q br FvNgxBridge" br/*.v
# before e2e/, so that an error there does not lose the layers
if [ -n "${E2E_LAYER_OUT:-}" ]; then
  mkdir -p "$E2E_LAYER_OUT"
  for l in $LAYERS; do
    k=$(cat ".layers/$l.key")
    if [ -e ".layers/$l.taken" ]; then cp "$E2E_LAYER_CACHE/$l.$k.tar" "$E2E_LAYER_OUT/"
    else outputs "$(dir_of "$l")" | tar -cf "$E2E_LAYER_OUT/$l.$k.tar" -T -; fi
  done
fi
# shellcheck disable=SC2086
mk e2e "-Q md NginxFV" $UQ "-Q fv FvHttp" "-Q br FvNgxBridge" "-Q e2e FvNgxE2E" $(ls e2e/*.v | grep -v Audit.v)
echo "e2e: built $(ls fv/*.vo br/*.vo md/*.vo u/*/th/*.vo e2e/*.vo | wc -l) libraries ($(grep -c 'taken$' layers.tsv) of $(wc -l < layers.tsv) layers taken from the cache)"
# shellcheck disable=SC2086
rocq c -Q md NginxFV $UQ -Q fv FvHttp -Q br FvNgxBridge -Q e2e FvNgxE2E e2e/Audit.v 2>/dev/null > audit.out
cat audit.out
python3 "$ROOT/tools/check-e2e.py" --audit audit.out
