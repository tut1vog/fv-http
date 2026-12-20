#!/usr/bin/env bash
# Build one VST target (scripts/vst/vstplan.py list) from scratch and put its
# result in OUTDIR/<slug>/: status (one line: target, pass|fail, seconds, the
# last line of the log; for an nginx unit the line tools/check-audit.py reads),
# log, audit.out when the target has one, timing.tsv (seconds per .v file).
# Run inside the target's toolchain: nix develop .#nginx (nginx/*, e2e/nginx)
# / .#haproxy / .#vst.
# usage: scripts/vst/build-target.sh TARGET OUTDIR
set -uo pipefail
T=$1
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
O=$2/${T//\//--}
rm -rf "$O"; mkdir -p "$O"; O=$(cd "$O" && pwd)
J=${MAKE_JOBS:-$(nproc)}
export TIMECMD="$ROOT/scripts/vst/time.sh" FV_TIMING_LOG="$O/timing.tsv"
: > "$FV_TIMING_LOG"
start=$(date +%s)
case $T in
  nginx/*)
    U=${T#nginx/}
    # never the local reuse of tools/build-unit.sh: every unit built here is built
    FV_NO_REUSE=1 MAKE_JOBS=$J make -C "$ROOT/implementations/nginx" --no-print-directory "$U"
    rc=$?
    B=$ROOT/implementations/nginx/_build
    cp "$B/logs/$U.log" "$O/log" 2>/dev/null || : > "$O/log"
    [ -f "$B/$U/audit.out" ] && cp "$B/$U/audit.out" "$O/"
    cp "$B/$U"/c/*_extract.c "$O/" 2>/dev/null
    if [ -f "$B/logs/$U.status" ]; then cp "$B/logs/$U.status" "$O/status"
    else printf '%s\tfail\t%ss\tno status\n' "$U" "$(( $(date +%s) - start ))" > "$O/status"; fi
    [ $rc = 0 ] || sed -i "s/^\([^\t]*\)\tpass\t/\1\tfail\t/" "$O/status"
    ;;
  haproxy/main|haproxy/h1|curl/main)
    case $T in
      haproxy/main) D=implementations/haproxy ;;
      haproxy/h1) D=implementations/haproxy/h1 ;;
      curl/main) D=implementations/curl ;;
    esac
    make -C "$ROOT/$D" -j"$J" 2>&1 | tee "$O/log"
    rc=${PIPESTATUS[0]}
    st=pass; [ "$rc" = 0 ] || st=fail
    printf '%s\t%s\t%ss\t%s\n' "$T" "$st" "$(( $(date +%s) - start ))" "$(tail -1 "$O/log")" > "$O/status"
    ;;
  e2e/nginx)
    # the seven units, the fv-http side and the composed theorem in one kernel
    # (docs/vst-link.md); needs NGINX_SRC like the nginx units
    E2E_PAR=${E2E_PAR:-2} UNIT_JOBS=${UNIT_JOBS:-2} MAKE_JOBS=$J \
      sh "$ROOT/implementations/nginx/tools/build-e2e.sh" 2>&1 | tee "$O/log"
    rc=${PIPESTATUS[0]}
    B=$ROOT/implementations/nginx/_build/e2e
    [ -f "$B/audit.out" ] && cp "$B/audit.out" "$O/"
    [ -f "$B/staged.sha256" ] && cp "$B/staged.sha256" "$O/"
    st=pass; [ "$rc" = 0 ] || st=fail
    printf '%s\t%s\t%ss\t%s\n' "$T" "$st" "$(( $(date +%s) - start ))" "$(tail -1 "$O/log")" > "$O/status"
    ;;
  *) echo "unknown target $T" >&2; exit 2 ;;
esac
grep -q "^[^	]*	pass	" "$O/status" || rc=1
cat "$O/status"
sort -t"$(printf '\t')" -k2,2 -rn "$O/timing.tsv" | head -15 | sed 's/^/  /'
exit $rc
