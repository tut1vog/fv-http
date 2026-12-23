#!/bin/sh
# IV99: build HAProxy's implementation semantics by itself (docs/iv-hap-v1.md).
#
#   core     model/: the independent files of layers.tsv are copied into an
#            empty directory and compiled with the default shell's Rocq.  The
#            load path has Rocq's library and nothing else: no fv-http, no
#            reference parser, no connection model, no candidate.  Then every
#            result is audited: all are closed (no axiom).  Seconds.
#   program  the VST proofs about the C code: `make semantics` of this
#            directory (with `nix develop .#haproxy`), whose load path has
#            model/ and theories/ alone, and whose audit allows VST's own
#            axioms.  h1/ loads nothing of this repository either (its
#            Makefile); it is the target haproxy/h1.
# usage: tools/build-semantics.sh core|program      (MAKE_JOBS=N)
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
REPO=$(cd "$ROOT/../.." && pwd)
case ${1:-core} in
  core) ;;
  program) exec make -C "$ROOT" ${MAKE_JOBS:+-j$MAKE_JOBS} semantics ;;
  *) echo "usage: tools/build-semantics.sh core|program" >&2; exit 2 ;;
esac
B=$ROOT/_build/semantics-core
FILES=$(python3 "$REPO/scripts/check-iv-layers.py" --impl haproxy --list core)
rm -rf "$B"; mkdir -p "$B/md" "$B/audit"
cd "$B"
for f in $FILES; do cp "$REPO/$f" md/; rocq c -Q md HapFV "md/$(basename "$f")"; done

# fv-http is absent, not just unused.
echo 'From FvHttp Require Bytes.' > audit/Absent.v
if rocq c -Q md HapFV audit/Absent.v > audit/absent.log 2>&1; then echo "build-semantics: FvHttp is on the load path" >&2; exit 1; fi
grep -q 'FvHttp' audit/absent.log || { cat audit/absent.log >&2; exit 1; }

for f in md/*.v; do
  m=$(basename "$f" .v); echo "From HapFV Require $m."
  grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" | awk -v m="$m" '{ print "Print Assumptions HapFV." m "." $2 "." }'
done > audit/AuditSem.v
rocq c -Q md HapFV audit/AuditSem.v > audit/audit.out
n=$(grep -c '^Print Assumptions' audit/AuditSem.v)
closed=$(grep -c '^Closed under the global context' audit/audit.out || true)
[ "$n" -gt 0 ] && [ "$closed" = "$n" ] || { cat audit/audit.out >&2; echo "build-semantics: $n results, $closed closed" >&2; exit 1; }
echo "haproxy semantics (core): $(find md -name '*.vo' | wc -l) files built without fv-http; $n results, all closed"
