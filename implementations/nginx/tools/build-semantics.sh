#!/bin/sh
# IV79: build nginx's implementation semantics by itself (docs/iv-v8.md).
# The independent files of layers.tsv are copied into an empty directory and
# compiled there with no FvHttp (theories/) on the load path and no other
# file of bridge/ or e2e/: no profile, no reference parser, no connection
# model exists for this build.  Then the axioms of every result are printed.
#
#   core      bridge/: with Rocq 9.3 (the default shell) and the models that
#             `dune build` compiled (model/, common/compcert).  A minute.
#   program   bridge/ and e2e/: with Rocq 9.1.1 and VST (`nix develop
#             .#nginx`), on the models and VST units that tools/build-e2e.sh
#             compiled in _build/e2e (themselves built with NginxFV alone on
#             their load path).  About five minutes on four cores.
# usage: tools/build-semantics.sh core|program      (MAKE_JOBS=N)
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
REPO=$(cd "$ROOT/../.." && pwd)
MODE=${1:-core}
B=$ROOT/_build/semantics-$MODE
LIST="python3 $REPO/scripts/check-iv-layers.py --list"
rm -rf "$B"; mkdir -p "$B/br" "$B/e2e"
for f in $($LIST core); do
  sed -E 's/^([[:space:]]*)((Local|Global)[[:space:]]+)?Abbreviation[[:space:]]/\1\2Notation /' "$REPO/$f" > "$B/br/$(basename "$f")"
done
case $MODE in
  core)
    D=$REPO/_build/default
    # the original text: this Rocq has Abbreviation
    for f in $($LIST core); do cp "$REPO/$f" "$B/br/"; done
    (cd "$REPO" && dune build ./implementations/nginx/model ./common/compcert)
    set -- "-Q $D/common/compcert compcert.lib" "-Q $D/implementations/nginx/model NginxFV" "-Q br FvNgxBridge" ;;
  program)
    E=$ROOT/_build/e2e
    [ -d "$E/md" ] && [ -d "$E/u" ] || { echo "build-semantics: run tools/build-e2e.sh first" >&2; exit 2; }
    for f in $($LIST program); do cp "$REPO/$f" "$B/e2e/"; done
    set -- "-Q $E/md NginxFV" "-Q br FvNgxBridge" "-Q e2e FvNgxE2E"
    for u in "$E"/u/*/th; do set -- "$@" "-Q $u NginxFV.$(basename "$(dirname "$u")")"; done ;;
  *) echo "usage: tools/build-semantics.sh core|program" >&2; exit 2 ;;
esac
cd "$B"
ulimit -s 65520 2>/dev/null || true
printf '%s\n' "$@" > _CoqProject
find br e2e -name '*.v' | sort >> _CoqProject
rocq makefile -f _CoqProject -o Makefile > /dev/null 2>&1
make ${MAKE_JOBS:+-j$MAKE_JOBS}

# The candidate is absent, not just unused.
mkdir audit
echo 'From FvHttp Require Spec.' > audit/Absent.v
Q=$(printf '%s ' "$@")
# shellcheck disable=SC2086
if rocq c $Q audit/Absent.v > audit/absent.log 2>&1; then echo "build-semantics: FvHttp is on the load path" >&2; exit 1; fi
grep -q 'FvHttp' audit/absent.log || { cat audit/absent.log >&2; exit 1; }

# The axioms of every Theorem and Lemma: none for bridge/ (core); for e2e/,
# the results that e2e/Audit.v lists, against e2e/axioms.txt.
if [ "$MODE" = core ]; then
  { for f in br/*.v; do m=$(basename "$f" .v); echo "From FvNgxBridge Require $m."
      grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" | awk -v m="$m" '{ print "Print Assumptions FvNgxBridge." m "." $2 "." }'; done; } > audit/AuditSem.v
else
  { for f in e2e/*.v; do m=$(basename "$f" .v); echo "From FvNgxE2E Require $m."
      grep -E "^Print Assumptions FvNgxE2E\.$m\." "$ROOT/e2e/Audit.v"; done; } > audit/AuditSem.v
fi
# shellcheck disable=SC2086
rocq c $Q audit/AuditSem.v > audit/audit.out
n=$(grep -c '^Print Assumptions' audit/AuditSem.v)
closed=$(grep -c '^Closed under the global context' audit/audit.out || true)
used=$(grep -c '^Axioms:' audit/audit.out || true)
[ "$n" -gt 0 ] && [ $((closed + used)) = "$n" ] || { echo "build-semantics: $n results, $closed + $used answers" >&2; exit 1; }
if [ "$MODE" = core ]; then
  [ "$used" = 0 ] || { cat audit/audit.out >&2; echo "build-semantics: axioms in the core" >&2; exit 1; }
else
  grep -oE '^[A-Za-z_][A-Za-z_0-9.'"'"']* :' audit/audit.out | sed 's/ :$//' | sort -u > audit/names
  grep -oE '^[A-Za-z_][A-Za-z_0-9.'"'"']*$' audit/audit.out | grep -v '^Axioms' | sort -u >> audit/names || true
  grep -v '^#' "$ROOT/e2e/axioms.txt" | awk 'NF { print $1 }' | sort -u > audit/allowed
  sort -u audit/names | comm -23 - audit/allowed > audit/extra
  [ ! -s audit/extra ] || { cat audit/extra >&2; echo "build-semantics: axioms not in e2e/axioms.txt" >&2; exit 1; }
fi
echo "nginx semantics ($MODE): $(find br e2e -name '*.vo' | wc -l) files built without the candidate; $n results, $closed closed, $used on the axioms of e2e/axioms.txt"
