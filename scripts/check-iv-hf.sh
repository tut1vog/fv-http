#!/usr/bin/env bash
# IV-VI (docs/iv-vi-a.md): the layer between the implementation semantics and
# HF, implementations/conformance/ (IVHF):
# - nothing else loads it but implementations/lifecycle/ (IV-VI-B): neither the semantics of nginx and HAProxy nor
#   theories/, so neither side depends on the comparison; three layers that
#   compare may: implementations/delta/, implementations/pair/ and implementations/models/joint/
#   (docs/delta-i.md), which sets the independent role models beside IV's.
#   The role models themselves may not: scripts/check-delta-i.sh;
# - it loads no HS, SD, PES, TD or Profile theory;
# - the reference parser of nginx appears in one lemma, which only proofs use:
#   no statement about nginx mentions it;
# - every result is closed under the global context (no Admitted, no axioms).
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh
dir=implementations/conformance

if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' $dir/*.v; then
  echo "error: unfinished proof or axiom in $dir" >&2
  exit 1
fi
if grep -rnwE 'IVHF' --include='*.v' --include=dune theories implementations common | grep -vE "^($dir|implementations/lifecycle|implementations/delta|implementations/models/joint|implementations/pair|implementations/conn|implementations/whole|implementations/hapconn)/"; then
  echo "error: a file outside $dir loads IVHF" >&2
  exit 1
fi
python3 - <<'PY'
import glob, re, sys
bad = []
for f in sorted(glob.glob("implementations/conformance/*.v")):
    s = open(f, encoding="utf-8").read()
    while True:                                     # comments, innermost first
        t = re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)", "", s, flags=re.S)
        if t == s: break
        s = t
    for m in re.findall(r"\bRequire\b(?: Import| Export)?([^.]*)\.", s):
        bad += [f"{f}: loads {w}" for w in m.split() if re.match(r"(HS|SD|PES|ES|TD|LR|Profile|Pair|PC[A-Z])", w) and w != "PCHapStage"]
    if f.endswith("/NgxHF.v"):
        st = re.sub(r"\bProof\b.*?\bQed\.", "", s, flags=re.S)
        for d in re.split(r"(?<=\.)\s+(?=(?:Theorem|Lemma|Corollary|Definition|Record|From|Section|Variables?|Hypothes[ie]s)\b)", st):
            if re.search(r"\b(NgxReq|NgxFull|NgxPolicy|c_req\w*)\b", d) and not re.match(r"\s*(From|Lemma read_by_model\b)", d):
                bad.append(f"{f}: a statement mentions the reference parser: {' '.join(d.split())[:100]}")
if bad:
    sys.exit("error:\n" + "\n".join(bad))
PY

dune build $(for f in $dir/*.v; do echo "./${f%.v}.vo"; done)
tmp=$(mktemp -d)
{
  echo "From IVHF Require $(for f in $dir/*.v; do basename "${f%.v}"; done | tr '\n' ' ')."
  for f in $dir/*.v; do
    m=$(basename "${f%.v}")
    { grep -oE '^ *(Theorem|Lemma|Corollary) [A-Za-z_0-9'"'"']+' "$f" || true; } | awk -v m="$m" '{print "Print Assumptions " m "." $2 "."}'
  done
} > "$tmp/CheckIVHF.v"
n=$(grep -c '^Print Assumptions' "$tmp/CheckIVHF.v")
[ "$n" -ge 40 ] || { echo "error: only $n results found in $dir" >&2; exit 1; }
check_closed "implementation conformance to HF" "$tmp/CheckIVHF.v" -R _build/default/theories FvHttp -R _build/default/implementations/nginx/model NginxFV \
  -R _build/default/common/compcert compcert.lib -R _build/default/implementations/nginx/bridge FvNgxBridge \
  -R _build/default/implementations/haproxy/model HapFV -R _build/default/implementations/haproxy/bridge FvHapBridge -R _build/default/$dir IVHF

finish_checks
