#!/usr/bin/env bash
# PC130: one entry for the acceptance of the implementation conformance
# method (docs/pc-method.md, PC-IV-B).  Python standard library only;
# nothing here builds or runs nginx, HAProxy or any other program.
#
#   scripts/pc-accept.sh               the data checks, the generated files and the regression tests
#   scripts/pc-accept.sh --with-proofs first the Rocq side: dune build, then scripts/check-assumptions.sh
#                                      (Print Assumptions on every machine row's theorems; it runs this
#                                      script again at its end)
#
# With NGINX_SRC, HAPROXY_SRC or a descriptor's src_env set, the source
# audit tables are also checked against the source tree (sha256, lines).
set -euo pipefail
cd "$(dirname "$0")/.."

if [ "${1:-}" = "--with-proofs" ]; then
  dune build
  exec scripts/check-assumptions.sh
fi

step() { echo "== $*"; "$@"; }

# PC40, PC-F06, PC-F24, PC-F25, PC121-PC124, PC128: the evidence list, its premises,
# witnesses, discharges and closure; the mutations it must reject.
step python3 scripts/check-pc-evidence.py
# PC-F27: the deps of the machine rows against the proofs they name, both ways.
step python3 scripts/pc-proof-deps.py
step python3 scripts/test_check_pc_evidence.py
# PC81-PC92, PC113: the source audit tables of every descriptor.
for d in implementations/*/pc-source/impl.json; do
  step python3 scripts/check-pc-source-map.py --impl "$(basename "$(dirname "$(dirname "$d")")")"
done
step python3 scripts/test_check_pc_source_map.py
# PC112-PC119, PC-F24, PC-F26, PC128: descriptors and compositions against the list.
step python3 scripts/check-pc-impl.py
# PC117, PC118, PC129: the generated graph and report are what the files give.
step python3 scripts/pc-evidence-graph.py --check
step python3 scripts/pc-report.py --check
# PC127, PC-F28: the manifest (R1 checked here; R2 by --with-proofs; R3 recorded only), and the
# graph, report and final statements reproduced under two hash seeds.
step python3 scripts/pc-repro.py --check
# PC119, PC126: regression and mutation tests of the method's tools.
step python3 scripts/test_pc_framework.py
# PC125: the synthetic component through the same tools, unchanged.
step python3 scripts/pc-proof-deps.py --root examples/pc-synthetic --src .
step python3 scripts/pc-repro.py --root examples/pc-synthetic --src . --check
step python3 scripts/test_pc_synthetic.py
echo "pc-accept: all PC method checks passed (reproduction level R1; run with --with-proofs for R2)"
