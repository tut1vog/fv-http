#!/usr/bin/env bash
# Z08: write the research baseline manifest (docs/baseline-z.txt): the
# final theorems and a sha256 of every theory file.  `--check` compares
# the current tree with the frozen manifest and lists what changed since.
set -euo pipefail
cd "$(dirname "$0")/.."
out=docs/baseline-z.txt
gen() {
  echo "# Z08 research baseline (docs/trusted-base.md section 8)"
  echo "# final theorems"
  for t in XSpec.h1_xsecure XSpec.h2_xsecure XSpec.h3_xsecure \
           SFChain.h2_chain_store_forward SFChain.h3_chain_store_forward \
           SFChain.h2_commit_final SFChain.h3_commit_final \
           H2Accept.h2_commit_accepted H3Bound.h3_commit_fields_bound H3Bound.qpack_section_input_bound \
           ChainSecure.h1_chain_secure ChainSecure.h2_chain_secure ChainSecure.h3_chain_secure \
           Sat.chain_secure_sat; do
    echo "theorem $t"
  done
  echo "# theory files"
  (cd theories && sha256sum ./*.v | sed 's#  \./#  #' | sort -k2)
}
if [ "${1:-}" = "--check" ]; then
  diff <(gen) "$out" && echo "baseline: unchanged" || echo "baseline: changed since freeze (see diff above)"
else
  gen > "$out"
fi
