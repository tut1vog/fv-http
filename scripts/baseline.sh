#!/usr/bin/env bash
# Z08 / R04: the research baseline frozen at commit $BASE.
#
#   scripts/baseline.sh            regenerate docs/baseline-z.txt from $BASE
#                                  (run inside `nix develop`: it records the
#                                  toolchain versions of the pinned flake)
#   scripts/baseline.sh --check    list what differs between the working tree
#                                  and the baseline; always exits 0
#   scripts/baseline.sh --strict   the same, but exits 1 if anything differs
#                                  (for use as a CI gate)
#
# The manifest records: the frozen commit, the toolchain (Rocq, Dune, the
# flake lock that pins them), the final theorems, and a sha256 of every
# theory file, every script (checkers, generators of the static tables)
# and every snapshot the checkers compare against.
set -euo pipefail
cd "$(dirname "$0")/.."
BASE=dee615dcc9c78c5a23db6dc558a7142b5fdb1e07
out=docs/baseline-z.txt

theorems() {
  for t in XSpec.h1_xsecure XSpec.h2_xsecure XSpec.h3_xsecure \
           SFChain.h2_chain_store_forward SFChain.h3_chain_store_forward \
           SFChain.h2_commit_final SFChain.h3_commit_final \
           H2Accept.h2_commit_accepted H3Bound.h3_commit_fields_bound H3Bound.qpack_section_input_bound \
           ChainSecure.h1_chain_secure ChainSecure.h2_chain_secure ChainSecure.h3_chain_secure \
           Sat.chain_secure_sat; do
    echo "theorem $t"
  done
}

# Files whose content the baseline pins.
pinned() { git ls-tree -r --name-only "$1" -- theories scripts docs/e2e-statements.txt docs/e2e-definitions.txt \
             docs/legacy-statements.txt flake.nix flake.lock dune-project | grep -E '\.(v|sh|py|txt|nix|lock)$|dune-project$' | sort; }

# The hashes, from a commit ($1) or from the working tree ($1 empty).
hashes() {
  if [ -n "$1" ]; then
    pinned "$1" | while read -r f; do printf '%s  %s\n' "$(git show "$1:$f" | sha256sum | cut -d' ' -f1)" "$f"; done
  else
    pinned HEAD | while read -r f; do [ -f "$f" ] && printf '%s  %s\n' "$(sha256sum < "$f" | cut -d' ' -f1)" "$f"; done
    git ls-files --others --exclude-standard -- theories scripts | grep -E '\.(v|sh|py)$' | sort | sed 's/^/new  /'
  fi
}

toolchain() {
  echo "rocq $(rocq --version 2>/dev/null | head -1 || echo unknown)"
  echo "dune $(dune --version 2>/dev/null || echo unknown)"
}

gen() {
  echo "# Z08 research baseline (docs/trusted-base.md section 8)"
  echo "frozen-commit $BASE"
  echo "# toolchain (pinned by flake.lock below)"
  toolchain
  echo "# final theorems"
  theorems
  echo "# pinned files (sha256 at the frozen commit)"
  hashes "$BASE"
}

current() {
  echo "# Z08 research baseline (docs/trusted-base.md section 8)"
  echo "frozen-commit $BASE"
  echo "# toolchain (pinned by flake.lock below)"
  toolchain
  echo "# final theorems"
  theorems
  echo "# pinned files (sha256 at the frozen commit)"
  hashes ""
}

case "${1:-}" in
  --check|--strict)
    if diff "$out" <(current); then
      echo "baseline: unchanged since $BASE"
    else
      echo "baseline: changed since $BASE (diff above: < frozen, > now)"
      if [ "$1" = "--strict" ]; then exit 1; fi
    fi
    ;;
  "") gen > "$out"; echo "wrote $out" ;;
  *) echo "usage: $0 [--check|--strict]" >&2; exit 2 ;;
esac
