#!/usr/bin/env bash
# The PES 1.0 freeze (docs/pes-v1-frozen.txt) and the dependency record
# (docs/pes-deps.txt), both regenerated with Rocq and compared.  Run by
# scripts/pes-audit.sh; its result depends only on the inputs listed in
# scripts/audit-cache.py (audit `pes`), so CI reuses it when they are
# unchanged (docs/ci.md §8).
# Run inside `nix develop` after `dune build`.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/pes-freeze.py --check
python3 scripts/pes-deps.py --check
