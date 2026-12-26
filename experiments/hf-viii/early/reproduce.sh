#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
work=$(mktemp -d)
echo "Reproduction directory $work"
git archive 093c76c12512d3c74effc30a9bebfbbfdf6b6e5d -- \
    scripts/hf-bundle.py scripts/hf-imports.py scripts/hs-imports.py dune-project theories |
    tar -xf - -C "$work"
cd "$work"
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path('spec/SHA256SUMS').read_bytes()).hexdigest() != 'c28cefd49dec5cd6a429261b89b6826377a6bb80b51a48d1de0eda3322a27329':
    raise SystemExit('early data experiment input differs')
PY
