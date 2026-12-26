#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
frozen=$PWD/experiments/hf-viii/frozen/freeze.py
work=$(mktemp -d)
echo "Reproduction directory $work"
python3 -B "$frozen" extract early "$work"
cd "$work"
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path('spec/SHA256SUMS').read_bytes()).hexdigest() != 'c28cefd49dec5cd6a429261b89b6826377a6bb80b51a48d1de0eda3322a27329':
    raise SystemExit('early data experiment input differs')
PY
