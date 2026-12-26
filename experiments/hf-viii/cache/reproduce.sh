#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
work=$(mktemp -d)
echo "Reproduction directory $work"
git archive 92f3bfc41a7a9ece99509a9e2b04e54a3f44716d -- scripts/hf-bundle.py scripts/hf-imports.py scripts/hs-imports.py dune-project theories | tar -xf - -C "$work"
cd "$work"
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - "$root" <<'PY'
from hashlib import sha256
from pathlib import Path
import runpy
import sys

root = Path(sys.argv[1])
if sha256(Path("spec/SHA256SUMS").read_bytes()).hexdigest() != "d298f0958d3a69d3d1ee80643379e1ecc39f875d3cd92598b9a32de135a85439":
    raise SystemExit("initial input differs")
strip = runpy.run_path("scripts/hf-bundle.py")["without_notes"]
Path("final").mkdir()
for line in (root / "experiments/hf-viii/cache/supplement.sha256").read_text().splitlines():
    digest, name = line.split()
    data = strip((root / "theories" / name).read_text()).encode()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"final input differs for {name}")
    (Path("final") / name).write_bytes(data)
PY
