#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
case "$1" in
  handoff|qpack|hpack) ;;
  *) echo "unknown experiment" >&2; exit 2 ;;
esac
root=$PWD
work=$(mktemp -d)
echo "Reproduction directory $work"
git archive ea894ffb335a6dd3e26082645cb96d9f06afb633 -- scripts/hf-bundle.py scripts/hf-imports.py scripts/hs-imports.py dune-project theories | tar -xf - -C "$work"
cd "$work"
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - "$root" "$1" <<'PY'
from hashlib import sha256
from pathlib import Path
import runpy
import sys

root = Path(sys.argv[1])
if sha256(Path("spec/SHA256SUMS").read_bytes()).hexdigest() != "d276572735e98857d4d4d893e769f67df926e35d6d1c0d0d86d6f5d107f9247a":
    raise SystemExit("initial input differs")
strip = runpy.run_path("scripts/hf-bundle.py")["without_notes"]
Path("final").mkdir()
for line in (root / "experiments/hf-viii" / sys.argv[2] / "supplement.sha256").read_text().splitlines():
    digest, name = line.split()
    data = strip((root / "theories" / name).read_text()).encode()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"final input differs for {name}")
    (Path("final") / name).write_bytes(data)
PY
