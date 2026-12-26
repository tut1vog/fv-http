#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
case "$1" in
  handoff|qpack|hpack) ;;
  *) echo "unknown experiment" >&2; exit 2 ;;
esac
root=$PWD
frozen=$root/experiments/hf-viii/frozen/freeze.py
work=$(mktemp -d)
echo "Reproduction directory $work"
# Supplements come from the accepted version, not from the working tree.
accepted=$work.accepted
trap 'rm -rf "$accepted"' EXIT
python3 -B "$frozen" extract accepted "$accepted"
python3 -B "$frozen" extract handoff "$work"
cd "$work"
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - "$root" "$accepted" "$1" <<'PY'
from hashlib import sha256
from pathlib import Path
import runpy
import sys

root = Path(sys.argv[1])
if sha256(Path("spec/SHA256SUMS").read_bytes()).hexdigest() != "d276572735e98857d4d4d893e769f67df926e35d6d1c0d0d86d6f5d107f9247a":
    raise SystemExit("initial input differs")
strip = runpy.run_path("scripts/hf-bundle.py")["without_notes"]
Path("final").mkdir()
for line in (root / "experiments/hf-viii" / sys.argv[3] / "supplement.sha256").read_text().splitlines():
    digest, name = line.split()
    data = strip((Path(sys.argv[2]) / "theories" / name).read_text()).encode()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"final input differs for {name}")
    (Path("final") / name).write_bytes(data)
PY
