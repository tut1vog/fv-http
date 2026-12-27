#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
frozen=$root/experiments/hf-viii/frozen/freeze.py
work=$(mktemp -d)
echo "Reproduction directory $work"
# Supplements come from the accepted version, not from the working tree.
accepted=$work.accepted
trap 'rm -rf "$accepted"' EXIT
python3 -B "$frozen" extract accepted "$accepted"
python3 -B "$frozen" extract duplex "$work"
cd "$work"
# The frozen input preceded whitespace cleanup in the commit.
for m in HFH1CloseAudit HFH2Effects HFH2StartCompletion; do
  printf '\n' >> "theories/$m.v"
done
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - "$root" "$accepted" <<'PY'
from hashlib import sha256
from pathlib import Path
import runpy
import sys

root = Path(sys.argv[1])
if sha256(Path("spec/SHA256SUMS").read_bytes()).hexdigest() != "e42117f7ed7b84369f455a660ff8183ec751438ae9f7cc34c882407d16c1d006":
    raise SystemExit("initial input differs")
strip = runpy.run_path("scripts/hf-bundle.py")["without_notes"]
Path("supplement").mkdir()
for line in (root / "experiments/hf-viii/duplex/supplement.sha256").read_text().splitlines():
    digest, name = line.split()
    data = strip((Path(sys.argv[2]) / "theories" / name).read_text()).encode()
    if name == "HFServerInterim.v":
        data += b"\n"  # frozen supplement also included a trailing blank line
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"changed input for {name}")
    (Path("supplement") / name).write_bytes(data)
PY
