#!/usr/bin/env bash
# Recreate the exact anonymous source tree for the three implementers.
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
rev=feb81e37eaf56f122e22861ea7c2299a0d629e7c
work=$(mktemp -d)
echo "Reproduction directory $work"
git archive "$rev" -- scripts/hf-bundle.py scripts/hf-imports.py scripts/hs-imports.py dune-project theories | tar -xf - -C "$work"
cd "$work"
# Four final blank lines were removed just before committing.
for name in Date Meaning Route Syntax; do
    printf '\n' >> "theories/HFFieldPolicy$name.v"
done
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("spec/SHA256SUMS").read_bytes()).hexdigest() != "0b65ebc5fe6d6654b14c8af2a88ad0622787b28b99ffaebe89d169f601e3825b":
    raise SystemExit("experiment input differs")
PY
# The three roles received this separately after reporting the same gap.
python3 - "$root" <<'PY'
from hashlib import sha256
from pathlib import Path
import runpy
import sys

strip_notes = runpy.run_path("scripts/hf-bundle.py")["without_notes"]
source = Path(sys.argv[1]) / "theories/HFH3Transport.v"
data = strip_notes(source.read_text()).encode()
if sha256(data).hexdigest() != "ace88628636c9ca5120a074bb2bb3803580453520b3442f57581ca2cd047efcc":
    raise SystemExit("supplement differs")
Path("supplement").mkdir()
Path("supplement/HFH3Transport.v").write_bytes(data)
PY
