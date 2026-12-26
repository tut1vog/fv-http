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
# Follow-up SETTINGS review.
for name, digest in {'HFH3ControlSettings.v': '3092dee658d51904512ac2e41748c4da8ebd6742d1e41c40169e0f0faa413ea7', 'HFH3ControlEx.v': '1df3b64790d23d7fd0c24045ce7a94ad3154a3de2746659ec9006f691114c4b2', 'HFH3Transition.v': '0b9442160e925dca3324ef1cc8a41fe90461492d57c749676367b4459c0d0089'}.items():
    data = strip_notes((source.parent / name).read_text()).encode()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(name + " differs")
    Path("supplement", name).write_bytes(data)
PY

# Independent HTTP/2 flow-control follow-up, with its own frozen input.
mkdir flow
git -C "$root" archive a3ca129d41a8edb0f4dfda7c98ef3d75ed6a6e69 -- \
    scripts/hf-bundle.py scripts/hf-imports.py scripts/hs-imports.py dune-project theories |
    tar -xf - -C flow
cd flow
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path('spec/SHA256SUMS').read_bytes()).hexdigest() != 'ed2e821da0e5b2c8acbc03a98c9eb7d6e99e4c2d370359097b8a6906f076edb5':
    raise SystemExit('flow input differs')
PY
