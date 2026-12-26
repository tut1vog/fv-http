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

# Fresh standalone input used for the full-timestamp decision review.
mkdir receipt
git -C "$root" archive 093c76c12512d3c74effc30a9bebfbbfdf6b6e5d -- \
    scripts/hf-bundle.py scripts/hf-imports.py scripts/hs-imports.py dune-project theories |
    tar -xf - -C receipt
cd receipt
mkdir baseline
git -C "$root" archive d0946f416a82a275fd3e89874d7cc686ee64c049 -- theories |
    tar -xf - -C baseline
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - baseline <<'PY'
import runpy
import sys
from pathlib import Path
from hashlib import sha256
if sha256(Path("spec/SHA256SUMS").read_bytes()).hexdigest() != "c28cefd49dec5cd6a429261b89b6826377a6bb80b51a48d1de0eda3322a27329":
    raise SystemExit("receipt experiment input differs")
strip = runpy.run_path("scripts/hf-bundle.py")["without_notes"]
Path("supplement").mkdir()
for key, digest in [
    ("ValidateRequest", "d7cae70b8ddb36c2aa26a71ad89990059ecac2c0fcbf3961a3bbdd735e736d0e"),
    ("Decision", "86ada8b0bc6b40c6aa09bed6d12f79a3b3184d36654ace47ff9ab2453806f67e"),
    ("Generate", "ba5b17052ccccdd76f47cc3f07d14e4cad007bd1464d6053ba9517069d225926"),
    ("Serve", "3e709a3278d2c81b9810c10a21a435594cad67734160e0230adf78a1295ced61"),
]:
    name = ("HFCache" if key == "ValidateRequest" else "HFCacheReceipt") + key + ".v"
    data = strip((Path(sys.argv[1]) / "theories" / name).read_text()).encode()
    if sha256(data).hexdigest() != digest:
        raise SystemExit("receipt supplement differs for " + name)
    Path("supplement", name).write_bytes(data)
PY
