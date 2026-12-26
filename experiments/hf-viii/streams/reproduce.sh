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

# Authority review. Keep the proxy supplements separate from the shared input.
cd "$work"
mkdir authority
git -C "$root" archive bd9fca9c289faf70532e5d7c96759a89d86f41a7 -- \
    scripts/hf-bundle.py scripts/hf-imports.py scripts/hs-imports.py dune-project theories |
    tar -xf - -C authority
cd authority
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - "$root" <<'PY'
from hashlib import sha256
from pathlib import Path
import runpy
import sys

if sha256(Path("spec/SHA256SUMS").read_bytes()).hexdigest() != "e0e0aedd36a46b165d4b70dabed34bd54f421574d1966b858452d23f87b9b33e":
    raise SystemExit("authority input differs")
strip_notes = runpy.run_path("scripts/hf-bundle.py")["without_notes"]
Path("supplement").mkdir()
for name, digest in [
    ("HFGatewayHost.v", "ee835fbc370162f8d5d5bcd5659a60a6f9b33aa53e0139987baa9e347b7cdf2d"),
    ("HFTranslateIngress.v", "5de1ac8ae08ba3eae31d04ba8f43749fe9d9fc0a690334440f1457bc58c60d00"),
    ("HFGatewayProjection.v", "5ef6446d479ab4bc773aa5e8a10342195d32a7948a2b76e4bc52342f6942f627"),
]:
    source = (Path(sys.argv[1]) / "theories" / name).read_text()
    # The separate two-section cleanup lemma came after distribution.
    if name == "HFGatewayHost.v":
        source = source.split("\nFrom FvHttp Require HFFieldPolicyRoute.")[0]
    elif name == "HFTranslateIngress.v":
        source = source.split("\n(** Successful forwarding after")[0]
    data = strip_notes(source).encode()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(name + " differs")
    Path("supplement", name).write_bytes(data)
PY

cd "$work"
mkdir store
git -C "$root" archive d0946f416a82a275fd3e89874d7cc686ee64c049 -- scripts/hf-bundle.py scripts/hf-imports.py scripts/hs-imports.py dune-project theories |
    tar -xf - -C store
cd store
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path

if sha256(Path('spec/SHA256SUMS').read_bytes()).hexdigest() != 'c9c432ae4155255d995dc2a544d8100d390fd1f9b034194a7cfb60b6f7f67c6b':
    raise SystemExit('store experiment input differs')
PY

# Replacement sources for the wildcard and validation age review.
python3 - "$root" <<'PY'
from hashlib import sha256
from pathlib import Path
import runpy
import sys

strip = runpy.run_path("scripts/hf-bundle.py")["without_notes"]
Path("supplement").mkdir()
for key, digest in [
    ("Conditional", "d8b805aee8e8bd55854e2c7923b30c47f22cb7ac41dc745373f656c90dd98d19"),
    ("HFConditional", "d9ac6982d64f4eb2506adf5e31e7562eac65f444b356e29fd7be002d90ed76af"),
    ("HFCacheReceipt", "bbeb097fe7cf127b0d7c30529e3f6fb80e5a4e263cab655977894921759f0376"),
    ("HFCacheReceiptServe", "dbbc649a57e35312fabcb536ff3cbaca762814bccd3e82da00f36aff0530cec5"),
]:
    name = key + ".v"
    data = strip((Path(sys.argv[1]) / "theories" / name).read_text()).encode()
    if sha256(data).hexdigest() != digest:
        raise SystemExit("store supplement differs for " + name)
    Path("supplement", name).write_bytes(data)
PY

cd "$work"
mkdir civil
git -C "$root" archive 552d2b60b6933f34dd9830b8dc62408917809e42 -- scripts/hf-bundle.py scripts/hf-imports.py scripts/hs-imports.py dune-project theories |
    tar -xf - -C civil
cd civil
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("spec/SHA256SUMS").read_bytes()).hexdigest() != "9f555a6b78ef9fc6efad678220e5e6108832e02e36f7afa8b18edead32e81d1a":
    raise SystemExit("civil review input differs")
PY

# Before the origin wiring and cache comparison supplements, three
# examples still lived in the Leap module. Restore that exact scope.
mkdir earlier
git -C "$root" archive 552d2b60b6933f34dd9830b8dc62408917809e42 -- scripts/hf-bundle.py scripts/hf-imports.py scripts/hs-imports.py dune-project theories |
    tar -xf - -C earlier
cd earlier
mv theories/HFOriginInstant.v theories/HFCacheInstant.v ..
python3 - <<'PY'
from pathlib import Path
p = Path("theories/HFConditionalInstant.v")
s = p.read_text().replace("End Leap.\nImport Leap.\nExample boundary", "Example boundary")
p.write_text(s.replace("(** Compatibility with the coarse", "End Leap.\n\n(** Compatibility with the coarse").replace("Qed.\n\nEnd Leap.", "Qed.\nEnd Leap."))
PY
python3 scripts/hf-bundle.py spec
python3 scripts/hf-bundle.py --verify spec
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("spec/SHA256SUMS").read_bytes()).hexdigest() != "8ca266068399da9068a042b413e893048dfa202b21df819342b8a73f04b80075":
    raise SystemExit("initial UTC review input differs")
PY

# Rebuild the final clock package from the 360-module tree and both additions.
cd "$work/civil"
cp "$root"/theories/HFCacheInstant{Generate,Update}.v theories/
python3 scripts/hf-bundle.py extended
python3 scripts/hf-bundle.py --verify extended
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("extended/SHA256SUMS").read_bytes()).hexdigest() != "acdaa2a7de8f317765f0150faee07a1d5ea0bb9384a2a40d3d9ef40dccebcee5":
    raise SystemExit("extended civil review input differs")
PY

# The trailer participants started with the extended clock tree.
cp "$root/theories/HFTrailerRelay.v" theories/
python3 scripts/hf-bundle.py relay
python3 scripts/hf-bundle.py --verify relay
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("relay/SHA256SUMS").read_bytes()).hexdigest() != "888328cbab2b7a72234feff408735ea42937d91c2715385c9e7cba82278132a6":
    raise SystemExit("trailer review input differs")
PY

# Range service uses the preceding package and the drain queue.
cp "$root/theories/HFDrainQueue.v" theories/
python3 scripts/hf-bundle.py ranges
python3 scripts/hf-bundle.py --verify ranges
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("ranges/SHA256SUMS").read_bytes()).hexdigest() != "d16990ba0c1729077df249a3a5533a4228fe2f0e64dcbb578be5aeb06412db3d":
    raise SystemExit("range review input differs")
PY

# Follow-up package for the independent proxy.
cp "$root/theories/HFRelayConflict.v" theories/
python3 scripts/hf-bundle.py conflict
python3 scripts/hf-bundle.py --verify conflict
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("conflict/SHA256SUMS").read_bytes()).hexdigest() != "28dbf171dc2b6799905251771581e0cc3ee271e43550f825980fafa9f97f415a":
    raise SystemExit("proxy revision input differs")
PY

# QUIC signal experiment.
cp "$root/theories/HFRelayPartial.v" theories/
python3 scripts/hf-bundle.py cancel
python3 scripts/hf-bundle.py --verify cancel
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("cancel/SHA256SUMS").read_bytes()).hexdigest() != "06f7ddb3567a54e13c843b435dc669ea6af6205dd8aa814ed9710bc7c51af195":
    raise SystemExit("QUIC signal input differs")
PY

cp "$root/theories/HFH3CancelWire.v" theories/
python3 scripts/hf-bundle.py signals
python3 scripts/hf-bundle.py --verify signals
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("signals/SHA256SUMS").read_bytes()).hexdigest() != "73627eac468548e0321f073848cbec5d52144d23d13a630b9d14c0c12e5d6580":
    raise SystemExit("QUIC receiver revision differs")
PY

cp "$root/theories/HFH3StopDelivery.v" theories/
python3 scripts/hf-bundle.py stop
python3 scripts/hf-bundle.py --verify stop
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("stop/SHA256SUMS").read_bytes()).hexdigest() != "07db7fd5a337d171957f2a52ac43eca1e0672766536d8f188762196af02f2eb4":
    raise SystemExit("QUIC sender state revision differs")
PY

cp "$root/theories/HFCacheStatusDelivery.v" theories/
python3 scripts/hf-bundle.py status
python3 scripts/hf-bundle.py --verify status
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("status/SHA256SUMS").read_bytes()).hexdigest() != "addf1a5fbe75b2fbc2a5b6962db4db6dcb6735caf1b611c32d28ddcd114be76f":
    raise SystemExit("cache status input differs")
PY

cp "$root"/theories/{HFRelayScope,HFDrainHistory,HFH3SignalPolicy}.v theories/
python3 scripts/hf-bundle.py reviewed
python3 scripts/hf-bundle.py --verify reviewed
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
if sha256(Path("reviewed/SHA256SUMS").read_bytes()).hexdigest() != "e1dd4a987e95573766fe4ea8c84c306d53d44af2a3e7f618f3904da2f8ca11b8":
    raise SystemExit("independent review revision differs")
PY
