#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
root=$PWD
case "$(rocq --version)" in
  *"version 9.1."*)
    # Same spelling conversion as scripts/check-cross-build.py. Dune must
    # see the converted source, not a mixture of .vo files from two versions.
    dir="$root/_build/ref91"
    mkdir -p "$dir/theories" "$dir/ref"
    cp dune-project "$dir/"
    cp theories/dune "$dir/theories/"
    cp ref/dune ref/main.ml ref/ExtractRef.v "$dir/ref/"
    python3 - "$dir" <<'PY'
from pathlib import Path
import re
import sys

for f in Path("theories").glob("*.v"):
    dst = Path(sys.argv[1]) / f
    data = re.sub(rb"(?m)^([ \t]*)((?:Local|Global)[ \t]+)?Abbreviation[ \t]",
                  rb"\1\2Notation ", f.read_bytes())
    if not dst.exists() or data != dst.read_bytes():
        dst.write_bytes(data)
PY
    cd "$dir"
    ;;
esac
dune build --root . ref/main.exe theories/RefLife.vo theories/RefClient.vo theories/RefStream.vo theories/RefAdequacy.vo
install -m 755 _build/default/ref/main.exe "$root/_build/ref-http"
if [ "${1:-}" = "--check" ]; then
    cd _build/default
    rocq check -silent -Q theories FvHttp FvHttp.RefAdequacy FvHttp.RefStream
    printf '%s\n' 'Rocq checked RefAdequacy, RefStream and their dependencies.'
fi
