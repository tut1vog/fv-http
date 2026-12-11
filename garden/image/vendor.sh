#!/usr/bin/env bash
# Copy the extracted parser and the server sources into this directory, so it
# can be used as an HTTP Garden image context (`images/fvh/`).  Run after
# `dune build` at the repository root.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$here/../.."
mkdir -p "$here/src"
install -m 644 "$root/_build/default/extraction/Http_spec.ml" \
  "$root/_build/default/extraction/Http_spec.mli" \
  "$root/garden/fvh_common.ml" "$root/garden/fvh_server.ml" "$here/src/"
echo "vendored into $here/src"
