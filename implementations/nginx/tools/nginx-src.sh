#!/bin/sh
# Fetch the nginx 1.31.10 source tree the extraction scripts cut from, and check
# the three files they read against tools/nginx-src.sha256 (sha256 of each file
# as released; the release tarball, sha256
# a9b690957fca84abdae8a9b52d66b1bb459282d7f01fe4b94b498ed8e977bdb3, has the same
# files).  Source: the release-1.31.10 tag of github.com/nginx/nginx, as the CI's
# nginx build already uses.  Prints the directory to use as NGINX_SRC.
# usage: tools/nginx-src.sh [DIR]   (default _build/nginx-1.31.10)
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
D=${1:-$ROOT/_build/nginx-1.31.10}
if [ ! -d "$D/src" ]; then
  rm -rf "$D"
  git clone -q --depth 1 --branch release-1.31.10 https://github.com/nginx/nginx "$D" >&2
fi
(cd "$D" && sha256sum src/core/ngx_string.c src/http/ngx_http_request.c src/core/ngx_hash.c) >&2
if [ -s "$ROOT/tools/nginx-src.sha256" ]; then
  (cd "$D" && sha256sum -c --quiet "$ROOT/tools/nginx-src.sha256") >&2
else
  echo "nginx-src.sh: tools/nginx-src.sha256 not written yet: the hashes above are unchecked" >&2
fi
echo "$D"
