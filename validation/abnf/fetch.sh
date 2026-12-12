#!/usr/bin/env bash
# Re-extracts rfc/rfc911x-appA.abnf from the httpwg/http-core editors' copies.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
base=https://raw.githubusercontent.com/httpwg/http-core/main
for p in "semantics 9110" "messaging 9112" "cache 9111"; do
  set -- $p
  curl -sSfL -o "$tmp/$1.xml" "$base/draft-ietf-httpbis-$1-latest.xml"
  python3 extract_abnf.py "$tmp/$1.xml" "rfc/rfc$2-appA.abnf"
done
rm -rf "$tmp"
