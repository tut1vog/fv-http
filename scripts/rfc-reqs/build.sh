#!/usr/bin/env bash
# Regenerates docs/rfc-requirements.md from the httpwg/http-core XML sources
# (the editors' copies of RFC 9110, 9111 and 9112; fetched 2026-12-12).
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
base=https://raw.githubusercontent.com/httpwg/http-core/main
for d in messaging semantics cache; do
  curl -sSfL -o "$tmp/$d.xml" "$base/draft-ietf-httpbis-$d-latest.xml"
  python3 scripts/rfc-reqs/extract.py "$tmp/$d.xml" "$tmp/$d.json"
done
python3 scripts/rfc-reqs/classify.py "$tmp/messaging.json" "$tmp/semantics.json" "$tmp/cache.json" docs/rfc-requirements.md
rm -rf "$tmp"
