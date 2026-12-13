#!/usr/bin/env bash
# Regenerates docs/h2-requirements.md from the httpwg/http2-spec XML
# sources (the editors' copies of RFC 9113 and RFC 7541; fetched
# 2026-12-13).
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
base=https://raw.githubusercontent.com/httpwg/http2-spec/main
curl -sSfL -o "$tmp/http2.xml" "$base/draft-ietf-httpbis-http2bis.xml"
curl -sSfL -o "$tmp/hpack.xml" "$base/draft-ietf-httpbis-header-compression.xml"
python3 scripts/rfc-reqs/extract3.py "$tmp/http2.xml" "$tmp/http2.json"
python3 scripts/rfc-reqs/extract3.py "$tmp/hpack.xml" "$tmp/hpack.json"
python3 scripts/rfc-reqs/classify-h2.py "$tmp/http2.json" "$tmp/hpack.json" \
  docs/h2-requirements.md
rm -rf "$tmp"
