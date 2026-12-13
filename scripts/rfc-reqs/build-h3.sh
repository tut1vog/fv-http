#!/usr/bin/env bash
# Regenerates docs/h3-requirements.md from the published HTML of RFC 9114
# and RFC 9204 (quicwg/base-drafts gh-pages; fetched 2026-12-13).
#
# This line reads HTML rather than xml2rfc sources, which the other two
# build scripts use: quicwg/base-drafts dropped the drafts when they were
# published, and www.rfc-editor.org is not reachable from this
# environment.  The published HTML marks the BCP 14 keywords with
# <span class="bcp14">, so extract-html.py gets the same information.
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
base=https://raw.githubusercontent.com/quicwg/base-drafts/gh-pages
curl -sSfL -o "$tmp/h3.html" "$base/rfc9114.html"
curl -sSfL -o "$tmp/qpack.html" "$base/rfc9204.html"
python3 scripts/rfc-reqs/extract-html.py "$tmp/h3.html" "$tmp/h3.json"
python3 scripts/rfc-reqs/extract-html.py "$tmp/qpack.html" "$tmp/qpack.json"
python3 scripts/rfc-reqs/classify-h3.py "$tmp/h3.json" "$tmp/qpack.json" \
  docs/h3-requirements.md
rm -rf "$tmp"
