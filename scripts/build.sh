#!/usr/bin/env bash
# `dune build` within the machine's memory.  theories/ takes under 1 GB a file
# and is built on every core.  In implementations/nginx/bridge, the modules in
# HEAVY take 8 and 10 GB and are compiled alone; about ten others take 4 to
# 5 GB, so the rest is built with one job for every 6 GB.  Four at once would
# not fit in 16 GB.  Run inside `nix develop`.
set -euo pipefail
cd "$(dirname "$0")/.."
kb=$(awk '/^MemTotal/ { print $2 }' /proc/meminfo 2>/dev/null || true)
[ -n "$kb" ] || kb=$(( $(sysctl -n hw.memsize 2>/dev/null || echo 17179869184) / 1024 ))
cores=$(getconf _NPROCESSORS_ONLN)
jobs=$(( kb / 1024 / 1000 / 6 ))
[ "$jobs" -ge 1 ] || jobs=1
[ "$jobs" -le "$cores" ] || jobs=$cores
HEAVY="PCNgxConn PCNgxConnRun"
dune build ./theories
# shellcheck disable=SC2086
dune build -j 1 $(printf 'implementations/nginx/bridge/%s.vo ' $HEAVY)
dune build -j "$jobs"
