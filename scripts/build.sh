#!/usr/bin/env bash
# `dune build` within the machine's memory.  theories/ takes under 1 GB a file
# and is built on every core; some files of implementations/nginx/bridge take
# about 5 GB each, and four at once do not fit in 16 GB, so the rest is built
# with one job for every 6 GB.  Run inside `nix develop`.
set -euo pipefail
cd "$(dirname "$0")/.."
kb=$(awk '/^MemTotal/ { print $2 }' /proc/meminfo 2>/dev/null || true)
[ -n "$kb" ] || kb=$(( $(sysctl -n hw.memsize 2>/dev/null || echo 17179869184) / 1024 ))
cores=$(getconf _NPROCESSORS_ONLN)
jobs=$(( kb / 1024 / 1000 / 6 ))
[ "$jobs" -ge 1 ] || jobs=1
[ "$jobs" -le "$cores" ] || jobs=$cores
dune build ./theories
dune build -j "$jobs"
