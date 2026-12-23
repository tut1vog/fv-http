#!/usr/bin/env bash
# `dune build` within the machine's memory: four files of
# implementations/nginx/bridge at once do not fit in 16 GB.
#   theories/                             under 1 GB a file   every core
#   bridge/ without the connection model  up to 5.3 GB        a job for every 6 GB
#   what loads bridge/PCNgxConn           8 to 10 GB          a job for every 12 GB
# Run inside `nix develop`.
set -euo pipefail
cd "$(dirname "$0")/.."
# the hook that keeps unchecked content from being pushed to main (CONTRIBUTING.md)
if [ -z "${CI:-}" ] && [ -z "$(git config core.hooksPath || true)" ]; then git config core.hooksPath scripts/hooks || true; fi
kb=$(awk '/^MemTotal/ { print $2 }' /proc/meminfo 2>/dev/null || true)
[ -n "$kb" ] || kb=$(( $(sysctl -n hw.memsize 2>/dev/null || echo 17179869184) / 1024 ))
jobs() {        # one for every $1 GB, at least one, at most one a core
  local n=$(( kb / 1000000 / $1 )) cores
  cores=$(getconf _NPROCESSORS_ONLN)
  [ "$n" -ge 1 ] || n=1
  [ "$n" -le "$cores" ] || n=$cores
  echo "$n"
}
light=$(python3 - <<'PY'
import importlib.util
spec = importlib.util.spec_from_file_location("check_axioms", "scripts/check-axioms.py")
ca = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ca)
bridge = "implementations/nginx/bridge"
clo = ca.closures(ca.requires(".", {m: bridge for m in ca.sources(".", bridge)}))
print(*(f"{bridge}/{m}.vo" for m in sorted(clo) if "PCNgxConn" not in clo[m]))
PY
)
dune build ./theories
# shellcheck disable=SC2086
dune build -j "$(jobs 6)" $light
dune build -j "$(jobs 12)"
