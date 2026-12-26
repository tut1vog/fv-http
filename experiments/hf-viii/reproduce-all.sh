#!/usr/bin/env bash
# Rebuild every experiment input from frozen/inputs.tar.xz and check its
# digests. Needs neither Git history nor the current theories/.
# The trees are removed afterwards unless KEEP=1.
set -euo pipefail
cd "$(dirname "$0")"
python3 -B frozen/freeze.py verify > /dev/null
base=$(mktemp -d)
[ "${KEEP:-0}" = 1 ] || trap 'rm -rf "$base"' EXIT
jobs=("streams/reproduce.sh" "cache/reproduce.sh" "early/reproduce.sh"
      "duplex/restore.sh" "restore.sh handoff" "restore.sh qpack" "restore.sh hpack")
pids=()
for i in "${!jobs[@]}"; do
  mkdir "$base/$i"
  # shellcheck disable=SC2086
  TMPDIR=$base/$i bash ${jobs[$i]} > "$base/$i.log" 2>&1 & pids+=($!)
done
bad=0
for i in "${!jobs[@]}"; do
  if wait "${pids[$i]}"; then echo "ok: ${jobs[$i]}"
  else bad=1; echo "FAILED: ${jobs[$i]}" >&2; tail -5 "$base/$i.log" >&2; fi
done
[ "${KEEP:-0}" = 1 ] && echo "kept in $base"
exit "$bad"
