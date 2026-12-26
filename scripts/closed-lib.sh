# Sourced by check-assumptions.sh and the check-*.sh of the research lines.
#
# check_closed LABEL FILE.v ROCQ-ARGS...  queues FILE.v, a file of Require
#   lines and `Print Assumptions` lines.  The Print lines are cut into
#   shards of $CLOSED_SHARD (default 40); every shard keeps all the other
#   lines in their places, so each Print still follows exactly the
#   Requires it followed in FILE.v.  The shards are compiled in the
#   background, at most $CHECK_JOBS (default online CPU count) at a time.
# finish_checks  waits for every shard and then, file by file in the
#   order queued, fails unless every Print of the file answered "Closed
#   under the global context" and every shard compiled.  It prints
#   "ok: N LABEL theorems closed under the global context" for each file.
#
# CLOSED_BY=check-axioms (CI) does not run the Print Assumptions one by one:
#   scripts/check-axioms.py, in its own CI job of the same run, checks every
#   constant of theories/ and implementations/nginx/bridge in a few walks.
#   finish_checks then only checks, with check-axioms.py --covers, that every
#   name queued is one of those constants, so a renamed or deleted theorem
#   still fails here.
#
# CHECK_ALONE=1 check_closed ...  runs that file's shards alone: it first
#   waits for every shard already running, then compiles its own shards
#   one at a time in the foreground, so no other shard runs beside them.
#   Use it for a file whose Requires load a large closure (the nginx
#   connection model with P3 or HAProxy: about 9 GB per process), which
#   beside other heavy shards exhausts a CI runner's memory.
#
# Loading the libraries takes about a second; the Print Assumptions
# themselves are the cost, so sharding checks the same theorems in the
# same contexts, side by side instead of one after another.
CHECK_JOBS=${CHECK_JOBS:-$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)}
CLOSED_SHARD=${CLOSED_SHARD:-40}
check_dirs=() check_labels=() check_files=() check_shards=()
trap 'if (( ${#check_dirs[@]} )); then rm -rf "${check_dirs[@]}"; fi' EXIT

check_closed() {
  local label=$1 file=$2; shift 2
  if [ "${CLOSED_BY:-}" = check-axioms ]; then
    check_dirs+=("$(dirname "$file")") check_labels+=("$label") check_files+=("$file")
    return 0
  fi
  local base=${file%.v} np ns k shard
  np=$(grep -c '^Print Assumptions' "$file" || true)
  ns=$(( (np + CLOSED_SHARD - 1) / CLOSED_SHARD )); [ "$ns" -ge 1 ] || ns=1
  check_dirs+=("$(dirname "$file")") check_labels+=("$label") check_files+=("$file") check_shards+=("$ns")
  for ((k = 0; k < ns; k++)); do
    shard="${base}_s$k.v"
    awk -v k="$k" -v c="$CLOSED_SHARD" \
      '/^Print Assumptions/ { if (int(i++ / c) == k) print; next } { print }' "$file" > "$shard"
    if [ "${CHECK_ALONE:-0}" = 1 ]; then
      wait
      s=0; rocq c "$@" "$shard" > "$shard.log" 2>&1 || s=$?; echo "$s" > "$shard.status"
      continue
    fi
    while [ "$(jobs -rp | wc -l)" -ge "$CHECK_JOBS" ]; do
      # macOS ships Bash 3.2. Before 4.3, wait for the current batch
      # instead of spinning on the unsupported wait -n option.
      if ((BASH_VERSINFO[0] > 4 || (BASH_VERSINFO[0] == 4 && BASH_VERSINFO[1] >= 3))); then
        wait -n || true
      else
        wait || true
      fi
    done
    { s=0; rocq c "$@" "$shard" > "$shard.log" 2>&1 || s=$?; echo "$s" > "$shard.status"; } &
  done
}

finish_checks() {
  if [ "${CLOSED_BY:-}" = check-axioms ]; then
    python3 scripts/check-axioms.py --covers "${check_files[@]}"
    return
  fi
  wait
  local i k fail=0 bad want n base sh w c
  for i in "${!check_files[@]}"; do
    base=${check_files[$i]%.v}
    want=0 n=0 bad=0
    for ((k = 0; k < check_shards[i]; k++)); do
      sh="${base}_s$k.v"
      w=$(grep -c '^Print Assumptions' "$sh" || true)
      c=$(grep -c 'Closed under the global context' "$sh.log" || true)
      want=$((want + w)) n=$((n + c))
      if [ "$(cat "$sh.status")" -ne 0 ] || [ "$c" -ne "$w" ]; then
        cat "$sh.log" >&2; bad=1
      fi
    done
    if [ "$bad" -ne 0 ]; then
      echo "error: expected $want assumption-free ${check_labels[$i]} theorems, got $n" >&2
      fail=1
    else
      echo "ok: $n ${check_labels[$i]} theorems closed under the global context"
    fi
  done
  return $fail
}
