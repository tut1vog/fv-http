# Sourced by check-assumptions.sh and check-assurance.sh.
#
# check_closed LABEL FILE.v ROCQ-ARGS...  queues FILE.v, a file of Require
#   lines and `Print Assumptions` lines.  The Print lines are cut into
#   shards of $CLOSED_SHARD (default 40); every shard keeps all the other
#   lines in their places, so each Print still follows exactly the
#   Requires it followed in FILE.v.  The shards are compiled in the
#   background, at most $CHECK_JOBS (default nproc) at a time.
# finish_checks  waits for every shard and then, file by file in the
#   order queued, fails unless every Print of the file answered "Closed
#   under the global context" and every shard compiled.  It prints
#   "ok: N LABEL theorems closed under the global context" for each file.
#
# Loading the libraries takes about a second; the Print Assumptions
# themselves are the cost, so sharding checks the same theorems in the
# same contexts, side by side instead of one after another.
CHECK_JOBS=${CHECK_JOBS:-$(nproc)}
CLOSED_SHARD=${CLOSED_SHARD:-40}
check_dirs=() check_labels=() check_files=() check_shards=()
trap 'rm -rf "${check_dirs[@]}"' EXIT

check_closed() {
  local label=$1 file=$2; shift 2
  local base=${file%.v} np ns k shard
  np=$(grep -c '^Print Assumptions' "$file" || true)
  ns=$(( (np + CLOSED_SHARD - 1) / CLOSED_SHARD )); [ "$ns" -ge 1 ] || ns=1
  check_dirs+=("$(dirname "$file")") check_labels+=("$label") check_files+=("$file") check_shards+=("$ns")
  for ((k = 0; k < ns; k++)); do
    shard="${base}_s$k.v"
    awk -v k="$k" -v c="$CLOSED_SHARD" \
      '/^Print Assumptions/ { if (int(i++ / c) == k) print; next } { print }' "$file" > "$shard"
    while [ "$(jobs -rp | wc -l)" -ge "$CHECK_JOBS" ]; do wait -n || true; done
    { s=0; rocq c "$@" "$shard" > "$shard.log" 2>&1 || s=$?; echo "$s" > "$shard.status"; } &
  done
}

finish_checks() {
  wait
  local i k fail=0 bad want n base
  for i in "${!check_files[@]}"; do
    base=${check_files[$i]%.v}
    want=$(grep -c '^Print Assumptions' "${check_files[$i]}" || true)
    n=0 bad=0
    for ((k = 0; k < check_shards[i]; k++)); do
      n=$(( n + $(grep -c 'Closed under the global context' "${base}_s$k.v.log" || true) ))
      [ "$(cat "${base}_s$k.v.status")" -eq 0 ] || bad=1
    done
    if [ "$bad" -ne 0 ] || [ "$n" -ne "$want" ]; then
      for ((k = 0; k < check_shards[i]; k++)); do cat "${base}_s$k.v.log" >&2; done
      echo "error: expected $want assumption-free ${check_labels[$i]} theorems, got $n" >&2
      fail=1
    else
      echo "ok: $n ${check_labels[$i]} theorems closed under the global context"
    fi
  done
  return $fail
}
