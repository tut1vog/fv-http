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
# CHECK_PART=I/N (CI only) runs only every N-th shard, counting shards
# across all files in the order queued, starting with the I-th (1-based);
# the N jobs I=1..N together run every shard once.  Each shard is checked
# on its own (every Print in it answered "Closed"), so a file's check is
# the same whether its shards ran in one job or in several.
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
CHECK_JOBS=${CHECK_JOBS:-$(nproc)}
CLOSED_SHARD=${CLOSED_SHARD:-40}
CHECK_PART=${CHECK_PART:-1/1}
part_i=$(( ${CHECK_PART%/*} - 1 )) part_n=${CHECK_PART#*/} check_seq=0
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
    if [ $(( check_seq++ % part_n )) -ne "$part_i" ]; then echo skip > "$shard.status"; continue; fi
    awk -v k="$k" -v c="$CLOSED_SHARD" \
      '/^Print Assumptions/ { if (int(i++ / c) == k) print; next } { print }' "$file" > "$shard"
    if [ "${CHECK_ALONE:-0}" = 1 ]; then
      wait
      s=0; rocq c "$@" "$shard" > "$shard.log" 2>&1 || s=$?; echo "$s" > "$shard.status"
      continue
    fi
    while [ "$(jobs -rp | wc -l)" -ge "$CHECK_JOBS" ]; do wait -n || true; done
    { s=0; rocq c "$@" "$shard" > "$shard.log" 2>&1 || s=$?; echo "$s" > "$shard.status"; } &
  done
}

finish_checks() {
  wait
  local i k fail=0 bad want n base sh ran w c
  for i in "${!check_files[@]}"; do
    base=${check_files[$i]%.v}
    want=0 n=0 bad=0 ran=0
    for ((k = 0; k < check_shards[i]; k++)); do
      sh="${base}_s$k.v"
      [ "$(cat "$sh.status")" != skip ] || continue
      ran=$((ran + 1))
      w=$(grep -c '^Print Assumptions' "$sh" || true)
      c=$(grep -c 'Closed under the global context' "$sh.log" || true)
      want=$((want + w)) n=$((n + c))
      if [ "$(cat "$sh.status")" -ne 0 ] || [ "$c" -ne "$w" ]; then
        cat "$sh.log" >&2; bad=1
      fi
    done
    [ "$ran" -gt 0 ] || continue
    if [ "$bad" -ne 0 ]; then
      echo "error: expected $want assumption-free ${check_labels[$i]} theorems, got $n" >&2
      fail=1
    elif [ "$ran" -lt "${check_shards[$i]}" ]; then
      echo "ok: $n ${check_labels[$i]} theorems closed under the global context ($ran of ${check_shards[$i]} shards; CHECK_PART=$CHECK_PART)"
    else
      echo "ok: $n ${check_labels[$i]} theorems closed under the global context"
    fi
  done
  return $fail
}
