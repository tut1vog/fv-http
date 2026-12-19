#!/usr/bin/env bash
# Regression entry for the closed-source Profile research (BX09,
# docs/profile-research-summary.md section 9).  Runs, in order, the
# freeze, independence, dependency, README, axiom and vacuity checks that
# the Profile branch relies on, and prints one line per check.  Expects a
# built tree (`dune build`) inside `nix develop`.  --quick skips the two
# slowest checks (check-assumptions.sh and check-vacuous.py) and the
# assumption counts.  CI runs each check on its own; this script only runs
# them all locally in one go.
#
# At the end it writes a machine-readable summary (BX review P3) to
# _build/profile-research-audit.json: commit, Rocq version, manifest
# hashes, the status of each check, the Profile assumption counts, the
# skipped checks, and "complete", which is true only when nothing was
# skipped and everything passed.  Exit status: 0 when every run check
# passed (full or --quick); 1 when a check failed, an assumption count does
# not match, or the summary could not be written.  "complete" is false
# under --quick, with exit 0.
set -u
cd "$(dirname "$0")/.."

quick=0
[ "${1:-}" = "--quick" ] && quick=1

checks=(
  "python3 scripts/check-profile-v1.py"
  "python3 scripts/test_check_profile_v1.py"
  "python3 scripts/check-profile-v2.py"
  "python3 scripts/test_check_profile_v2.py"
  "python3 scripts/check-readme-theorems.py"
  "python3 scripts/check-indep.py"
  "python3 scripts/check-blind.py"
  "scripts/check-assurance.sh"
)
slow=("scripts/check-assumptions.sh" "python3 scripts/check-vacuous.py")
skipped=()
if [ "$quick" = 0 ]; then checks+=("${slow[@]}"); else skipped=("${slow[@]}"); fi

results=$(mktemp)
failed=0
for c in "${checks[@]}"; do
  log=$(mktemp)
  if $c >"$log" 2>&1; then st=ok; else st=fail; failed=$((failed + 1)); fi
  last=$(grep -v '^\s*$' "$log" | tail -1)
  if [ "$st" = ok ]; then
    printf 'ok    %s: %s\n' "$c" "$last"
  else
    printf 'FAIL  %s\n' "$c"; tail -20 "$log" | sed 's/^/      /'
  fi
  printf '%s\t%s\t%s\n' "$c" "$st" "$last" >>"$results"
  rm -f "$log"
done

# Assumption counts for the Profile blocks (CheckInfer, CheckBU).
counts=$(mktemp)
if [ "$quick" = 0 ]; then
  tmp=$(mktemp -d)
  b0="$PWD/_build/default"
  flags=(-R "$b0/theories" FvHttp -R "$b0/implementations/nginx/model" NginxFV
         -R "$b0/common/compcert" compcert.lib -R "$b0/implementations/nginx/bridge" FvNgxBridge)
  for b in CheckInfer CheckBU; do
    awk -v b="$b" '$0 ~ "cat > \"\\$tmp/"b".v\" <<.V."{f=1;next} f&&/^V$/{f=0} f' scripts/check-assumptions.sh >"$tmp/$b.v"
    total=$(grep -c '^Print Assumptions' "$tmp/$b.v")
    closed=$( (cd "$tmp" && rocq compile "${flags[@]}" "$b.v" 2>&1) | grep -c 'Closed under the global context')
    printf '%s\t%s\t%s\n' "$b" "$total" "$closed" >>"$counts"
  done
  rm -rf "$tmp"
fi

if [ "$quick" = 1 ]; then
  echo "skipped (--quick): ${skipped[*]}; this is not a complete audit"
fi

skipped_list=$(printf '%s|' ${skipped[@]+"${skipped[@]}"})
summary_ok=1
RESULTS="$results" COUNTS="$counts" SKIPPED="$skipped_list" FAILED="$failed" QUICK="$quick" python3 - <<'PY' || summary_ok=0
import hashlib, json, os, subprocess

def run(cmd):
    try:
        return subprocess.run(cmd, capture_output=True, text=True).stdout.strip()
    except OSError:
        return None

def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()

checks = []
for line in open(os.environ["RESULTS"]):
    name, status, last = line.rstrip("\n").split("\t", 2)
    checks.append({"check": name, "status": status, "last_line": last})
counts = {}
for line in open(os.environ["COUNTS"]):
    block, total, closed = line.split()
    counts[block] = {"print_assumptions": int(total), "closed": int(closed)}
skipped = [s for s in os.environ["SKIPPED"].split("|") if s]
failed = int(os.environ["FAILED"])
ok_counts = all(c["print_assumptions"] == c["closed"] for c in counts.values())
summary = {
    "commit": run(["git", "rev-parse", "HEAD"]),
    "dirty": bool(run(["git", "status", "--porcelain"])),
    "rocq": run(["rocq", "--version"]),
    "manifests": {m: sha(m) for m in ("docs/profile-v1-freeze.txt", "docs/profile-v2-freeze.txt")},
    "checks": checks,
    "assumptions": counts,
    "skipped": skipped,
    "complete": failed == 0 and not skipped and ok_counts and bool(counts),
}
os.makedirs("_build", exist_ok=True)
with open("_build/profile-research-audit.json", "w") as fh:
    json.dump(summary, fh, indent=2)
print("summary: _build/profile-research-audit.json (complete: %s)" % str(summary["complete"]).lower())
# A full run must have counted both blocks, each fully closed.
if os.environ["QUICK"] == "0" and (set(counts) != {"CheckInfer", "CheckBU"} or not ok_counts):
    for b, c in counts.items():
        print(f"assumption count mismatch in {b}: {c['closed']} closed of {c['print_assumptions']}")
    raise SystemExit("error: Profile assumption counts are incomplete or not all closed")
PY
rm -f "$results" "$counts"

# Exit status (BX review): 0 for a passed full or quick run; 1 for a failed
# check, an assumption count mismatch, or a summary that was not written.
if [ "$summary_ok" = 0 ]; then
  echo "error: audit summary failed (see above)"
  exit 1
fi
if [ "$failed" -gt 0 ]; then
  echo "$failed check(s) failed"
  exit 1
fi
if [ "$quick" = 1 ]; then
  echo "quick Profile research checks passed (incomplete audit)"
else
  echo "all Profile research checks passed"
fi
