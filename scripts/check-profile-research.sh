#!/usr/bin/env bash
# Regression entry for the closed-source Profile research (BX09,
# docs/profile-research-summary.md section 9).  Runs, in order, the
# freeze, independence, dependency, README, axiom and vacuity checks that
# the Profile branch relies on, and prints one line per check.  Expects a
# built tree (`dune build`) inside `nix develop`.  --quick skips the two
# slowest checks (check-assumptions.sh and check-vacuous.py).  CI runs each
# check on its own; this script only runs them all locally in one go.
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
if [ "$quick" = 0 ]; then
  checks+=("scripts/check-assumptions.sh" "python3 scripts/check-vacuous.py")
fi

failed=0
for c in "${checks[@]}"; do
  log=$(mktemp)
  if $c >"$log" 2>&1; then
    printf 'ok    %s: %s\n' "$c" "$(grep -v '^\s*$' "$log" | tail -1)"
  else
    printf 'FAIL  %s\n' "$c"
    tail -20 "$log" | sed 's/^/      /'
    failed=$((failed + 1))
  fi
  rm -f "$log"
done
[ "$quick" = 1 ] && echo "skipped (--quick): scripts/check-assumptions.sh, python3 scripts/check-vacuous.py"
if [ "$failed" -gt 0 ]; then
  echo "$failed check(s) failed"
  exit 1
fi
echo "all Profile research checks passed"
