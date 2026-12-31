#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/closed-lib.sh
dir=experiments/iv-o606
if grep -nE '\b(Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' "$dir/Loan.v"; then
  exit 1
fi
dune build "$dir/Loan.vo"
tmp=$(mktemp -d)
{
  echo 'From IVLoans Require Loan.'
  python3 - <<'PY'
import re
s = open('experiments/iv-o606/Loan.v').read()
module = ''
for line in s.splitlines():
    if line == 'Module Busy.': module = 'Busy.'
    if line == 'End Busy.': module = ''
    m = re.match(r'(Lemma|Theorem|Example) (\w+)', line)
    if m: print('Print Assumptions IVLoans.Loan.' + module + m[2] + '.')
PY
} > "$tmp/CheckLoans.v"
# This small independent library is audited even when the broad CI audit is used.
unset CLOSED_BY
check_closed 'buffer loans' "$tmp/CheckLoans.v" -Q _build/default/experiments/iv-o606 IVLoans
finish_checks
