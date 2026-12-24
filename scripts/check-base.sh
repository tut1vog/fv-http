#!/usr/bin/env bash
# The commit a run of checks.yml compares with: check-base.sh EVENT [BASE]
# prints BASE when given, a pull request's base (the first parent of the merge
# commit checked out), and for a full run main three days ago: an entry of a
# freeze changed in place shows only against an older commit, and three days
# cover what landed recently (every pull request is compared with its own base).
set -euo pipefail
if [ -n "${2:-}" ]; then echo "$2"
elif [ "$1" = pull_request ]; then git rev-parse HEAD^1
else git rev-list -1 --first-parent --before='3 days ago' HEAD
fi
