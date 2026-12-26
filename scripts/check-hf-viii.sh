#!/usr/bin/env bash
# Separate interpreters keep the two experiments' module namespaces apart.
set -euo pipefail
cd "$(dirname "$0")/../experiments/hf-viii"
python3 -B -m unittest discover -s .
cd streams
python3 -B -m unittest discover -s .
python3 -B proxy_check.py
python3 -B server_selftest.py
cd ../cache
python3 -B -m unittest discover -s .
