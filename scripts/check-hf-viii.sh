#!/usr/bin/env bash
# Separate interpreters keep the experiments' module namespaces apart.
set -euo pipefail
cd "$(dirname "$0")/../experiments/hf-viii"
bash reproduce-all.sh
python3 -B -m unittest discover -s .
cd streams
python3 -B -m unittest discover -s .
python3 -B proxy_check.py
python3 -B server_selftest.py
python3 -B client_flow.py
python3 -B server_flow.py
python3 -B proxy_flow.py
python3 -B client_authority.py
python3 -B server_authority.py
python3 -B proxy_authority.py
python3 -B proxy_connect.py
python3 -B server_connect.py
python3 -B client_store_selftest.py
python3 -B server_store_selftest.py
python3 -B client_trail_selftest.py
python3 -B server_trail_selftest.py
python3 -B proxy_trail_selftest.py
PYTHONPATH=../cache python3 -B proxy_store_selftest.py
python3 -B client_session_selftest.py
python3 -B server_session_selftest.py
PYTHONPATH=../cache python3 -B proxy_session_selftest.py
python3 -B client_ranges_selftest.py
python3 -B server_ranges_selftest.py
PYTHONPATH=../cache python3 -B proxy_ranges_selftest.py
python3 -B client_drain_selftest.py
python3 -B server_drain_selftest.py
python3 -B proxy_drain_selftest.py
python3 -B client_cancel_selftest.py
python3 -B server_cancel_selftest.py
python3 -B proxy_cancel_selftest.py
python3 -B client_service_selftest.py
python3 -B server_service_selftest.py
PYTHONPATH=../cache python3 -B proxy_service_selftest.py
python3 -B client_accept_selftest.py
python3 -B server_accept_selftest.py
PYTHONPATH=../cache python3 -B proxy_accept_selftest.py
python3 -B check_service.py
cd ../cache
python3 -B proxy_clock.py
python3 -B -m unittest discover -s .
cd ../handoff
python3 -B -m unittest test_exchange
python3 -B test_assess.py
cd ../qpack
python3 -B -m unittest discover -s .
cd ../hpack
python3 -B -m unittest discover -s .
cd ../duplex
python3 -B -m unittest discover -s .
cd ../early
python3 -B -m unittest discover -s .
python3 -B client_selftest.py
python3 -B server_selftest.py
python3 -B proxy_selftest.py
