#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
root=$PWD
./ref/build.sh --check
(
    case "$(rocq --version)" in
        *"version 9.1."*) cd _build/ref91/_build/default ;;
        *) cd _build/default ;;
    esac
    report="$root/_build/ref-assumptions.log"
    rocq repl -quiet -Q theories FvHttp < "$root/ref/Assumptions.v" > "$report" 2>&1
    want=$(grep -c '^Print Assumptions ' "$root/ref/Assumptions.v")
    got=$(grep -c 'Closed under the global context' "$report" || true)
    if [ "$got" -ne "$want" ] || grep -Eq 'Error:|Axioms:' "$report"; then
        cat "$report"
        exit 1
    fi
    printf '%s closed theorems\n' "$got"
)
python3 -B ref/test.py _build/ref-http
python3 -B ref/interop.py _build/ref-http
"${QUIC_PYTHON:-_build/ref-quic/bin/python}" -B ref/test_mux.py _build/ref-http
