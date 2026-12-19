#!/usr/bin/env bash
# Build the VST toolchain into implementations/curl/_deps: CompCert 3.18 (its Rocq library and
# clightgen; INRIA non-commercial licence) and VST 2.17, against Rocq 9.2.
# Run inside `nix develop .#vst`.  Takes about an hour.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
deps=$here/_deps
mkdir -p "$deps"; cd "$deps"
if [ ! -d CompCert ]; then
  git clone -q https://github.com/AbsInt/CompCert.git
  (cd CompCert && git checkout -q v3.18 && git cherry-pick -n 8135de0cc006f094e4a96aff9bb76cf716c9065a)
fi
if [ ! -x "$deps/inst/bin/clightgen" ]; then
  (cd CompCert && ./configure -clightgen -install-coqdev -ignore-coq-version \
      -prefix "$deps/inst" -coqdevdir "$deps/inst/lib/compcert/coq" x86_64-linux \
   && make -j"$(nproc)" && make install)
fi
if [ ! -d VST ]; then
  git clone -q --depth 1 --branch v2.17 https://github.com/PrincetonUniversity/VST.git
fi
(cd VST && make -j"$(nproc)" IGNORECOMPCERTVERSION=true COMPCERT=inst_dir COMPCERT_INST_DIR="$deps/inst/lib/compcert/coq" FLOCQ=bundled veric/version.vo floyd)
echo "VST ready"
