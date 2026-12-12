# HTTP Garden origin image for the fv-http executable spec.
# Build context: this directory after ./vendor.sh (it needs src/).
# The image does not need http-garden-soil's sanitizer toolchain: the server is
# OCaml extracted from the Rocq spec.
FROM debian:trixie-slim

ENV DEBIAN_FRONTEND='noninteractive'
RUN apt -y update \
 && apt -y install --no-install-recommends ocaml-nox ocaml-findlib libzarith-ocaml-dev \
 && rm -rf /var/lib/apt/lists/*

WORKDIR /app
COPY src/ /app/src/
RUN cd /app/src \
 && ocamlfind ocamlopt -package zarith,unix -linkpkg \
      Http_spec.mli Http_spec.ml fvh_common.ml fvh_server.ml -o /app/fvh_server

# PROFILE: strict, lenient, or an integer 0..2097151 whose bit i turns on flag i
# (flag order: flag_names in fvh_common.ml).
ARG PROFILE=strict
ENV PROFILE=${PROFILE}
CMD ["/bin/sh", "-c", "exec /app/fvh_server 80 \"$PROFILE\""]
