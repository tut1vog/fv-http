# VST proofs of HAProxy v3.5.0 C code against the fv-http models.
# Toolchain: NIXPKGS_ALLOW_UNFREE=1 nix develop --impure .#haproxy   (CompCert is non-free)
# Build:     make
CLIGHTGEN ?= clightgen
CLIGHT := theories/Clight/hap_chunk.v theories/Clight/hap_chunk_nogoto.v theories/Clight/hap_clen_nogoto.v

FVHTTP := $(shell grep '^_fvhttp/' _CoqProject)

all: $(CLIGHT) $(FVHTTP) Makefile.coq
	$(MAKE) -f Makefile.coq
	sh scripts/check-assumptions.sh

theories/Clight/%.v: c/%.c
	mkdir -p theories/Clight
	$(CLIGHTGEN) -normalize -o $@ $<

# The fv-http model, compiled here with this toolchain's Rocq (9.1.1).
_fvhttp/%.v: ../../theories/%.v
	mkdir -p _fvhttp
	cp $< $@

Makefile.coq: _CoqProject
	rocq makefile -f _CoqProject -o Makefile.coq

clean:
	if [ -f Makefile.coq ]; then $(MAKE) -f Makefile.coq clean; fi
	rm -rf Makefile.coq Makefile.coq.conf $(CLIGHT) _fvhttp

.PHONY: all clean
