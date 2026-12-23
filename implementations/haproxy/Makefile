# VST proofs of HAProxy v3.5.0 C code against the implementation semantics of model/.
# Toolchain: NIXPKGS_ALLOW_UNFREE=1 nix develop --impure .#haproxy   (CompCert is non-free)
# Build:     make             (the semantics' proofs, then the candidate adapter)
#            make semantics   (only the first: fv-http is not loaded, not even copied)
CLIGHTGEN ?= clightgen
CLIGHT := theories/Clight/hap_chunk.v theories/Clight/hap_chunk_nogoto.v theories/Clight/hap_clen_nogoto.v

MODEL := $(shell grep '^_model/' _CoqProject.semantics)
FVHTTP := $(shell grep '^_fvhttp/' _CoqProject)
BRIDGE := $(shell grep '^_bridge/' _CoqProject)

all: semantics $(FVHTTP) $(BRIDGE) Makefile.coq
	$(MAKE) -f Makefile.coq
	sh scripts/check-assumptions.sh

# Its load path has no FvHttp and no FvHapBridge, so a file that cites one fails here.
semantics: $(CLIGHT) $(MODEL) Makefile.semantics
	$(MAKE) -f Makefile.semantics
	sh scripts/check-assumptions.sh semantics

theories/Clight/%.v: c/%.c
	mkdir -p theories/Clight
	$(CLIGHTGEN) -normalize -o $@ $<

# model/ and bridge/ are dune libraries of the repository's own Rocq version, and
# _fvhttp/ is the fv-http model: all three are compiled here with this
# toolchain's Rocq (9.1.1), from copies.
_model/%.v: model/%.v
	mkdir -p _model
	cp $< $@

_bridge/%.v: bridge/%.v
	mkdir -p _bridge
	cp $< $@

_fvhttp/%.v: ../../theories/%.v
	mkdir -p _fvhttp
	cp $< $@

Makefile.coq: _CoqProject
	rocq makefile -f _CoqProject -o Makefile.coq

Makefile.semantics: _CoqProject.semantics
	rocq makefile -f _CoqProject.semantics -o Makefile.semantics

clean:
	if [ -f Makefile.coq ]; then $(MAKE) -f Makefile.coq clean; fi
	rm -rf Makefile.coq Makefile.coq.conf Makefile.semantics Makefile.semantics.conf $(CLIGHT) _model _bridge _fvhttp

.PHONY: all semantics clean
