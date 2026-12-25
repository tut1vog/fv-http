# Clight-level proofs of HAProxy v3.5.0 h1_headers_to_hdr_list.
# Toolchain: Rocq 9.1.1 and CompCert 3.18 (clightgen and its Rocq library);
# VST is not used.  NIXPKGS_ALLOW_UNFREE=1 nix develop --impure .#haproxy (root flake)
CLIGHTGEN ?= clightgen
# The interface library of the implementation semantics, compiled here from a copy.
MODEL := $(shell grep '^_model/' _CoqProject)
# bridge/ compares the label machine with the fv-http reference reader: the
# files of theories/ it reads, and the statements shared with ../bridge.
FVHTTP := $(shell grep '^_fvhttp/' _CoqProject)
BRIDGE := $(shell grep '^_bridge/' _CoqProject)

all: Clight/hap_h1.v $(MODEL) $(FVHTTP) $(BRIDGE) Makefile.coq
	$(MAKE) -f Makefile.coq
	sh ../scripts/check-assumptions-h1.sh

Clight/hap_h1.v: ../c/hap_h1.c
	cd Clight && $(CLIGHTGEN) -normalize -fstruct-passing -o hap_h1.v ../../c/hap_h1.c

_model/%.v: ../model/%.v
	mkdir -p _model
	cp $< $@

_fvhttp/%.v: ../../../theories/%.v
	mkdir -p _fvhttp
	cp $< $@

_bridge/%.v: ../bridge/%.v
	mkdir -p _bridge
	cp $< $@

Makefile.coq: _CoqProject
	rocq makefile -f _CoqProject -o Makefile.coq

clean:
	if [ -f Makefile.coq ]; then $(MAKE) -f Makefile.coq clean; fi
	rm -rf Makefile.coq Makefile.coq.conf _model _fvhttp _bridge

.PHONY: all clean
