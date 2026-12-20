# Build the VST proofs.  Run inside `nix develop .#vst` after ./setup.sh.
# TIMECMD (CI: scripts/vst/time.sh) wraps each coqc call to time it.
TIMECMD ?=
DEPS := _deps
CC_DIR := $(DEPS)/inst/lib/compcert/coq
VST_DIR := $(DEPS)/VST
FLAGS := -Q $(CC_DIR)/lib compcert.lib -Q $(CC_DIR)/common compcert.common \
  -Q $(CC_DIR)/x86_64 compcert.x86_64 -Q $(CC_DIR)/x86 compcert.x86 \
  -Q $(CC_DIR)/cfrontend compcert.cfrontend -Q $(CC_DIR)/export compcert.export \
  -R $(CC_DIR)/flocq Flocq -R $(CC_DIR)/MenhirLib MenhirLib \
  -Q $(VST_DIR)/msl VST.msl -Q $(VST_DIR)/sepcomp VST.sepcomp -Q $(VST_DIR)/veric VST.veric \
  -Q $(VST_DIR)/zlist VST.zlist -Q $(VST_DIR)/floyd VST.floyd \
  -Q _build/fvhttp FvHttp -Q c CurlC -Q proofs CurlV

all: proofs/verif_strnum.vo proofs/verif_strparse.vo proofs/verif_clength.vo \
  proofs/verif_verify_header.vo proofs/verif_chunk.vo

# The model files are compiled again with this Rocq (9.2), from the same source.
_build/fvhttp/%.v: ../../theories/%.v
	mkdir -p _build/fvhttp && cp $< $@
_build/fvhttp/Bytes.vo: _build/fvhttp/Bytes.v
	$(TIMECMD) coqc $(FLAGS) $<
_build/fvhttp/CurlCore.vo: _build/fvhttp/CurlCore.v _build/fvhttp/Bytes.vo
	$(TIMECMD) coqc $(FLAGS) $<

c/curl.v: c/curl.c
	$(DEPS)/inst/bin/clightgen -normalize -o $@ $<
c/curl.vo: c/curl.v
	$(TIMECMD) coqc $(FLAGS) $<

proofs/verif_strnum.vo: proofs/verif_strnum.v c/curl.vo _build/fvhttp/CurlCore.vo
	$(TIMECMD) coqc $(FLAGS) $<
proofs/verif_strparse.vo: proofs/verif_strparse.v proofs/verif_strnum.vo
	$(TIMECMD) coqc $(FLAGS) $<
proofs/verif_clength.vo: proofs/verif_clength.v proofs/verif_strparse.vo
	$(TIMECMD) coqc $(FLAGS) $<

proofs/verif_verify_header.vo: proofs/verif_verify_header.v proofs/verif_strnum.vo
	$(TIMECMD) coqc $(FLAGS) $<
proofs/chunk_steps.vo: proofs/chunk_steps.v _build/fvhttp/CurlCore.vo
	$(TIMECMD) coqc $(FLAGS) $<
proofs/verif_chunk.vo: proofs/verif_chunk.v proofs/chunk_steps.vo proofs/verif_strparse.vo proofs/verif_verify_header.vo
	$(TIMECMD) coqc $(FLAGS) $<

clean:
	rm -rf _build proofs/*.vo proofs/*.glob proofs/.*.aux proofs/*.vok proofs/*.vos c/*.vo c/*.glob c/.*.aux *.vo *.glob .*.aux *.vok *.vos c/*.vok c/*.vos
.PHONY: all clean
