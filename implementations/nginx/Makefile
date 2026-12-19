# implementations/nginx: VST proofs of nginx 1.31.10 HTTP code, ported from
# fv-nginx (docs/nginx-port.md).  Run inside `nix develop .#nginx`.
#   make            every unit (use -j N: one unit per job; each .v needs 1.5-2.5 GiB)
#   make U=<unit>   one unit
#   make summary    compare the audits with fv-nginx's (tools/check-audit.py)
#   make clean
# Units that cut their C from the release need NGINX_SRC (tools/nginx-src.sh);
# `make` fetches it when unset.
UNITS := $(shell awk -F'\t' '!/^\#/ && $$1 != "unit" {print $$1}' units.tsv | sort -u)
ifdef U
UNITS := $(U)
endif
NGINX_SRC ?= $(shell tools/nginx-src.sh)
export NGINX_SRC

.PHONY: all summary clean $(UNITS)
all: $(UNITS)
	@$(MAKE) --no-print-directory summary UNITS="$(UNITS)"

$(UNITS):
	@mkdir -p _build/logs
	@start=$$(date +%s); \
	if tools/build-unit.sh $@ > _build/logs/$@.log 2>&1; then st=pass; else st=fail; fi; \
	echo "$@	$$st	$$(( $$(date +%s) - start ))s	$$(tail -1 _build/logs/$@.log)" > _build/logs/$@.status; \
	cat _build/logs/$@.status; [ $$st = pass ] || tail -40 _build/logs/$@.log

summary:
	@cat $(UNITS:%=_build/logs/%.status) | tee _build/SUMMARY.tsv
	@python3 tools/check-audit.py _build/SUMMARY.tsv

clean:
	rm -rf _build
