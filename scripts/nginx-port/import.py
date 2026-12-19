#!/usr/bin/env python3
"""Import fv-nginx's HTTP results into implementations/nginx/ (docs/nginx-port.md).

usage: scripts/nginx-port/import.py FV_NGINX_CHECKOUT

One-shot tool, kept for the record and for re-syncing a later fv-nginx commit
before the port is frozen.  fv-http never needs fv-nginx to build: every file
this script writes is committed.  Layout it produces (paths under
implementations/nginx/):

  model/<F>.v            pure models (Stdlib / compcert.lib only), one copy
  proofs/_shared/<F>.v   VST-level files byte-identical in two or more units
  proofs/<unit>/<F>.v    files of one unit (incl. same-named files that differ)
  proofs/<unit>/result.json   the fv-nginx metadata, verbatim
  clight/<unit>/<F>.c    the C the Clight AST is generated from (clightgen)
  clight/<unit>/extract.sh    the verbatim-extraction script, where the unit has one
  difftest/<unit>/...    differential tests of the hand-written C copies
  units.tsv              unit -> every staged file: role, ported path, sha256
"""
import hashlib, json, os, re, shutil, subprocess, sys

UNITS = """
ngx_http_parse_request_line-proof-1.31.10
ngx_http_validate_host-proof
ngx_http_parse_header_line-proof-1.31.9
ngx_http_process_request_header-proof
ngx_http_parse_chunked-proof
ngx_http_proxy_create_request-proof
ngx_http_process_connection-proof
ngx_http_parse_status_line-proof-1.31.10
ngx_http_process_unique_header_line-proof
ngx_http_process_request_headers-proof
ngx_http_process_request_line-proof
ngx_http_read_request_header-proof
ngx_http_alloc_large_header_buffer-proof
ngx_http_request_body_chunked_filter-proof
""".split()

# Not ported: these need a real nginx build or reproduce behaviour on real
# software, which this project does not do (README, "不在真实环境复现").
SKIP = re.compile(r"(repro|findings/|scripts/linux\.sh$|status_line_upstream\.py$|status_line_callers\.sh$)")

def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()

def pure(path):
    src = open(path).read()
    reqs = re.findall(r"(?:From\s+(\S+)\s+)?Require(?:\s+(?:Import|Export))?\s+([^.]*)\.", src)
    for frm, mods in reqs:
        if frm in ("Stdlib", "compcert.lib"):
            continue
        if frm == "NginxFV" and all(m.startswith("Spec") for m in mods.split()):
            continue
        return False
    return True

def main():
    fv = os.path.abspath(sys.argv[1])
    here = os.path.dirname(os.path.abspath(__file__))
    out = os.path.normpath(os.path.join(here, "..", "..", "implementations", "nginx"))
    commit = subprocess.check_output(["git", "-C", fv, "rev-parse", "HEAD"], text=True).strip()
    for d in ("model", "proofs", "clight", "difftest"):
        shutil.rmtree(os.path.join(out, d), ignore_errors=True)
    # name -> {sha: [units]}
    seen = {}
    for u in UNITS:
        for f in sorted(os.listdir(f"{fv}/results/{u}/theories")):
            if f.endswith(".v"):
                seen.setdefault(f, {}).setdefault(sha(f"{fv}/results/{u}/theories/{f}"), []).append(u)
    rows = []
    def put(src, dst):
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        if not os.path.exists(dst):
            shutil.copyfile(src, dst)
    for u in UNITS:
        r = f"{fv}/results/{u}"
        for f in sorted(os.listdir(f"{r}/theories")):
            if not f.endswith(".v"):
                continue
            src, h = f"{r}/theories/{f}", sha(f"{r}/theories/{f}")
            variants = seen[f]
            if f.startswith("Spec") and pure(src) and len(variants) == 1:
                role, dst = "model", f"model/{f}"
            elif len(variants) == 1 and len(variants[h]) > 1:
                role, dst = "shared", f"proofs/_shared/{f}"
            else:
                role, dst = "unit", f"proofs/{u}/{f}"
            put(src, f"{out}/{dst}")
            rows.append((u, role, f"theories/{f}", dst, h))
        put(f"{r}/result.json", f"{out}/proofs/{u}/result.json")
        rows.append((u, "meta", "result.json", f"proofs/{u}/result.json", sha(f"{r}/result.json")))
        for sub in ("c", "scripts", "tests"):
            if not os.path.isdir(f"{r}/{sub}"):
                continue
            for f in sorted(os.listdir(f"{r}/{sub}")):
                rel = f"{sub}/{f}"
                if SKIP.search(rel) or rel == "scripts/check.sh":
                    rows.append((u, "not-ported", rel, "-", sha(f"{r}/{rel}")))
                    continue
                if sub == "c":
                    role, dst = "c", f"clight/{u}/{f}"
                elif rel == "scripts/extract.sh":
                    role, dst = "extract", f"clight/{u}/extract.sh"
                else:
                    role, dst = "difftest", f"difftest/{u}/{rel}"
                put(f"{r}/{rel}", f"{out}/{dst}")
                rows.append((u, role, rel, dst, sha(f"{r}/{rel}")))
        rows.append((u, "replaced", "scripts/check.sh", "implementations/nginx/Makefile", sha(f"{r}/scripts/check.sh")))
    with open(f"{out}/units.tsv", "w") as fh:
        fh.write(f"# fv-nginx {commit}: every file of the {len(UNITS)} ported results.\n")
        fh.write("# role: model | shared | unit (staged into the unit's theories/ at build), c | extract (clight/),\n")
        fh.write("#   meta, difftest, not-ported (needs a real nginx build or reproduces behaviour), replaced.\n")
        fh.write("# sha256 is the file in fv-nginx; scripts/nginx-port/check-port.py checks the ported copy has it.\n")
        fh.write("unit\trole\tfv_nginx_path\tported_path\tsha256\n")
        for row in rows:
            fh.write("\t".join(row) + "\n")
    print(f"imported {len(UNITS)} units from fv-nginx {commit[:7]} into {out}")

main()
