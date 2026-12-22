#!/usr/bin/env python3
"""EV-F08 (docs/ev-protocol-v5.md section 6): proof-term dependencies of the
nginx composition theorems and the seven bridge theorems, as the kernel
sees them.

For each root, `Print All Dependencies` lists every constant the kernel
reaches through transparent bodies and opaque proofs.  This script records,
per root:

  - which watched lemmas (the seven bridges, the caller compositions, the
    refinement lemmas of scripts/impl-deps.py) are reached;
  - which NginxFV modules (the pure models that the VST proofs are about)
    are reached;
  - how many constants of each top-level namespace are reached, and whether
    any constant of a VST or CompCert-Clight namespace is reached.

The VST proofs are compiled by another Rocq (9.1.1) and are not on the load
path of this one, so "no VST constant" is structural; the record says so
instead of presenting it as a finding about the proof.

The result is compared with evidence/ev/term-deps.json (--check, CI) or
printed (--print).  Run after `dune build implementations/nginx/bridge`,
inside `nix develop`.
"""
import json, pathlib, re, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent
root = here.parent
src = (here / "impl-deps.py").read_text()
ns = {"__file__": str(here / "impl-deps.py")}
exec(src.split("DECL = ")[0], ns)
WATCH = sorted(set(ns["USED"]) | set(ns["UNUSED"]) |
               {"impl_chain_secure", "impl_no_smuggle", "creach_jreach", "h1_chain_secure", "c_req"})

BRIDGES = ["BridgeReqLine.reqline_bridge", "BridgeHeaders.headers_bridge", "BridgeChunked.chunked_bridge",
           "BridgePrh.prh_bridge", "BridgeHost.validate_host_bridge",
           "BridgeProxyRequest.create_request_bridge", "BridgeConn.conn_bridge"]
ROOTS = ["ImplSecure.impl_no_smuggle", "ImplSecure.impl_chain_secure", "ImplSecure.impl_sat"] + BRIDGES

FLAGS = ["-R", "_build/default/theories", "FvHttp", "-R", "_build/default/implementations/nginx/model", "NginxFV",
         "-R", "_build/default/common/compcert", "compcert.lib", "-R", "_build/default/implementations/nginx/bridge", "FvNgxBridge"]
# Load only the roots' own modules (their dependencies come with them).
# Requiring every bridge module also loaded P3NgxChain, PESNgx* and PCFinal,
# about 14 GB together, and the CI runner was killed (exit 143).
MODS = sorted({r.split(".")[0] for r in ROOTS})
SEP = re.compile(r"Corelib\.Init\.Datatypes\.tt\s*:\s*Corelib\.Init\.Datatypes\.unit\s*")
# An entry is a constant's name at the start of a line followed by " :".
# Rocq puts the type on the same line when it fits and on the next lines
# otherwise; ENTRY takes both.  ENTRY_ALONE is the narrower pattern that
# scripts/impl-deps-term.py uses (name alone on its line); the record keeps
# both counts so the difference is visible.
ENTRY = re.compile(r"^([A-Za-z_][A-Za-z0-9_'.]*) :(?: |$)", re.M)
ENTRY_ALONE = re.compile(r"^([A-Za-z_][A-Za-z0-9_'.]*) :$", re.M)


def rocq(cmds):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "EvDeps.v"
        f.write_text("From FvNgxBridge Require " + " ".join(MODS) + ".\n"
                     "Set Printing Fully Qualified.\nSet Printing Width 100000.\n" + cmds)
        r = subprocess.run(["rocq", "compile", *FLAGS, str(f)], cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout + r.stderr)
            sys.exit(2)
        return r.stdout


# Rocq prints a constant reached through a module alias under the alias's
# path: with `Module C := NginxFV.SpecChunked.` in BridgeChunked.v, the
# constant NginxFV.SpecChunked.chunked is listed as
# FvNgxBridge.BridgeChunked.C.chunked (`Locate` gives the real name).
# ALIASES maps each alias path back to the module it names.
ALIAS = re.compile(r"^\s*Module\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*([A-Za-z_][A-Za-z0-9_'.]*?)\.\s*$", re.M)
ALIASES = {}
for p in (root / "implementations" / "nginx" / "bridge").glob("*.v"):
    for a, target in ALIAS.findall(p.read_text()):
        ALIASES[f"FvNgxBridge.{p.stem}.{a}."] = target + "."


def resolve(c):
    for _ in range(4):  # an alias may name another alias
        for pre, target in ALIASES.items():
            if c.startswith(pre):
                c = target + c[len(pre):]
                break
        else:
            return c
    return c


def compute():
    out = rocq("".join(f"Print All Dependencies FvNgxBridge.{r}.\nCheck Corelib.Init.Datatypes.tt.\n" for r in ROOTS))
    parts = SEP.split(out)
    if len(parts) != len(ROOTS) + 1:
        sys.exit(f"error: could not split the output of {len(ROOTS)} Print All Dependencies commands")
    res = {}
    for r, part in zip(ROOTS, parts):
        if "Opaque constants:" not in part and "Transparent constants:" not in part:
            sys.exit(f"error: no constants listed for {r}")
        raw = set(ENTRY.findall(part))
        cs = {resolve(c) for c in raw}
        alone = set(ENTRY_ALONE.findall(part))
        top = {}
        for c in cs:
            t = c.split(".", 1)[0]
            top[t] = top.get(t, 0) + 1
        short = {c.rsplit(".", 1)[1] for c in cs if c.startswith(("FvNgxBridge.", "FvHttp."))}
        res[r] = {
            "watched_reached": sorted(w for w in WATCH if w in short),
            "bridges_reached": sorted(b for b in BRIDGES if b.rsplit(".", 1)[1] in short),
            "nginxfv_modules": sorted({c.split(".")[1] for c in cs if c.startswith("NginxFV.")}),
            "namespaces": dict(sorted(top.items())),
            "vst_or_clight_reached": any(c.startswith(("VST.", "compcert.cfrontend.", "compcert.common.")) for c in cs),
            "diagnostics": {"entries": len(raw), "entries_name_alone": len(alone),
                            "printed_through_alias": sum(1 for c in raw if resolve(c) != c),
                            "nginxfv_without_alias_resolution": sorted({c.split(".")[1] for c in raw if c.startswith("NginxFV.")})},
        }
    return {"roots": res, "watch": WATCH}


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "--print"
    got = compute()
    if mode == "--print":
        print(json.dumps(got, ensure_ascii=False, indent=1))
        return 0
    path = root / (sys.argv[2] if len(sys.argv) > 2 else "evidence/ev/term-deps.json")
    if not path.exists():
        print(json.dumps(got, ensure_ascii=False, indent=1))
        sys.exit(f"error: {path} missing; the output above is what this build gives")
    want = json.loads(path.read_text())
    bad = 0
    for r in ROOTS:
        w, g = want.get("roots", {}).get(r), got["roots"][r]
        if w is None:
            print(f"error: {r} not recorded in {path.name}")
            bad += 1
            continue
        # namespace counts move with unrelated library changes; the
        # recorded verdicts are the lists and the VST flag
        for k in ("watched_reached", "bridges_reached", "nginxfv_modules", "vst_or_clight_reached"):
            if w.get(k) != g[k]:
                print(f"error: {r}.{k}: recorded {w.get(k)}, the kernel gives {g[k]}")
                bad += 1
    if bad:
        print(json.dumps(got, ensure_ascii=False, indent=1))
        return 1
    print(f"ev-term-deps: {len(ROOTS)} roots agree with {path.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
