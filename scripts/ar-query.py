#!/usr/bin/env python3
"""The consumer interface of the asset registry, version 1 (AR-F12;
docs/ar-interface.md).

Other branches, scripts and reviewers read the registry through this
command, not through the registry files: the files may be reorganised, the
answers of this command may only grow.  Every answer is one JSON object

  {"interface": "ar/1", "version": "1.0.1", "command": ..., "as_of": <commit>, "data": {...}}

usage:
  ar-query.py asset ID          stage I to IV of one asset (= ar-final.py trace)
  ar-query.py claim ID          a claim: status, grade, conditions, evidence
  ar-query.py evidence ID       an evidence record: lifecycle, relations, assets
  ar-query.py assumption ID     an assumption node: its claim and the assets using it
  ar-query.py conclusion ID     one of the four kinds of research conclusion
  ar-query.py list KIND         ids of a kind: asset claim evidence assumption conclusion conflict
  ar-query.py boundary          what the evidence does not reach (AR-F11)
  ar-query.py matrix            the coverage matrix (AR-F08)
  ar-query.py status            counts and the gate of this tree
  --root DIR                    use the tree under DIR

The commands, their keys, the id patterns and the file schemas are listed
in registry/interface.json; scripts/ar-final.py compat --base REV fails when
any of them is removed or changed without a new major version.
"""
import argparse, collections, importlib.util, json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
INTERFACE, VERSION = "ar/1", "1.0.1"


def _final():
    spec = importlib.util.spec_from_file_location("ar_final", os.path.join(HERE, "ar-final.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def as_of(root):
    r = subprocess.run(["git", "-C", root, "rev-parse", "--short", "HEAD"], capture_output=True, text=True)
    return r.stdout.strip() or None


def run(S, cmd, arg=None):
    F = sys.modules.get("ar_final") or _final()
    if cmd in ("asset", "claim", "evidence", "assumption", "conclusion"):
        pools = {"asset": S.reg, "claim": S.snap["claims"], "evidence": S.snap["evidence"],
                 "assumption": S.snap["assumptions"], "conclusion": S.cons}
        if arg not in pools[cmd]:
            raise KeyError(f"{cmd} {arg} is not registered")
        data = F.trace(S, arg)
    elif cmd == "list":
        pools = {"asset": S.reg, "claim": S.snap["claims"], "evidence": S.snap["evidence"], "assumption": S.snap["assumptions"],
                 "conclusion": S.cons, "conflict": S.snap["conflicts"]}
        if arg not in pools:
            raise KeyError(f"list takes one of {sorted(pools)}")
        data = {"kind": arg, "ids": sorted(pools[arg])}
    elif cmd == "boundary":
        data = F.boundary(S)
    elif cmd == "matrix":
        rows, fs = F.audit(S)
        data = {"rows": rows, "findings": fs}
    elif cmd == "status":
        cs = collections.Counter(c["status"] for c in S.snap["claims"].values())
        fs = S.findings
        data = {"assets": len(S.reg), "claims": len(S.snap["claims"]), "evidence": len(S.snap["evidence"]),
                "conflicts": len(S.snap["conflicts"]), "conclusions": len(S.cons),
                "claim_status": dict(cs), "gate": F.gate_of(fs)}
    else:
        raise KeyError(f"unknown command {cmd}")
    return {"interface": INTERFACE, "version": VERSION, "command": cmd, "as_of": as_of(S.root), "data": data}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["asset", "claim", "evidence", "assumption", "conclusion", "list", "boundary", "matrix", "status"])
    ap.add_argument("arg", nargs="?")
    ap.add_argument("--root", default=ROOT)
    a = ap.parse_args()
    F = _final()
    sys.modules["ar_final"] = F
    S = F.State(a.root)
    try:
        out = run(S, a.cmd, a.arg)
    except KeyError as ex:
        print(json.dumps({"interface": INTERFACE, "version": VERSION, "command": a.cmd, "error": str(ex).strip("'\"")}, ensure_ascii=False))
        return 2
    print(json.dumps(out, ensure_ascii=False, indent=1, default=list))
    return 0


if __name__ == "__main__":
    sys.exit(main())
