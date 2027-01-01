#!/usr/bin/env python3
"""FS95: what a verdict of SD 2.2 is defined from.

For each root below, `Print All Dependencies` lists every constant the
kernel reaches from its definition (as scripts/impl-deps-term.py does for
proofs).  A list made by hand can miss one that is reached through
another; this cannot.  Inductive types are passed through and not listed,
so [TRPledge.Pledged] shows as [TRPledge.Bound_in].  The roots are the parts of the verdict, so the
table says which part a changed definition touches.

It exits 1 unless WANT holds: what is reached from each root, and what is
not.  The one that matters is that [FSGrammar.Bare] does not reach the
grammar of responses, and the verdict does.

Run after `dune build ./theories/FSGrammarNine.vo`, inside `nix develop`.
It takes a few seconds.  No job of CI runs it: run it when a file that
docs/fs-v-d.md lists has changed.
Usage: scripts/sd2-deps.py [--list ROOT]
"""
import re, subprocess, sys, tempfile, pathlib

top = pathlib.Path(__file__).resolve().parent.parent
GRAMMAR = ["HFOctets.RspOctets"]
PLEDGE = ["TRPledge.Bound_in"]
# root: (reached, not reached)
WANT = {
    "FSFinalNine.Final_viol": (GRAMMAR + PLEDGE + ["FSJoinGap.Opened", "TRMade3.Begun", "FSFinal.Early", "FSFinal.SentF"], []),
    "FSCandState.Viol": (GRAMMAR + PLEDGE, ["FSJoinGap.Opened"]),
    "FSCandState.Unsettled": (GRAMMAR, PLEDGE),
    "FSPledge.Desync0": (GRAMMAR, PLEDGE),
    "FSGrammar.Bare": ([], GRAMMAR + PLEDGE),
    "FSGrammar.Given_up": ([], GRAMMAR + PLEDGE),
    "FSGrammar.by_blank": ([], GRAMMAR + PLEDGE),
    "FSH3Side.side3o": (["FSJoinGap.Opened"], GRAMMAR + PLEDGE + ["TRMade3.Begun"]),
    "TRSides.side2": ([], GRAMMAR + PLEDGE),
}
ENTRY = re.compile(r"^FvHttp\.([A-Za-z_][A-Za-z0-9_'.]*) :", re.M)

def closures(roots):
    mark = "Check Corelib.Init.Datatypes.tt.\n"
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Deps.v"
        f.write_text("From FvHttp Require " + " ".join(sorted({r.split(".")[0] for r in roots})) + ".\n"
                     "Set Printing Fully Qualified.\nSet Printing Width 100000.\n"
                     + "".join(f"Print All Dependencies FvHttp.{r}.\n{mark}" for r in roots))
        r = subprocess.run(["rocq", "compile", "-R", "_build/default/theories", "FvHttp", str(f)], cwd=top, capture_output=True, text=True)
    if r.returncode:
        sys.exit(r.stdout[-2000:] + r.stderr)
    parts = re.split(r"^Corelib\.Init\.Datatypes\.tt\s*:.*$", r.stdout, flags=re.M)
    if len(parts) != len(roots) + 1:
        sys.exit(f"error: {len(parts) - 1} outputs for {len(roots)} roots")
    return {r: set(ENTRY.findall(p)) for r, p in zip(roots, parts)}

def main(argv):
    if argv[:1] == ["--list"]:
        for c in sorted(closures(argv[1:2])[argv[1]]):
            print(c)
        return 0
    got, bad = closures(list(WANT)), 0
    for r, (yes, no) in WANT.items():
        wrong = [f"does not reach {c}" for c in yes if c not in got[r]] + [f"reaches {c}" for c in no if c in got[r]]
        bad += len(wrong)
        print(f"{'FAIL' if wrong else 'ok'}  {r}: {len(got[r])} definitions" + "".join(f"\n      {w}" for w in wrong))
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
