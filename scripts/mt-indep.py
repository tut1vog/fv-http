#!/usr/bin/env python3
"""MT03, MT05, MT09: source audit of independence, which no extensional
predicate can check (MTCriterion.ext_cannot_separate, MTNonVacuity.nv6_*).

Every root below is printed by Rocq (`Set Printing All`) and every FvHttp
constant it mentions is followed transitively, as in scripts/da-indep.py.

- The foundations (MTCentral.CentralQuestion and the definitions of the
  foundation files) mention no SD, DA, P3, PES or PC constant: the
  universe and the three properties are fixed before any candidate.
- MTToy: the SD notions (toy_alpha, toy_sdsafe) do not mention the
  criterion toy_crit, and the criterion mentions neither of them.
- MTToyEffective (MT-F03): the raw representation (rv, rc, ri, re), the
  Profile code decoders (pv, pc, pp, pe) and the translation toy_tr mention
  no criterion, SD notion, verdict function or decider: the candidate
  representation does not depend on the safety answer.
- MTHttp (MT21): the implementation side (HComp, ctrace, H1) mentions no
  back-end profile (PCComp.BStep) and no candidate-space definition.
- MTHttpBuf (MT38): the buffered back end (BBStep, bufC) mentions neither
  the profile's step (PCComp.BStep, CompTrace.Step) nor its state, wire or
  computed buffer (CompTrace.st, CompTrace.wire, CompTrace.avail); it
  shares only the reader type and the port events.
- MTHttpCrit (MT48): the execution-level criterion CommitOK and its
  observation form CommitObs mention no SD, DA, PES or P3 definition and no
  security-definition interface (MTObservation, MTAdequacy).  They share
  mathematical objects (port events, requests, writes) with the candidates;
  sharing a safety definition is what is excluded.
- MTBaseline (MT-F13): the fixed baselines (Rq_count, Rq_view, Rq_sem,
  Rq_hap and the three named criteria) mention no SD, DA, PES or P3
  definition: the relation Rq, once fixed, is audited, not only the
  CommitOK template.
- MTSDCarrier (MT54): the carrier maps alphaX and alphaO mention no
  criterion (CommitOK, CommitObs, GotPrefix, the baselines) and no SD
  safety predicate (HopSI, StructIntegrity, Exclusive, SDsafe): the
  abstraction is not defined by a verdict.
- MTBridge: SD v1.0 (sd_v10) mentions no DA constant, and the three
  criteria (DADefs.DAuth, DADefs.DToken, MTBridge.NoReading) mention none of SD v1.0's
  definitions.

Run inside `nix develop` after building theories/MT*.v.
"""
import pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
MODS = {p.stem for p in (root / "theories").glob("*.v")}
QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")
FOUNDATION = ["MTUniverse", "MTSemantics", "MTObservation", "MTContext", "MTCriterion",
              "MTExpressiveness", "MTAdequacy", "MTDecision", "MTCentral", "MTSemanticStrength",
              "MTEffective", "MTEquivalence", "MTCharacterization", "MTMinimal", "MTSufficiency", "MTPropExpr", "MTSemAdequacy", "MTSystem", "MTEffPres", "MTFinite", "MTComput", "MTRelDec", "MTSynth", "MTJoint", "MTAdmit", "MTEval"]
CANDIDATE_PREFIXES = ("SD", "DA", "P3", "PES", "PC")
SD_FORBIDDEN = {
    "SDGeneric.Owns", "SDGeneric.StructIntegrity", "SDGeneric.Exclusive", "SDGeneric.WellAnchored",
    "SDGeneric.Complete", "SDTrans.HopSI", "SDAudit.BoundaryViolation", "SDCore.ChainSmuggling",
    "SDCore.ChainBoundary", "MTBridge.sd_v10",
}


def defs(mod):
    src = (root / "theories" / f"{mod}.v").read_text()
    return [f"{mod}." + n for n in re.findall(r"^\s*Definition ([A-Za-z_][A-Za-z0-9_']*)", src, re.M)]


def print_each(keys):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "MtIndep.v"
        f.write_text("From FvHttp Require " + " ".join(FOUNDATION + ["MTToy", "MTToyEffective", "MTBridge", "MTHttp", "MTHttpBuf", "MTHttpCrit", "MTSDCarrier", "MTBaseline", "MTSDAssess", "DADefs"]) + ".\n"
                     "Set Printing All.\nSet Printing Width 1000000.\n"
                     + "".join(f"Print FvHttp.{k}.\nCheck (I : True).\n" for k in keys))
        r = subprocess.run(["rocq", "c", "-R", "_build/default/theories", "FvHttp", str(f)],
                           cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout + r.stderr)
            sys.exit(2)
    chunks = re.split(r"^I : True\n\s*: True\n", r.stdout, flags=re.M)
    if len(chunks) != len(keys) + 1:
        sys.exit(f"error: {len(chunks) - 1} Print outputs for {len(keys)} names")
    return {k: " ".join(c.split("\nArguments")[0].split()) for k, c in zip(keys, chunks)}


def closure(roots):
    seen = {}
    todo = set(roots)
    while todo:
        got = print_each(sorted(todo))
        seen.update(got)
        todo = {q for t in got.values() for q in QNAME.findall(t)
                if q.split(".")[0] in MODS and q not in seen} - set(seen)
    return set(seen)


errors = []
found_roots = [d for m in FOUNDATION for d in defs(m)]
found = closure(found_roots)
bad = sorted(k for k in found if k.split(".")[0].startswith(CANDIDATE_PREFIXES))
if bad:
    errors.append("the MT foundations use candidate definitions: " + ", ".join(bad))
outside = sorted(k for k in found if not k.split(".")[0].startswith(("MT", "PF", "PS")))
if outside:
    errors.append("the MT foundations use definitions outside MT, PF, PS: " + ", ".join(outside))

sd_side = closure(["MTToy.toy_alpha", "MTToy.toy_sdsafe"])
if "MTToy.toy_crit" in sd_side:
    errors.append("MTToy: the SD notions use the criterion")
crit_side = closure(["MTToy.toy_crit"])
if crit_side & {"MTToy.toy_alpha", "MTToy.toy_sdsafe", "MTToy.adj"}:
    errors.append("MTToy: the criterion uses the SD notions")

VERDICT = {"MTToy.toy_crit", "MTToy.toy_alpha", "MTToy.toy_sdsafe", "MTToy.toy_sd", "MTToy.toy_vb",
           "MTToy.toy_D", "MTToy.adj", "MTToyEffective.toy_eD"}
rep = closure(["MTToyEffective." + n for n in ("rv", "rc", "ri", "re", "pv", "pc", "pp", "pe", "toy_tr")])
rep_bad = sorted(rep & VERDICT)
if rep_bad:
    errors.append("MTToyEffective: the codes or the translation use the verdict: " + ", ".join(rep_bad))

HTTP_CAND = {"PCComp.BStep", "MTHttp.ptrace", "MTHttp.ppar", "MTHttp.P3B", "MTHttp.P3BS", "MTHttp.SimTo", "MTHttp.rdr"}
hside = closure(["MTHttp.HComp", "MTHttp.ctrace", "MTHttp.H1"])
h_bad = sorted(hside & HTTP_CAND)
if h_bad:
    errors.append("MTHttp: the implementation side uses candidate definitions: " + ", ".join(h_bad))

BUF_FORBIDDEN = {"PCComp.BStep", "CompTrace.Step", "CompTrace.st", "CompTrace.wire", "CompTrace.avail",
                 "MTHttp.ptrace", "MTHttp.ppar", "MTHttp.SimTo", "MTHttp.pst"}
bside = closure(["MTHttpBuf.BBStep", "MTHttpBuf.bufC", "MTHttpBuf.bst"])
b_bad = sorted(bside & BUF_FORBIDDEN)
if b_bad:
    errors.append("MTHttpBuf: the buffered back end uses the profile's definitions: " + ", ".join(b_bad))

crit = closure(["MTHttpCrit.CommitOK", "MTHttpCrit.CommitObs"])
c_bad = sorted(k for k in crit if k.split(".")[0].startswith(("SD", "DA", "PES", "P3", "MTObservation", "MTAdequacy")))
if c_bad:
    errors.append("MTHttpCrit: the criterion uses candidate or SD definitions: " + ", ".join(c_bad))

base = closure(["MTBaseline." + n for n in ("Rq_count", "Rq_view", "Rq_sem", "Rq_hap", "CountIntegrity",
                                            "CommitCorrespondence", "SemanticIntegrity")])
base_bad = sorted(k for k in base if k.split(".")[0].startswith(("SD", "DA", "PES", "P3", "MTObservation", "MTAdequacy")))
if base_bad:
    errors.append("MTBaseline: a fixed baseline uses candidate or SD definitions: " + ", ".join(base_bad))

carrier = closure(["MTSDCarrier.alphaX", "MTSDCarrier.alphaO"])
VERDICT_SD = {"MTHttpCrit.CommitOK", "MTHttpCrit.CommitObs", "MTHttpCrit.GotPrefix", "MTSDCarrier.SDsafe",
              "SDTrans.HopSI", "SDGeneric.StructIntegrity", "SDGeneric.Exclusive", "SDGeneric.Owns"}
car_bad = sorted(k for k in carrier if k in VERDICT_SD or k.startswith("MTBaseline."))
if car_bad:
    errors.append("MTSDCarrier: the carrier maps use a criterion or an SD verdict: " + ", ".join(car_bad))

sd10 = closure(["MTBridge.sd_v10"])
da_in_sd = sorted(k for k in sd10 if k.startswith(("DADefs.", "DAExternal.")))
if da_in_sd:
    errors.append("MTBridge.sd_v10 uses DA criteria: " + ", ".join(da_in_sd))
crits = closure(["DADefs.DAuth", "DADefs.DToken", "MTBridge.NoReading"])
sd_in_crit = sorted(crits & SD_FORBIDDEN)
if sd_in_crit:
    errors.append("a DA criterion uses SD v1.0: " + ", ".join(sd_in_crit))

if errors:
    sys.exit("error: " + "\nerror: ".join(errors))
print(f"ok: {len(found_roots)} MT foundation definitions, closure of {len(found)} names, no candidate definition;"
      f" MTHttp implementation side profile-free ({len(hside)} names); MTHttpBuf back end independent of the profile's step ({len(bside)} names); MTHttpCrit criterion SD/DA/PES/P3-free ({len(crit)} names); MTBaseline baselines SD/DA/PES/P3-free ({len(base)} names); MTSDCarrier carrier maps verdict-free ({len(carrier)} names); MTToy criterion and SD notions independent; MTToyEffective codes and translation verdict-free ({len(rep)} names);"
      f" SD v1.0 and the 3 DA criteria independent")
