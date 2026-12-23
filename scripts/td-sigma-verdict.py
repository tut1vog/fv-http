#!/usr/bin/env python3
"""TD-Σ ET-VERDICT-0.4: the candidate's verdicts on execution records (TDS-F30).

    python3 scripts/td-sigma-verdict.py RECORDS.json > ANSWERS.json

RECORDS.json is what the evaluator exports (scripts/jd_eval.py export): a list
of {id, w, r, assoc}, with w the writer's messages [a, b) and r the reader's
messages [s, m).  The evaluator's own projection to D1 is used as it is
(lift in scripts/check-jd.py, JD-F10: shift to 0, end of consumption = next
start, the last one its end of message); TSET.verdict_pairs proves that the
filled-in ends do not change the verdict.  The candidate takes only w and r:
id names the answer, assoc is not read.

The verdicts are computed by Rocq itself, from TSOut.Out.explain_exec, on the
built theories (dune build theories/TSET.vo first, inside nix develop): this
script only writes the records as Rocq terms and reads back what Rocq gives.

The answer to each record is {obs, verdict: {Q-CROSS, Q-END}}:
  V_ANSWER true -> UNSAFE, V_ANSWER false -> SAFE,
  V_NO_ANSWER, V_NOT_APPLICABLE, or a refused (illegal) record -> UNKNOWN;
  obs is JCLocal.t1_obs, the writer's messages and the reads (s, m), as JSON;
  null when the record is refused.  ref names the theorem that the verdict is
  the target's value; no system is named (synthetic material only).
"""
import importlib.util, json, os, re, subprocess, sys, tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REF = "TSOut.Out.explain_correct"
MAP = {"V_ANSWER true": "UNSAFE", "V_ANSWER false": "SAFE", "V_NO_ANSWER": "UNKNOWN", "V_NOT_APPLICABLE": "UNKNOWN", "None": "UNKNOWN"}
QS = [("Q-CROSS", "CQC"), ("Q-END", "CQE")]


def lift():
    sys.path.insert(0, os.path.join(REPO, "scripts"))
    s = importlib.util.spec_from_file_location("check_jd", os.path.join(REPO, "scripts", "check-jd.py"))
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m.lift


def nat(n):
    return isinstance(n, int) and not isinstance(n, bool) and n >= 0


def well_formed(x):
    return isinstance(x, dict) and isinstance(x.get("id"), str) and \
        all(isinstance(p, list) and len(p) == 2 and all(map(nat, p)) for p in x.get("w", [None])) and \
        all(isinstance(p, list) and len(p) == 2 and all(map(nat, p)) for p in x.get("r", [None]))


def term(w, r):
    return "(JDDomain.Ex [" + "; ".join(f"({a}, {b})" for a, b in w) + "] [" + "; ".join(f"({s}, {m}, {c})" for s, m, c in r) + "])"


def rocq(execs):
    """option_map v_all (explain_exec e q) for each execution and question, as Rocq prints it."""
    lines = ["From Stdlib Require Import List.", "Import ListNotations.", "From FvHttp Require JDDomain TSEval TSOut.", "Import TSEval.D1."]
    for e in execs:
        for _, q in QS:
            lines.append(f"Eval vm_compute in option_map TSOut.Out.v_all (TSOut.Out.explain_exec {e} {q}).")
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, "verdicts.v")
        open(f, "w").write("\n".join(lines) + "\n")
        out = subprocess.run(["rocq", "c", "-q", "-R", os.path.join(REPO, "_build", "default", "theories"), "FvHttp", f],
                             capture_output=True, text=True, cwd=d)
        if out.returncode:
            raise SystemExit(out.stdout + out.stderr)
        out = out.stdout
    got = [re.sub(r"\s+", " ", g).strip() for g in re.findall(r"=\s*(.*?)\s*:\s*option", out, re.S)]
    got = [g[len("Some "):].strip("() ") if g.startswith("Some") else "None" for g in got]
    if len(got) != len(execs) * len(QS):
        raise SystemExit(f"rocq gave {len(got)} verdicts for {len(execs) * len(QS)} questions")
    return [g.replace("TSOut.Out.", "") for g in got]


def main(argv):
    recs = json.load(open(argv[0]))
    bad = [i for i, x in enumerate(recs) if not well_formed(x)]
    if bad:
        raise SystemExit(f"malformed records at {bad[:10]}")
    lf = lift()
    execs = [lf({"w": x["w"], "r": x["r"]}) for x in recs]
    vs = rocq([term(w, r) for w, r in execs])
    answers = {}
    for k, (x, (w, r)) in enumerate(zip(recs, execs)):
        got = vs[2 * k: 2 * k + 2]
        if any(g not in MAP for g in got):
            raise SystemExit(f"{x['id']}: unexpected verdict {got}")
        refused = all(g == "None" for g in got)
        answers[x["id"]] = {"obs": None if refused else json.dumps([w, [[s, m] for s, m, _ in r]]),
                            "verdict": {n: MAP[g] for (n, _), g in zip(QS, got)}, "ref": REF}
    json.dump({"answers": answers}, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(sys.argv[1:])
