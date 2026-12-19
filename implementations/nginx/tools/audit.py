"""Assumption audit of one contract: runs `Print Assumptions` on every theorem
named in evidence.statements (after the result is built) and checks the axioms
against the allow-list. Writes <dir>/audit.out; prints one summary line.
usage: python3 tools/audit.py _build/UNIT

Ported verbatim from fv-nginx tools/audit.py (6cc6359); only this docstring
changed.  Writes audit.out and audit.axioms next to result.json."""
import json, os, re, subprocess, sys

d = sys.argv[1]
m = json.load(open(os.path.join(d, "result.json")))
stmts = m.get("statements") or []
if m["type"] != "contract" or not stmts:
    print(f"{m['id']}\tskip")
    sys.exit(0)
mods = sorted({s["file"].split("/")[-1][:-2] for s in stmts})
req = "".join(f"From NginxFV Require {mod}.\n" for mod in mods)


def rocq(src):
    path = os.path.join(d, "theories", "Audit_fv.v")
    open(path, "w").write(src)
    try:
        return subprocess.run(["rocq", "c", "-Q", "theories", "NginxFV", "theories/Audit_fv.v"],
                              cwd=d, capture_output=True, text=True)
    finally:
        for ext in ("v", "vo", "vok", "vos", "glob"):
            try: os.remove(os.path.join(d, "theories", "Audit_fv." + ext))
            except FileNotFoundError: pass
        try: os.remove(os.path.join(d, "theories", ".Audit_fv.aux"))
        except FileNotFoundError: pass


# 1. resolve each statement name (it may sit inside a Module of its file).
# A name that is not a qualified identifier is unresolved without reaching
# rocq; if the batched Locate file still fails, each name is located on its own,
# so one bad name cannot make the others unresolved.
IDENT = re.compile(r"[A-Za-z_][\w']*(\.[A-Za-z_][\w']*)+")
full, unresolved = [], []
good = [s["name"] for s in stmts if IDENT.fullmatch(s["name"])]
unresolved += [s["name"] for s in stmts if not IDENT.fullmatch(s["name"])]
def locate(names):
    p = rocq(req + "".join(f"Locate {n.split('.', 1)[1]}.\n" for n in names))
    return p.returncode == 0, re.findall(r"(?:Constant|Inductive|Constructor)\s+(NginxFV\.\S+)", p.stdout)
ok, found = locate(good) if good else (True, [])
if not ok:
    found = [f for n in good for f in locate([n])[1]]
for name in good:
    mod, short = name.split(".", 1)
    want = f"NginxFV.{mod}."
    cands = [f for f in found if f.startswith(want) and (f == want + short or f.endswith("." + short))]
    if cands:
        full.append(min(cands, key=len))
    else:
        unresolved.append(name)
# 2. Print Assumptions on each resolved theorem (one file; on failure, one per name)
thms = sorted(set(full))
src = req + "".join(f"Print Assumptions {n}.\n" for n in thms)
p = rocq(src)
out = p.stdout + p.stderr
if p.returncode != 0 and len(thms) > 1:
    out, bad_thms = "", []
    for n in thms:
        q = rocq(req + f"Print Assumptions {n}.\n")
        out += f"(* {n} *)\n" + q.stdout + q.stderr
        if q.returncode != 0: bad_thms.append(n)
    unresolved += bad_thms
    p = subprocess.CompletedProcess(p.args, 0 if len(bad_thms) < len(thms) else 1)
open(os.path.join(d, "audit.out"), "w").write(src + "\n----\n" + out
    + ("\nunresolved statements: " + " ".join(unresolved) + "\n" if unresolved else ""))
if p.returncode != 0:
    print(f"{m['id']}\terror")
    sys.exit(1)
# axiom names: lines "name : type" at column 0 after "Axioms:"
names = set()
for blk in out.split("Axioms:")[1:]:
    for line in blk.splitlines():
        mm = re.match(r"^(\S+) :", line)
        if mm: names.add(mm.group(1))
LOCAL = {f[:-2] for f in os.listdir(os.path.join(d, "theories")) if f.endswith(".v")}
def allowed(n):
    # an axiom is the result's own when it is declared in one of its theories/
    # files (Print Assumptions may shorten NginxFV.M.x to M.x); every other
    # axiom comes from Rocq's Stdlib, VST or CompCert (no other library is loaded)
    first = n.split(".")[0]
    return not (n.startswith("NginxFV.") or first in LOCAL or "." not in n)
bad = sorted(n for n in names if not allowed(n))
closed = out.count("Closed under the global context")
open(os.path.join(d, "audit.axioms"), "w").write("\n".join(sorted(names)) + "\n")
print(f"{m['id']}\t{'ok' if not bad and not unresolved else 'extra' if bad else 'unresolved'}\t{len(stmts)} stmts\t{closed} closed\t{','.join(bad)}{chr(9) + 'unresolved:' + ','.join(unresolved) if unresolved else ''}")
