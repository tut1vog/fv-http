#!/usr/bin/env python3
"""Machine evidence for the proof asset registry (docs/asset-registry.md, AR05).

For every registry entry whose library dune builds (FvHttp, FvNgxBridge,
NginxFV pure models), this script asks Rocq, from the compiled .vo files in
_build/default:

  - `Check @Q.`             the statement as the kernel holds it (printed),
                            with every Section variable already generalized;
  - `Print Assumptions Q.`  the axioms and opaque parameters the proof uses;

and runs `rocqchk` (the independent checker of compiled libraries) on every
module that holds an entry and on all they load, the standard library
included, in parts side by side (kernel_check).  The answers go to
registry/evidence/ar-local.json.  Entries whose library dune does not build
(the VST units of implementations/nginx/proofs/) are listed as not run.

The file records what was run, on which sources (sha256 of every source
file involved) and with which Rocq; it does not decide any registry status.
scripts/ar-check.py compares the registry's claims with it.

Needs the toolchain of `nix develop` and a prior `dune build` of the
libraries involved (this script builds the needed .vo files itself).

usage:
  ar-collect.py --write     rewrite registry/evidence/ar-local.json
  ar-collect.py --check     collect again and fail if anything that the
                            registry relies on differs from the file
"""
from concurrent.futures import ThreadPoolExecutor
from time import monotonic
import argparse, datetime, hashlib, json, os, re, resource, subprocess, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ar_rocq  # noqa: E402

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
REGISTRY = "registry/assets.json"
OUT = "registry/evidence/ar-local.json"
LOADPATH = [
    ("_build/default/theories", "FvHttp"),
    ("_build/default/implementations/nginx/bridge", "FvNgxBridge"),
    ("_build/default/implementations/nginx/model", "NginxFV"),
    ("_build/default/common/compcert", "compcert.lib"),
]
BUILT = {"FvHttp", "FvNgxBridge", "NginxFV"}


def sh(cmd, **kw):
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, **kw)


def file_sha(rel):
    with open(os.path.join(ROOT, rel), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def rargs():
    out = []
    for d, lib in LOADPATH:
        if os.path.isdir(os.path.join(ROOT, d)):
            out += ["-R", d, lib]
    return out


def parse_assumptions(text):
    """('closed', []) or ('axioms', [names]) from Print Assumptions output."""
    if "Closed under the global context" in text:
        return "closed", []
    names = []
    for line in text.splitlines():
        m = re.match(r"^([A-Za-z_][A-Za-z_0-9'.]*)\s*:", line)
        if m:
            names.append(m.group(1))
    return ("axioms", names) if names else ("unparsed", [])


def context_summary(out):
    """The CONTEXT SUMMARY of rocqchk -o: {heading: [items]} ('<none>' is [])."""
    res, cur = {}, None
    part = out.split("CONTEXT SUMMARY", 1)
    if len(part) < 2:
        return res
    for line in part[1].splitlines():
        m = re.match(r"^\* (.*?):\s*(.*)$", line)
        if m:
            cur = m.group(1).strip()
            rest = m.group(2).strip()
            res.setdefault(cur, [])
            if rest not in ("", "<none>"):
                res[cur].append(rest)
        elif cur and line.strip() and not line.startswith("="):
            res[cur].append(line.strip())
    return res


def library_name(vo):
    """The logical name of the library rocqchk loads from this .vo file."""
    for d, lib in LOADPATH:
        top = os.path.join(ROOT, d) + "/"
        if vo.startswith(top):
            return lib + "." + vo[len(top):-3].replace("/", ".")
    for mark, pre in (("/user-contrib/", ""), ("/coq/theories/", "Corelib.")):
        if mark in vo:
            return pre + vo.split(mark, 1)[1][:-3].replace("/", ".")
    raise ValueError(f"no library name for {vo}")


def merge_checks(outs, libraries):
    """One result from the runs [(exit code, output)] of parts of `libraries`.

    A run checks its own libraries (-norec) and loads the others unchecked, so
    it reports as axioms the constants of theirs that a sealed module declares
    without a body.  An axiom counts from the run that checks its library."""
    ok, summary, seen, names = True, {}, [], set()
    for code, out in outs:
        mine = re.findall(r"^Checking library: (\S+)", out, re.M)
        ok = ok and code == 0 and "Modules were successfully checked" in out
        seen += mine
        names |= set(re.findall(r"checking (?:cst|mind):(\S+)", out))
        part = context_summary(out)
        ok = ok and "Axioms" in part
        for k, items in part.items():
            if k == "Axioms":
                items = [a for a in items if max((l for l in libraries if a.startswith(l + ".")), key=len, default=None) in (None, *mine)]
            summary[k] = sorted(set(summary.get(k, [])) | set(items))
    return {"ok": ok and set(seen) == set(libraries) and bool(outs), "axioms": summary.get("Axioms", []),
            "checked_modules_total": len({n.rsplit(".", 1)[0] for n in names}), "summary": summary}


def kernel_check(mods, parts=24, jobs=3):
    """rocqchk on the modules and on everything they load, in parts.

    -norec checks a library and only loads what it rests on, which is quick;
    every library is in one part, so together they check what one run would.
    That one run took 8 to 10 minutes."""
    def run(libs):
        c = sh(["rocqchk", "-o"] + rargs() + [x for l in libs for x in ("-norec", l)], timeout=7200)
        return c.returncode, c.stdout + c.stderr
    first = run(mods)
    libraries = sorted({library_name(f) for f in re.findall(r"^\[intern (\S+)", first[1], re.M)})
    rest = [l for l in libraries if l not in mods]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        outs = [first, *pool.map(run, [c for c in (rest[i::parts] for i in range(parts)) if c])]
    res = merge_checks(outs, sorted(set(libraries) | set(mods)))
    res["exit"] = max(abs(code) for code, _ in outs)
    res["log_tail"] = [l for code, out in outs if code for l in out.strip().splitlines()[-3:]]
    return res


SENTINEL_CMD = "Check Corelib.Init.Datatypes.tt.\n"
SENTINEL = re.compile(r"\n?(?:Corelib\.Init\.Datatypes\.)?tt\s*\n?\s*:\s*(?:Corelib\.Init\.Datatypes\.)?unit\s*")
QNAME = re.compile(r"(?<![A-Za-z0-9_'.])([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+)")
ENTRY = re.compile(r"^([A-Za-z_][A-Za-z0-9_'.]*) :(?: |$)", re.M)
SRC_DIRS = {"FvHttp": "theories", "FvNgxBridge": "implementations/nginx/bridge",
            "NginxFV": "implementations/nginx/model", "compcert.lib": "common/compcert"}


def module_file(qn):
    """Source file of a fully qualified constant of a repository library, or None."""
    for lib, d in SRC_DIRS.items():
        if qn.startswith(lib + "."):
            rest = qn[len(lib) + 1:].split(".")
            for k in range(len(rest) - 1, 0, -1):
                f = os.path.join(d, *rest[:k]) + ".v"
                if os.path.isfile(os.path.join(ROOT, f)):
                    return f
    return None


def dependencies(q, printed_def, alldeps, registered=()):
    """AR12: the constants the kernel reaches from q.

    proof_direct  constants named in the body (the proof term or definition)
    statement     constants named in the type
    transitive    every constant `Print All Dependencies` lists (counts per
                  module, and the registry entries among them)
    inputs        the repository source files of the modules reached and
                  flake.lock (the toolchain), with their sha256 combined into
                  one fingerprint (AR-F02)."""
    consts = set(ENTRY.findall(alldeps)) - {q}
    # Print All Dependencies lists constants, not inductive types and their
    # constructors: those are the qualified names its types and q's own
    # definition mention.
    inds = set(QNAME.findall(alldeps + "\n" + printed_def)) - consts - {q}
    reach = consts | inds
    body, _, typ = printed_def.rpartition("\n     : ")
    if not body:
        body, typ = printed_def, ""
    body = body.split(" = ", 1)[1] if " = " in body else body
    direct = sorted(set(QNAME.findall(body)) & reach)
    stmt = sorted(set(QNAME.findall(typ)) & reach)
    mods = {}
    for n in reach:
        m = n.rsplit(".", 1)[0]
        mods[m] = mods.get(m, 0) + 1
    files = sorted({f for f in (module_file(n) for n in reach | {q}) if f}) + ["flake.lock"]
    fp = hashlib.sha256("".join(f"{f}\t{file_sha(f)}\n" for f in files).encode()).hexdigest()
    return {"proof_direct": direct, "statement": stmt,
            "transitive_count": len(reach), "transitive_constants": len(consts), "transitive_inductive_names": len(inds), "transitive_modules": dict(sorted(mods.items())),
            "transitive_assets": sorted(reach & set(registered)),
            "transitive_names_sha256": hashlib.sha256("\n".join(sorted(reach)).encode()).hexdigest(),
            "inputs": files, "inputs_fingerprint": fp}


REPO_LIBS = ("FvHttp.", "FvNgxBridge.", "NginxFV.")


def definition_graph(start, mods):
    """AR12/AR14: what the statements mean, as far as Rocq unfolds it.

    From the repository names that the registered statements mention, ask
    Rocq (About, Print) for each name in turn and record which repository
    names its meaning mentions: the body of a transparent definition, the
    constructors of an inductive type, only the type of an opaque lemma (its
    proof is not part of what a statement that uses it means).  Library
    names (Corelib, Stdlib) are recorded as mentioned but not followed.
    The result is a graph name -> {kind, mentions (space-separated)}; scripts/ar-graph.py
    follows it from each statement (STATEMENT_DEPENDS_ON) to the model
    definitions the semantic layer anchors."""
    req = "".join(f"From {m.split('.', 1)[0]} Require {m.split('.', 1)[1]}.\n" for m in mods)
    graph = {}
    frontier = sorted({n for n in start if n.startswith(REPO_LIBS)})
    while frontier:
        cmds = req + "Set Printing Width 1000000.\nSet Printing Fully Qualified.\n" + SENTINEL_CMD
        for n in frontier:
            cmds += f"About {n}.\n{SENTINEL_CMD}Print {n}.\n{SENTINEL_CMD}"
        p = sh(["rocq", "repl", "-q"] + rargs(), input=cmds, timeout=3600)
        out = p.stdout.replace("Rocq < ", "")
        parts = SENTINEL.split(out)[1:]
        if len(parts) < 2 * len(frontier):
            sys.exit(f"error: could not split the Rocq output of the definition graph ({len(parts)} parts for {len(frontier)} names)")
        nxt = set()
        for i, n in enumerate(frontier):
            about, pr = parts[2 * i], parts[2 * i + 1]
            if "not a defined object" in about or "not a defined object" in pr:
                graph[n] = {"kind": "UNRESOLVED", "mentions": ""}
                continue
            m = re.search(r"\(syntactically equal to\s+([^\s)]+)\)", about) \
                or re.search(r"Expands to: (?:Constant|Inductive|Constructor) (\S+)", about)
            if m and m.group(1) != n:
                # a module alias (Module N := M): follow the kernel name
                graph[n] = {"kind": "ALIAS", "mentions": m.group(1), "library_mentions": 0}
                if m.group(1).startswith(REPO_LIBS) and m.group(1) not in graph:
                    nxt.add(m.group(1))
                continue
            text = pr
            if re.search(r" is opaque\b", about):
                kind, text = "OPAQUE", pr.rpartition("\n     : ")[2]
            elif "Expands to: Inductive" in about:
                kind = "INDUCTIVE"
            elif "Expands to: Constructor" in about:
                kind = "CONSTRUCTOR"
            elif "*** [" in pr:
                kind = "PARAMETER"
            elif re.search(r" is transparent\b", about):
                kind = "DEFINITION"
            else:
                kind = "OTHER"
            ms = sorted(set(QNAME.findall(text)) - {n})
            graph[n] = {"kind": kind, "mentions": " ".join(m for m in ms if m.startswith(REPO_LIBS)),
                        "library_mentions": len([m for m in ms if not m.startswith(REPO_LIBS)])}
            nxt |= {m for m in ms if m.startswith(REPO_LIBS) and m not in graph}
        frontier = sorted(nxt - set(graph))
    return dict(sorted(graph.items()))


def collect(entries):
    rocq_version = sh(["rocq", "--version"]).stdout.strip().splitlines()[0]
    todo = [e for e in entries if e["source"]["library"] in BUILT and not e["source"].get("staged")]
    vos = sorted({"./_build/default/" + os.path.splitext(e["source"]["file"])[0] + ".vo" for e in todo})
    b = sh(["dune", "build"] + [v.replace("./_build/default/", "./") for v in vos])
    if b.returncode != 0:
        sys.exit("error: dune build failed:\n" + b.stderr[-4000:])
    res = {}
    started = monotonic()
    mods = sorted({e["source"]["library"] + "." + os.path.splitext(os.path.basename(e["source"]["file"]))[0]
                   for e in todo})
    # Both consumers only read the .vo files built above.
    def check_modules():
        c = kernel_check(mods)
        print(f"rocqchk: {len(mods)} modules in {monotonic() - started:.1f}s, "
              f"largest process so far {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1e6:.1f} GB", flush=True)
        return c

    with ThreadPoolExecutor(max_workers=1) as pool, tempfile.TemporaryDirectory() as tmp:
        checker = pool.submit(check_modules)
        for e in todo:
            q = e["qualified_name"]
            lib = e["source"]["library"]
            mod = os.path.splitext(os.path.basename(e["source"]["file"]))[0]
            v = os.path.join(tmp, "AR_" + re.sub(r"\W", "_", q) + ".v")
            with open(v, "w") as f:
                f.write(f"From {lib} Require {mod}.\nSet Printing Width 1000000.\n"
                        f"Check @{q}.\nPrint Assumptions {q}.\n{SENTINEL_CMD}"
                        f"Set Printing Fully Qualified.\nPrint {q}.\n{SENTINEL_CMD}"
                        f"Print All Dependencies {q}.\n")
            p = sh(["rocq", "c"] + rargs() + [v])
            out = (p.stdout + p.stderr).strip()
            if p.returncode != 0:
                res[q] = {"compiled_query": "failed", "log": out[-2000:]}
                continue
            sec = SENTINEL.split(out)
            if len(sec) != 3:
                sys.exit(f"error: could not split the Rocq output for {q}")
            # Check output: "name\n     : type"; Print Assumptions follows.
            parts = re.split(r"\n(?=Closed under the global context|Axioms:|Opaque|Transparent)", sec[0].strip(), maxsplit=1)
            check = parts[0]
            m = re.match(r"^\S+\s*\n?\s*:\s*(.*)$", check, re.S)
            printed = ar_rocq.norm(m.group(1)) if m else ar_rocq.norm(check)
            status, axioms = parse_assumptions(parts[1] if len(parts) > 1 else "")
            res[q] = {"printed": printed, "printed_sha256": ar_rocq.sha256(printed),
                      "assumptions": status, "axioms": axioms,
                      "deps": dependencies(q, sec[1], sec[2], [x["qualified_name"] for x in entries])}
        print(f"queries: {len(todo)} entries in {monotonic() - started:.1f}s", flush=True)
        graph_start = monotonic()
        defs = definition_graph({n for v in res.values() for n in (v.get("deps") or {}).get("statement", [])}, mods)
        print(f"definitions: {len(defs)} names in {monotonic() - graph_start:.1f}s", flush=True)
        rocqchk = {"command": "rocqchk -o " + " ".join(rargs()) + " <-norec library, for each library the modules load>",
                   "modules": mods, **checker.result()}
    files = sorted({e["source"]["file"] for e in todo})
    head = sh(["git", "rev-parse", "--short", "HEAD"]).stdout.strip()
    return {
        "schema": "ar-local-evidence/2",
        "note": "由 scripts/ar-collect.py --write 生成，不要手改。只记录运行了什么、在哪些源码上、用哪个 Rocq；登记状态由 registry/assets.json 声明，scripts/ar-check.py 核对二者一致。",
        "generated": datetime.date.today().isoformat(),
        "git_head": head,
        "rocq": rocq_version,
        "dune_build": "dune build " + " ".join(v.replace("./_build/default/", "./") for v in vos),
        "source_sha256": {f: file_sha(f) for f in files},
        "entries": res,
        "definitions": defs,
        "not_run": sorted(e["qualified_name"] for e in entries if e not in todo),
        "rocqchk": rocqchk,
    }


def history_of(path, keep=5):
    """AR-F02: the previous collections, newest first, each reduced to what a
    later version may still cite: per entry the printed statement hash, the
    assumption status and the input fingerprint the result was obtained on."""
    if not os.path.exists(path):
        return []
    with open(path, encoding="utf-8") as f:
        old = json.load(f)
    rec = {"generated": old.get("generated"), "git_head": old.get("git_head"), "rocq": old.get("rocq"),
           "rocqchk_ok": old.get("rocqchk", {}).get("ok"),
           "entries": {q: {"printed_sha256": v.get("printed_sha256"), "assumptions": v.get("assumptions"),
                           "axioms": v.get("axioms"),
                           "inputs_fingerprint": (v.get("deps") or {}).get("inputs_fingerprint")}
                       for q, v in old.get("entries", {}).items()}}
    return ([rec] + old.get("history", []))[:keep]


def comparable(d):
    chk = {k: d["rocqchk"].get(k) for k in ("modules", "ok", "axioms", "summary", "checked_modules_total")}
    chk["axioms"] = sorted(chk["axioms"] or [])
    chk["summary"] = {k: sorted(v) for k, v in (chk["summary"] or {}).items()}
    return {"entries": d["entries"], "not_run": d["not_run"], "definitions": d.get("definitions"),
            "rocqchk": chk,
            "source_sha256": d["source_sha256"]}


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--write", action="store_true")
    g.add_argument("--check", action="store_true")
    a = ap.parse_args()
    with open(os.path.join(ROOT, REGISTRY), encoding="utf-8") as f:
        entries = json.load(f)["entries"]
    new = collect(entries)
    path = os.path.join(ROOT, OUT)
    if a.write:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        new["history"] = history_of(path)
        with open(path, "w", encoding="utf-8") as f:
            json.dump(new, f, ensure_ascii=False, indent=1)
            f.write("\n")
        print(f"wrote {OUT}: {len(new['entries'])} entries, rocqchk ok={new['rocqchk']['ok']}")
        return 0
    with open(path, encoding="utf-8") as f:
        old = json.load(f)
    if comparable(old) != comparable(new):
        a, b = comparable(old), comparable(new)
        for k in a:
            if a[k] != b[k]:
                print(f"error: {OUT}: {k} differs from a fresh collection", file=sys.stderr)
        print("run scripts/ar-collect.py --write and review the registry claims", file=sys.stderr)
        return 1
    print(f"ok: {OUT} matches a fresh collection ({len(new['entries'])} entries, rocqchk ok={new['rocqchk']['ok']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
