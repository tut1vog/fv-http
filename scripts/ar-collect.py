#!/usr/bin/env python3
"""Machine evidence for the proof asset registry (docs/asset-registry.md, AR05).

For every registry entry whose library dune builds (FvHttp, FvNgxBridge,
NginxFV pure models), this script asks Rocq, from the compiled .vo files in
_build/default:

  - `Check @Q.`             the statement as the kernel holds it (printed),
                            with every Section variable already generalized;
  - `Print Assumptions Q.`  the axioms and opaque parameters the proof uses;

and runs `rocqchk` (the independent checker of compiled libraries) once on
every module that holds an entry.  The answers go to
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
import argparse, datetime, hashlib, json, os, re, subprocess, sys, tempfile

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


def collect(entries):
    rocq_version = sh(["rocq", "--version"]).stdout.strip().splitlines()[0]
    todo = [e for e in entries if e["source"]["library"] in BUILT and not e["source"].get("staged")]
    vos = sorted({"./_build/default/" + os.path.splitext(e["source"]["file"])[0] + ".vo" for e in todo})
    b = sh(["dune", "build"] + [v.replace("./_build/default/", "./") for v in vos])
    if b.returncode != 0:
        sys.exit("error: dune build failed:\n" + b.stderr[-4000:])
    res = {}
    with tempfile.TemporaryDirectory() as tmp:
        for e in todo:
            q = e["qualified_name"]
            lib = e["source"]["library"]
            mod = os.path.splitext(os.path.basename(e["source"]["file"]))[0]
            v = os.path.join(tmp, "AR_" + re.sub(r"\W", "_", q) + ".v")
            with open(v, "w") as f:
                f.write(f"From {lib} Require {mod}.\nSet Printing Width 1000000.\n"
                        f"Check @{q}.\nPrint Assumptions {q}.\n")
            p = sh(["rocq", "c"] + rargs() + [v])
            out = (p.stdout + p.stderr).strip()
            if p.returncode != 0:
                res[q] = {"compiled_query": "failed", "log": out[-2000:]}
                continue
            # Check output: "name\n     : type"; Print Assumptions follows.
            parts = re.split(r"\n(?=Closed under the global context|Axioms:|Opaque|Transparent)", out, maxsplit=1)
            check = parts[0]
            m = re.match(r"^\S+\s*\n?\s*:\s*(.*)$", check, re.S)
            printed = ar_rocq.norm(m.group(1)) if m else ar_rocq.norm(check)
            status, axioms = parse_assumptions(parts[1] if len(parts) > 1 else "")
            res[q] = {"printed": printed, "printed_sha256": ar_rocq.sha256(printed),
                      "assumptions": status, "axioms": axioms}
        mods = sorted({e["source"]["library"] + "." + os.path.splitext(os.path.basename(e["source"]["file"]))[0]
                       for e in todo})
        c = sh(["rocqchk", "-o"] + rargs() + mods, timeout=7200)
        chk_out = c.stdout + c.stderr
        summary = context_summary(chk_out)
        rocqchk = {"command": "rocqchk -o " + " ".join(rargs()) + " <modules>",
                   "modules": mods, "exit": c.returncode,
                   "ok": c.returncode == 0 and "Modules were successfully checked" in chk_out,
                   "axioms": summary.get("Axioms", []),
                   "summary": summary,
                   "log_tail": chk_out.strip().splitlines()[-3:] if c.returncode else []}
    files = sorted({e["source"]["file"] for e in todo})
    head = sh(["git", "rev-parse", "--short", "HEAD"]).stdout.strip()
    return {
        "schema": "ar-local-evidence/1",
        "note": "由 scripts/ar-collect.py --write 生成，不要手改。只记录运行了什么、在哪些源码上、用哪个 Rocq；登记状态由 registry/assets.json 声明，scripts/ar-check.py 核对二者一致。",
        "generated": datetime.date.today().isoformat(),
        "git_head": head,
        "rocq": rocq_version,
        "dune_build": "dune build " + " ".join(v.replace("./_build/default/", "./") for v in vos),
        "source_sha256": {f: file_sha(f) for f in files},
        "entries": res,
        "not_run": sorted(e["qualified_name"] for e in entries if e not in todo),
        "rocqchk": rocqchk,
    }


def comparable(d):
    return {"entries": d["entries"], "not_run": d["not_run"],
            "rocqchk": {k: d["rocqchk"][k] for k in ("modules", "ok", "axioms", "summary")},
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
