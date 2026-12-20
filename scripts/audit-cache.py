#!/usr/bin/env python3
"""Reuse of the proof-term audits (check-vacuous.py, check-indep.py,
check-blind.py) when nothing they read has changed (docs/ci.md §8).

Each of these audits loads a few modules (its heads), prints every constant
it reaches with `Set Printing All` and follows the names: its result depends
only on the compiled modules it loads and on the script.  The fingerprint of
an audit hashes:
  - the script and this file's FP_VERSION;
  - its heads (check-vacuous: every module of theories/ and
    implementations/nginx/bridge/ that requires ImplContract, directly or
    not, as the script itself computes them) and the closure of the modules
    they require (from the Require lines, an over-approximation);
  - the .vo of every module of that closure as `dune build` left it in
    _build/default (a .vo records the digests of the libraries it loads, so
    a dependency the Require scan missed still changes it), every .vo of
    implementations/nginx/model and common/compcert, flake.nix and flake.lock.
A missing .vo makes the fingerprint uncertain: the audit runs.

The ledger (LEDGER/<audit>/<fingerprint>/{meta.json,output.txt}) is written
only by runs on main (pushes, scheduled and manual runs) after the audit
exited 0; it is cached as audit-ledger-v1-<audit>-*, which pull requests can
read but never write.  Scheduled, manual and release runs always run the audit.

usage:
  audit-cache.py name CHECK                 the audit a CI matrix entry runs, or ''
  audit-cache.py inputs AUDIT [--root R]
  audit-cache.py fp AUDIT [--root R]
  audit-cache.py run AUDIT --ledger L --mode full|reuse [--record] -- COMMAND...
"""
import argparse, datetime, hashlib, json, os, re, shutil, subprocess, sys

FP_VERSION = "audit-fp-1"
LEDGER_FORMAT = 1
KEEP_DAYS = 60
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = [("theories", "FvHttp"), ("implementations/nginx/bridge", "FvNgxBridge")]
EXTRA_VO = ["implementations/nginx/model", "common/compcert"]
AUDITS = {
    "vacuous": {"script": "scripts/check-vacuous.py", "heads": "requires:ImplContract",
                "always": ["--text-only"]},
    "indep": {"script": "scripts/check-indep.py", "heads": ["IndepParser", "IndepFamily", "ContractEvidence"]},
    "blind": {"script": "scripts/check-blind.py", "heads": ["BlindCompare", "ResidualDomain"]},
}


class Uncertain(Exception):
    pass


def _read(p):
    with open(p) as f:
        return f.read()


def _write(p, s):
    with open(p, "w") as f:
        f.write(s)


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def name_of(check):
    """The audit a CI matrix entry (`python3 scripts/check-x.py`) runs."""
    for n, a in AUDITS.items():
        if check.strip() == f"python3 {a['script']}":
            return n
    return ""


def modules(root):
    mods = {}
    for d, _ in LIBS:
        p = os.path.join(root, d)
        for f in sorted(os.listdir(p)) if os.path.isdir(p) else []:
            if f.endswith(".v"):
                mods[f[:-2]] = f"{d}/{f}"
    deps = {}
    for m, rel in mods.items():
        s = re.sub(r"\(\*.*?\*\)", "", _read(os.path.join(root, rel)), flags=re.S)
        words = set()
        for line in re.findall(r"Require\b[^.]*(?:\.[A-Za-z][A-Za-z0-9_]*)*[^.]*\.", s):
            words |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", line))
        deps[m] = {w for w in words if w in mods and w != m}
    return mods, deps


def heads(audit, mods, deps):
    h = AUDITS[audit]["heads"]
    if isinstance(h, list):
        missing = [m for m in h if m not in mods]
        if missing:
            raise Uncertain(f"head modules missing: {missing}")
        return sorted(h)
    base = h.split(":", 1)[1]
    if base not in mods:
        raise Uncertain(f"{base} missing")
    down, changed = {base}, True
    while changed:
        changed = False
        for m, ds in deps.items():
            if m not in down and ds & down:
                down.add(m); changed = True
    return sorted(down)


def manifest(audit, root=REPO):
    mods, deps = modules(root)
    hs = heads(audit, mods, deps)
    closure, todo = set(hs), list(hs)
    while todo:
        for d in deps[todo.pop()]:
            if d not in closure:
                closure.add(d); todo.append(d)
    lines = [FP_VERSION, "audit\t" + audit, "heads\t" + " ".join(hs)]
    srcs = [AUDITS[audit]["script"], "flake.nix", "flake.lock"]
    for p in srcs:
        full = os.path.join(root, p)
        if not os.path.isfile(full):
            raise Uncertain(f"{p} missing")
        lines.append(f"file\t{p}\t{sha(full)}")
    for m in sorted(closure):
        vo = os.path.join("_build/default", mods[m][:-2] + ".vo")
        full = os.path.join(root, vo)
        if not os.path.isfile(full):
            raise Uncertain(f"{vo} missing: run dune build first")
        lines.append(f"vo\t{vo}\t{sha(full)}")
    for d in EXTRA_VO:
        top = os.path.join(root, "_build/default", d)
        found = []
        for dp, _, fs in os.walk(top):
            found += [os.path.join(dp, f) for f in fs if f.endswith(".vo")]
        if not found:
            raise Uncertain(f"no .vo under _build/default/{d}")
        lines += [f"vo\t{os.path.relpath(f, root)}\t{sha(f)}" for f in sorted(found)]
    return lines


def fingerprint(audit, root=REPO):
    return hashlib.sha256(("\n".join(manifest(audit, root)) + "\n").encode()).hexdigest()


def entry(ledger, audit, fp, today=None):
    """The verified entry for (audit, fp), or None; anything odd: None."""
    if not ledger or not re.fullmatch(r"[0-9a-f]{64}", fp or ""):
        return None
    d = os.path.join(ledger, audit, fp)
    try:
        m = json.loads(_read(os.path.join(d, "meta.json")))
        date = datetime.date.fromisoformat(m.get("date", ""))
    except (OSError, ValueError, AttributeError, TypeError):
        return None
    today = today or datetime.datetime.now(datetime.timezone.utc).date()
    if not (m.get("format") == LEDGER_FORMAT and m.get("audit") == audit and m.get("fp") == fp
            and m.get("exit") == 0 and re.fullmatch(r"[0-9a-f]{40}", str(m.get("commit", "")))
            and str(m.get("run", "")).strip() and 0 <= (today - date).days <= KEEP_DAYS
            and os.path.isfile(os.path.join(d, "output.txt"))):
        return None
    return d


def record(ledger, audit, fp, output, commit, run, event, now=None):
    now = now or datetime.datetime.now(datetime.timezone.utc)
    d = os.path.join(ledger, audit, fp)
    if os.path.isdir(d):
        shutil.rmtree(d)
    os.makedirs(d)
    _write(os.path.join(d, "output.txt"), output)
    _write(os.path.join(d, "meta.json"), json.dumps({
        "format": LEDGER_FORMAT, "audit": audit, "fp": fp, "exit": 0, "commit": commit,
        "run": run, "event": event, "date": now.strftime("%Y-%m-%d")}))
    cut = now.date() - datetime.timedelta(days=KEEP_DAYS)
    top = os.path.join(ledger, audit)
    for x in os.listdir(top):
        try:
            date = datetime.date.fromisoformat(json.loads(_read(os.path.join(top, x, "meta.json")))["date"])
        except (OSError, ValueError, KeyError, TypeError):
            date = datetime.date.min
        if date < cut:
            shutil.rmtree(os.path.join(top, x))


def run(audit, ledger, mode, do_record, cmd, root=REPO, env=os.environ, out=sys.stdout):
    """Run the audit, or reuse a verified result for the same fingerprint.
    Returns (exit status, 'ran'|'reused', recorded)."""
    try:
        fp = fingerprint(audit, root)
    except (Uncertain, OSError) as e:
        fp = None
        print(f"audit-cache: {audit}: inputs uncertain ({e}): running the audit", file=out)
    if mode == "reuse" and fp:
        d = entry(ledger, audit, fp)
        if d:
            m = json.loads(_read(os.path.join(d, "meta.json")))
            print(f"audit-cache: {audit}: inputs {fp[:12]} verified by run {m['run']} at {m['commit'][:12]} "
                  f"({m['event']}, {m['date']}); its output:", file=out)
            print(_read(os.path.join(d, "output.txt")), end="", file=out)
            rc = 0
            for extra in AUDITS[audit].get("always", []):
                p = subprocess.run(cmd + [extra], cwd=root)
                rc = rc or p.returncode
            return rc, "reused", False
        if fp:
            print(f"audit-cache: {audit}: no verified result for inputs {fp[:12]}: running the audit", file=out)
    elif mode == "full":
        print(f"audit-cache: {audit}: full run: nothing reused", file=out)
    p = subprocess.run(cmd, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(p.stdout, end="", file=out)
    recorded = False
    if p.returncode == 0 and do_record and fp:
        # the inputs must not have moved while the audit ran
        if fingerprint(audit, root) == fp:
            record(ledger, audit, fp, p.stdout, env.get("GITHUB_SHA", ""), f"{env.get('GITHUB_RUN_ID', '')}-"
                   f"{env.get('GITHUB_RUN_ATTEMPT', '')}", env.get("GITHUB_EVENT_NAME", ""))
            recorded = True
            print(f"audit-cache: {audit}: recorded {fp[:12]}", file=out)
    return p.returncode, "ran", recorded


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    cmd = argv[argv.index("--") + 1:] if "--" in argv else []
    argv = argv[:argv.index("--")] if "--" in argv else argv
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("name"); p.add_argument("check")
    for c in ("inputs", "fp"):
        p = sub.add_parser(c); p.add_argument("audit", choices=sorted(AUDITS)); p.add_argument("--root", default=REPO)
    p = sub.add_parser("run")
    p.add_argument("audit", choices=sorted(AUDITS)); p.add_argument("--ledger", required=True)
    p.add_argument("--mode", choices=["full", "reuse"], required=True); p.add_argument("--record", action="store_true")
    a = ap.parse_args(argv)
    if a.cmd == "name":
        print(name_of(a.check))
    elif a.cmd == "inputs":
        print("\n".join(manifest(a.audit, a.root)))
    elif a.cmd == "fp":
        print(fingerprint(a.audit, a.root))
    else:
        if not cmd:
            ap.error("run needs -- COMMAND...")
        rc, how, rec = run(a.audit, a.ledger, a.mode, a.record, cmd)
        gh = os.environ.get("GITHUB_OUTPUT")
        if gh:
            with open(gh, "a") as f:
                f.write(f"how={how}\nrecorded={'true' if rec else 'false'}\n")
        return rc
    return 0


if __name__ == "__main__":
    sys.exit(main())
