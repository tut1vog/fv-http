#!/usr/bin/env python3
"""Whether a change can affect a script of a research line (docs/ci.md §8).

  line_scope.py SCRIPT FILE...     print the files that can, and why

The scripts check-*.sh and the Python scripts they run read a line's theories,
its freezes and its reports.  Nobody lists these: they are read off the text of
the scripts, and a file counts as an input unless there is a reason not to.

  scripts/X        an input when SCRIPT, or a script it names or imports, does
  X.v              when X is a head of the script (a name or a pattern such as
                   theories/SD*.v in the scripts), or a head Requires it,
                   directly or not, or a report or freeze the scripts name
                   mentions it; also when it names a library of LAYERS, or has
                   the name of a module there; and for a script that names a
                   directory of LAYERS, when a file of any of them Requires it
  docs/, evidence/, registry/
                   when the scripts name the file, or a pattern or directory
                   that covers it
  Makefile, and .md files elsewhere
                   never: no script reads them
  anything else, and a file that is gone
                   always (flake.lock, the dune files, C sources, the workflows, ...)

Not for a script that reads every theory, such as check-legacy.sh: a pattern
theories/*.v alone is not followed.
"""
import functools, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIBS = ("theories", "implementations/nginx/bridge", "implementations/nginx/model", "implementations/haproxy/model",
        "implementations/haproxy/bridge", "implementations/interfaces", "common/compcert")
# Built on LIBS, each its own library.  A change in one always counts ("anything
# else"); a script that names one rests on what all of them Require: they load
# each other, and which script reads which is not worth following.
LAYERS = ("implementations/conformance", "implementations/lifecycle", "implementations/delta", "implementations/models",
          "implementations/pair", "implementations/conn", "implementations/whole", "implementations/hapconn")
DATA = ("docs/", "evidence/", "registry/")
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
# a path with a wildcard or a variable in it: what comes before counts
OPEN = re.compile(r"((?:docs|evidence|registry|theories|implementations)/[\w./-]*)([*{$?\[]|(?=[\"'\s)]))")


def read(root, p):
    with open(os.path.join(root, p), encoding="utf-8", errors="replace") as f:
        return f.read()


@functools.lru_cache(maxsize=None)
def code(root, p):
    """The text of a script without its docstring and the lines that are comments."""
    s = read(root, p)
    if p.endswith(".py"):
        s = re.sub(r'\A(#![^\n]*\n)?"""(.*?)"""', "", s, flags=re.S)
    return re.sub(r"^[ \t]*#.*$", "", s, flags=re.M)


@functools.lru_cache(maxsize=None)
def scripts(root, script):
    """The script and the scripts it runs, sources or imports."""
    have = {f: f"{d}/{f}" for d in ("scripts", "implementations/nginx/tools", "implementations/haproxy/tools")
            if os.path.isdir(os.path.join(root, d)) for f in sorted(os.listdir(os.path.join(root, d)), reverse=True) if f.endswith((".py", ".sh"))}
    seen, todo = {script}, [script]
    while todo:
        s = code(root, todo.pop())
        names = set(re.findall(r"[\w-]+\.(?:py|sh)\b", s))
        names |= {w + ".py" for l in re.findall(r"^\s*(?:import|from)\s+([\w, ]+)", s, re.M) for w in re.split(r"[\s,]+", l)}
        for n in names & set(have):
            if have[n] not in seen:
                seen.add(have[n]); todo.append(have[n])
    return frozenset(seen)


@functools.lru_cache(maxsize=None)
def layers(root):
    """(the .v files of LAYERS, their module names, their library names)"""
    vs, libs = [], set()
    for top in LAYERS:
        for d, _, fs in os.walk(os.path.join(root, top)):
            vs += [os.path.relpath(os.path.join(d, f), root) for f in fs if f.endswith(".v")]
            if "dune" in fs:
                libs |= set(re.findall(r"\(name\s+(\w+)\)", read(root, os.path.relpath(os.path.join(d, "dune"), root))))
    return sorted(vs), {os.path.basename(f)[:-2] for f in vs}, libs


def required(root, p):
    """The words of its Require commands."""
    s = re.sub(r"\(\*.*?\*\)", "", read(root, p), flags=re.S)
    return {w for l in re.findall(r"\bRequire\b[^.]*(?:\.[A-Za-z][A-Za-z0-9_]*)*[^.]*\.", s) for w in WORD.findall(l)}


@functools.lru_cache(maxsize=None)
def modules(root):
    """(module -> paths, path -> required modules)"""
    path, deps = {}, {}
    for d in LIBS:
        top = os.path.join(root, d)
        for f in sorted(os.listdir(top)) if os.path.isdir(top) else []:
            if f.endswith(".v"):
                path.setdefault(f[:-2], []).append(f"{d}/{f}")
    for ps in path.values():
        for p in ps:
            deps[p] = required(root, p) & set(path)
    return path, deps


@functools.lru_cache(maxsize=None)
def on_layers(root, script):
    """Whether it names a directory of LAYERS (check-axioms.py lists all of them for every script)."""
    return any(d in code(root, s) for s in scripts(root, script) if not s.endswith("/check-axioms.py") for d in LAYERS)


@functools.lru_cache(maxsize=None)
def inputs(root, script):
    """(scripts, open prefixes, words of the scripts, .v files)"""
    ss = scripts(root, script)
    text = "\n".join(code(root, s) for s in sorted(ss))
    prefixes = {a for a, _ in OPEN.findall(text)} - {"docs/", "theories/", "evidence/", "registry/"}
    words = set(WORD.findall(text))
    starts = tuple(re.findall(r"\b([A-Z]\w*)\*\.v\b", text))       # glob("SD*.v")
    # the reports, freezes and manifests they name, whose text names theories
    named = {f"{d}/{f}" for d in ("docs", "scripts") for f in os.listdir(os.path.join(root, d))
             if f.endswith((".md", ".txt", ".tsv", ".json")) and (f in text or any(f"{d}/{f}".startswith(p) for p in prefixes))}
    for f in named:
        words |= set(WORD.findall(read(root, f)))
    if on_layers(root, script):
        for f in layers(root)[0]:
            words |= required(root, f)
    path, deps = modules(root)
    heads = {p for m, ps in path.items() for p in ps
             if m in words or starts and m.startswith(starts) or any(p.startswith(x) and x.strip("/") not in LIBS for x in prefixes)}
    todo = list(heads)
    while todo:
        for m in deps[todo.pop()]:
            for p in path[m]:
                if p not in heads:
                    heads.add(p); todo.append(p)
    return ss, prefixes, named, heads, text


def affected(root, script, changed):
    """{file: why} for the changed files that can affect the script."""
    ss, prefixes, named, vs, text = inputs(root, script)
    _, names, libs = layers(root)
    out = {}
    for f in changed:
        if not os.path.exists(os.path.join(root, f)):
            out[f] = "it is gone"
        elif f in ss or f in named:
            out[f] = "named"
        elif f.startswith("scripts/") and f.endswith((".py", ".sh")):
            continue
        elif f.endswith(".v") and os.path.dirname(f) in LIBS:
            if f in vs:
                out[f] = "a theory it rests on"
            elif on_layers(root, script) and (os.path.basename(f)[:-2] in names or libs & set(WORD.findall(read(root, f)))):
                out[f] = "it names a library built on the theories, or has the name of a file there"
        elif f.startswith(DATA):
            if os.path.basename(f) in text or any(f.startswith(p) for p in prefixes):
                out[f] = "under a path it names"
        elif f == "Makefile" or f.endswith(".md"):
            continue
        else:
            out[f] = "not known to be harmless"
    return out


if __name__ == "__main__":
    for f, why in affected(REPO, sys.argv[1], sys.argv[2:]).items():
        print(f"{f}: {why}")
