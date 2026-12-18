#!/usr/bin/env python3
"""SD37 (review SD-R14): theorem signature audit and premise-usage audit
of the SD branch.

scripts/sd-premises.sh (SD35) marks a contract when its name occurs
anywhere in a theorem's checked type.  That cannot tell a premise from a
conclusion, a positive from a negated occurrence, or a contract reached
only through another definition.  This script separates them.

For every Theorem, Lemma and Corollary in theories/SD*.v it asks Rocq
for `Print`, under `Set Printing All` (notations off: `->` is printed as
`forall (_ : _)`, `~` as `not`), and reads:

  * the checked type, split into its leading binders (the premises, after
    the sections close) and the rest (the conclusion);
  * the proof term's leading `fun` binders, matched to the type's binders
    by position.  A premise whose binder is `_`, or whose name never
    occurs again in the term, is not used by the proof.  Shadowing can
    only make an unused premise look used, never the reverse.  A premise
    beyond the term's leading `fun` binders is undetermined.
  * the definitions the premise types mention, followed through the SD
    and CompTrace definitions, for contracts reached only by unfolding.

Cells: P premise used by the proof term; p premise NOT used by it; P?
premise, use undetermined; C in the conclusion; N in the conclusion under
`not`; d reached only through a definition in a premise.

Run inside `nix develop`.  Usage:
  scripts/sd-signature.py                 print the generated section
  scripts/sd-signature.py --check FILE    exit 1 if FILE's generated
                                          section differs
"""
import pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
TOKS = ["Exec", "Reach", "RunRec", "faithful_tr", "accept_stable", "StableOn", "MsgFaithful", "MsgStable",
        "HeadFaithful", "WHead", "UWF", "DWF", "InRange", "HeadAgree", "Incr", "Within"]
BEGIN, END = "<!-- sd-signature:begin -->", "<!-- sd-signature:end -->"
FOLLOW = re.compile(r"^(SD[A-Za-z0-9]*|CompTrace|CompStream)\.")
QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")

mods = sorted(p.stem for p in (root / "theories").glob("SD*.v"))
names = []
for m in mods:
    for line in (root / "theories" / f"{m}.v").read_text().splitlines():
        mm = re.match(r"^\s*(Theorem|Lemma|Corollary) ([A-Za-z_0-9']+)", line)
        if mm:
            names.append(f"{m}.{mm.group(2)}")


def rocq(cmds):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Sig.v"
        f.write_text("From FvHttp Require " + " ".join(mods) + ".\n"
                     "Set Printing All.\nSet Printing Width 1000000.\nSet Printing Depth 100000000.\n" + cmds)
        r = subprocess.run(["rocq", "c", "-R", "_build/default/theories", "FvHttp", str(f)],
                           cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout + r.stderr)
            sys.exit(2)
        return r.stdout


MARK = "Check (I : True).\n"


def print_each(keys):
    """Print every key; one output chunk per key, cut at a marker."""
    out = rocq("".join(f"Print {k}.\n" + MARK for k in keys))
    chunks = re.split(r"^I : True\n\s*: True\n", out, flags=re.M)
    if len(chunks) != len(keys) + 1:
        sys.exit(f"error: {len(chunks) - 1} Print outputs for {len(keys)} names")
    return dict(zip(keys, chunks))


def split_print(keys):
    """name -> (body, type) of theorems."""
    res = {}
    for n, chunk in print_each(keys).items():
        head, _, rest = chunk.partition(" =")
        body, _, rest = rest.partition("\n     : ")
        ty = rest.split("\n\n")[0]
        res[n] = (" ".join(body.split()), " ".join(ty.split()))
    return res


def close_paren(s, i):
    """s[i] == '('; index just after the matching ')'."""
    d = 0
    for k in range(i, len(s)):
        if s[k] == "(":
            d += 1
        elif s[k] == ")":
            d -= 1
            if d == 0:
                return k + 1
    raise ValueError("unbalanced")


def top_index(s, pat, i=0):
    """First depth-0 occurrence of pat in s from i."""
    d = 0
    k = i
    while k < len(s):
        c = s[k]
        if c == "(":
            d += 1
        elif c == ")":
            d -= 1
        elif d == 0 and s.startswith(pat, k):
            return k
        k += 1
    return -1


def binder_groups(s, kw, sep):
    """Parse `kw (x y : T) (z : U) sep rest` (or `kw x : T sep rest`).
    Returns ([(name, type)], rest) or None if s does not start with kw."""
    if not s.startswith(kw + " "):
        return None
    k = len(kw) + 1
    out = []
    if s[k] == "(":
        while k < len(s) and s[k] == "(":
            e = close_paren(s, k)
            grp = s[k + 1:e - 1]
            c = top_index(grp, " : ")
            for n in grp[:c].split():
                out.append((n, grp[c + 3:]))
            k = e
            while k < len(s) and s[k] == " ":
                k += 1
        if not s.startswith(sep, k):
            return None
        return out, s[k + len(sep):].lstrip()
    e = top_index(s, sep, k)
    if e < 0:
        return None
    grp = s[k:e]
    c = top_index(grp, " : ")
    for n in grp[:c].split():
        out.append((n, grp[c + 3:]))
    return out, s[e + len(sep):].lstrip()


def binders(s, kw, sep):
    out = []
    while True:
        r = binder_groups(s, kw, sep)
        if r is None:
            return out, s
        bs, s = r
        out += bs


def has(tok, text):
    return re.search(r"(?<![\w'])" + re.escape(tok) + r"(?![\w'])", text) is not None


def negated_spans(text):
    spans = []
    for m in re.finditer(r"(?<![\w'.])not (?=\S)", text):
        k = m.end()
        if text[k] == "(":
            spans.append((k, close_paren(text, k)))
        else:
            e = re.match(r"[\w'.]+", text[k:])
            spans.append((k, k + (e.end() if e else 0)))
    return spans


def concl_marks(tok, text):
    pos = neg = False
    spans = negated_spans(text)
    for m in re.finditer(r"(?<![\w'])" + re.escape(tok) + r"(?![\w'])", text):
        if any(a <= m.start() < b for a, b in spans):
            neg = True
        else:
            pos = True
    return ("C" if pos else "") + ("N" if neg else "")


thms = split_print(names)

# Definitions reachable from premise types: SD and CompTrace constants.
defs = {}
def deps(text):
    return {q for q in QNAME.findall(text) if FOLLOW.match(q)}
todo = set()
for n in names:
    todo |= deps(thms[n][1])
while todo - set(defs) - set(thms):
    batch = sorted(todo - set(defs) - set(thms))
    got = {q: " ".join(c.split("\nArguments")[0].split()) for q, c in print_each(batch).items()}
    defs.update(got)
    for q, t in got.items():
        todo |= deps(t)

closure_memo = {}
def closure(q, seen=()):
    if q in closure_memo:
        return closure_memo[q]
    if q in seen or q not in defs:
        return set()
    body = defs[q]
    toks = {t for t in TOKS if has(t, body)}
    for r in deps(body):
        if r != q:
            toks |= closure(r, seen + (q,))
    closure_memo[q] = toks
    return toks


rows, stab, unused = [], [], []
for n in names:
    body, ty = thms[n]
    tb, concl = binders(ty, "forall", ",")
    fb, rest = binders(body, "fun", "=>")
    cells = {}
    prem_text = ""
    for idx, (bn, bt) in enumerate(tb):
        prem_text += " " + bt
        found = [t for t in TOKS if has(t, bt)]
        if not found:
            continue
        if idx < len(fb):
            fname = fb[idx][0]
            later = " ".join(x[1] for x in fb[idx + 1:]) + " " + rest
            mark = "p" if fname == "_" or not has(fname, later) else "P"
        else:
            mark = "P?"
        for t in found:
            cur = cells.get(t, "")
            if mark not in cur.split("/"):
                cells[t] = mark if not cur else cur + "/" + mark
        if mark == "p":
            unused.append((n, bt))
    for t in TOKS:
        c = concl_marks(t, concl)
        if c:
            cells[t] = (cells[t] + "/" if t in cells else "") + c
    direct = {t for t in TOKS if has(t, prem_text)}
    ind = set()
    for q in deps(prem_text):
        ind |= closure(q)
    for t in sorted(ind - direct - set(cells)):
        cells[t] = "d"
    if cells:
        rows.append((n, cells))
    if any(has(t, prem_text) for t in ("Exec", "Reach", "RunRec")):
        st = [t for t in ("accept_stable", "StableOn") if has(t, prem_text)]
        stab.append((n, st))

lines = [BEGIN, "",
         f"{len(rows)} of {len(names)} SD results mention a contract; "
         f"{sum(1 for _, c in rows for v in c.values() if 'P?' in v.split('/'))} premise cells are undetermined; "
         f"{len(unused)} contract premises are unused by their proof terms.", "",
         "| theorem | " + " | ".join(TOKS) + " |", "| --- |" + " --- |" * len(TOKS)]
for n, c in rows:
    lines.append("| `" + n + "` | " + " | ".join(c.get(t, "") for t in TOKS) + " |")
lines += ["", "Stability premise of every result about executions (`Exec`, `Reach` or `RunRec` among its premises):", "",
          "| theorem | stability premise |", "| --- | --- |"]
for n, st in stab:
    lines.append("| `" + n + "` | " + (", ".join("`" + s + "`" for s in st) if st else "none") + " |")
if unused:
    lines += ["", "Contract premises not used by the proof term:", ""]
    lines += ["- `" + n + "`: `" + (bt if len(bt) < 120 else bt[:117] + "...") + "`" for n, bt in unused]
lines += ["", END]
gen = "\n".join(lines) + "\n"

if len(sys.argv) == 3 and sys.argv[1] == "--check":
    doc = pathlib.Path(sys.argv[2]).read_text()
    a, b = doc.find(BEGIN), doc.find(END)
    if a < 0 or b < 0 or doc[a:b + len(END)] + "\n" != gen:
        sys.stderr.write(f"error: generated section of {sys.argv[2]} is stale; rerun scripts/sd-signature.py\n")
        sys.exit(1)
    print(f"sd-signature: {sys.argv[2]} up to date ({len(rows)} rows)")
else:
    sys.stdout.write(gen)
