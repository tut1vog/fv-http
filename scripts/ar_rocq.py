"""Rocq source scanning for the proof asset registry (docs/asset-registry.md).

Shared by scripts/ar-check.py, scripts/ar-collect.py and scripts/ar-audit.py.
Only the Python standard library is used, so the registry can be checked
without a Rocq toolchain.

The scanner splits a .v file into sentences (a sentence ends at a `.`
followed by white space or the end of the file, outside comments and
strings), tracks Section and Module nesting, and finds a declaration by
its short name.  For a declaration it returns:

  - the statement: the sentence that declares it, comments removed and
    white space collapsed;
  - how the proof ends: Qed, Defined, Admitted, Abort, or BODY for a
    declaration whose sentence already holds its body (`:=`);
  - the proof text (for the computability basis);
  - the enclosing Sections and their context sentences (Variable,
    Hypothesis, Context, ...), whose binders Rocq adds to the statement
    when the section closes;
  - the module path (Modules, not Sections, extend the qualified name).

A mechanical reading of the statement into binders, premises and
conclusion is in `split_statement`; when the statement has a shape it
does not understand it says so (None) instead of guessing.
"""
import hashlib
import os
import re

# dune `rocq.theory` names by source directory (dune files of the repository).
LIBRARIES = {
    "theories": "FvHttp",
    "implementations/nginx/bridge": "FvNgxBridge",
    "implementations/nginx/model": "NginxFV",
    "common/compcert": "compcert.lib",
}
# VST units are staged into one theories/ directory per unit and compiled
# as NginxFV (implementations/nginx/tools/build-unit.sh).
VST_UNIT_PREFIX = "implementations/nginx/proofs/"

DECL_KINDS = ("Theorem", "Lemma", "Corollary", "Proposition", "Fact", "Remark",
              "Example", "Definition", "Fixpoint", "CoFixpoint", "Inductive",
              "CoInductive", "Record", "Structure", "Class", "Instance")
THEOREM_KINDS = ("Theorem", "Lemma", "Corollary", "Proposition", "Fact", "Remark", "Example")
PROOF_ENDS = ("Qed", "Defined", "Admitted", "Abort", "Save")
CONTEXT_KINDS = ("Variable", "Variables", "Hypothesis", "Hypotheses", "Context",
                 "Let", "Parameter", "Parameters", "Axiom", "Axioms", "Conjecture")


def library_of(path):
    """(library, staged) for a repository-relative .v path, or (None, False)."""
    d = os.path.dirname(path)
    if d in LIBRARIES:
        return LIBRARIES[d], False
    if path.startswith(VST_UNIT_PREFIX):
        return "NginxFV", True
    return None, False


def sentences(text):
    """List of (start_offset, raw_sentence_text_without_final_dot, clean_text).

    clean_text has comments removed; strings are kept verbatim."""
    out = []
    i, n = 0, len(text)
    start = 0
    buf = []
    while i < n:
        c = text[i]
        if text.startswith("(*", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("(*", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("*)", i):
                    depth, i = depth - 1, i + 2
                elif text[i] == '"':
                    i += 1
                    while i < n and text[i] != '"':
                        i += 1
                    i += 1
                else:
                    i += 1
            buf.append(" ")
            continue
        if c == '"':
            j = i + 1
            while j < n:
                if text[j] == '"':
                    if j + 1 < n and text[j + 1] == '"':
                        j += 2
                        continue
                    break
                j += 1
            buf.append(text[i:j + 1])
            i = j + 1
            continue
        if c == "." and (i + 1 == n or text[i + 1].isspace()) and not (i > 0 and text[i - 1] == "."):
            clean = "".join(buf)
            out.append((start, text[start:i], clean))
            buf = []
            i += 1
            start = i
            continue
        buf.append(c)
        i += 1
    if "".join(buf).strip():
        out.append((start, text[start:], "".join(buf)))
    return out


def norm(s):
    return " ".join(s.split())


def sha256(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


_BULLET = re.compile(r"^[\s\-\+\*\{\}]*")
_HEAD = re.compile(r"^\s*(?:#\[[^\]]*\]\s*)?(?:(?:Local|Global|Program|Polymorphic|Monomorphic)\s+)*([A-Z][A-Za-z]*)\b\s*([A-Za-z_][A-Za-z_0-9']*)?")


class Decl:
    def __init__(self, **kw):
        self.__dict__.update(kw)


def scan(path, text=None):
    """All declarations of a file: {short_name: [Decl, ...]} (a name can be
    declared in two Sections or Modules of one file)."""
    if text is None:
        with open(path, encoding="utf-8") as f:
            text = f.read()
    sents = sentences(text)
    line_of = _line_index(text)
    decls = {}
    stack = []          # [("Section"|"Module", name, [context sentences])]
    k = 0
    while k < len(sents):
        off, raw, clean = sents[k]
        body = _BULLET.sub("", clean) if not clean.lstrip().startswith("{|") else clean
        m = _HEAD.match(body)
        word, name = (m.group(1), m.group(2)) if m else (None, None)
        if word == "Section" and name:
            stack.append(["Section", name, []])
        elif word == "Module" and name:
            rest = body[m.end():]
            if name == "Type":
                n2 = re.match(r"\s*([A-Za-z_][A-Za-z_0-9']*)", rest)
                stack.append(["ModuleType", n2.group(1) if n2 else "?", []])
            elif ":=" not in rest:
                stack.append(["Module", name, []])
        elif word == "End" and name:
            for j in range(len(stack) - 1, -1, -1):
                if stack[j][1] == name:
                    del stack[j:]
                    break
        elif word in CONTEXT_KINDS and stack:
            stack[-1][2].append(norm(clean))
        if word in DECL_KINDS and name:
            first_line = line_of(off + _first_token(raw))
            statement = norm(body)
            end, proof, j = "BODY", "", k
            if word in THEOREM_KINDS or (word in ("Definition", "Fixpoint", "CoFixpoint", "Instance")
                                         and ":=" not in _strip_strings(body)):
                end, j, proof = _proof_end(sents, k)
            d = Decl(kind=word, name=name, file=path, line=first_line,
                     statement=statement, end=end, proof=proof,
                     sections=[(s[1], list(s[2])) for s in stack if s[0] == "Section"],
                     modules=[s[1] for s in stack if s[0] in ("Module", "ModuleType")],
                     in_module_type=any(s[0] == "ModuleType" for s in stack))
            decls.setdefault(name, []).append(d)
            k = j
        k += 1
    return decls


def _first_token(raw):
    """Offset in raw of the first character outside white space and comments."""
    i, n = 0, len(raw)
    while i < n:
        if raw[i].isspace():
            i += 1
        elif raw.startswith("(*", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if raw.startswith("(*", i):
                    depth, i = depth + 1, i + 2
                elif raw.startswith("*)", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            return i
    return 0


def _strip_strings(s):
    return re.sub(r'"(?:[^"]|"")*"', '""', s)


def _proof_end(sents, k):
    """(end, index of the closing sentence, proof text) for the statement at k."""
    proof = []
    for j in range(k + 1, len(sents)):
        c = norm(_BULLET.sub("", sents[j][2]))
        w = c.split(" ")[0] if c else ""
        if w in PROOF_ENDS:
            return ("Qed" if w == "Save" else w), j, " ".join(proof)
        if w in DECL_KINDS and j > k + 1 and not proof:
            break
        proof.append(c)
    return "UNKNOWN", k, " ".join(proof)


def _line_index(text):
    starts = [0]
    for i, c in enumerate(text):
        if c == "\n":
            starts.append(i + 1)
    import bisect

    def line(off):
        return bisect.bisect_right(starts, off)
    return line


def find(root, rel, short):
    """The unique declaration `short` of root/rel, or an error string."""
    p = os.path.join(root, rel)
    if not os.path.isfile(p):
        return f"source file {rel} does not exist"
    ds = scan(p).get(short, [])
    if not ds:
        return f"{short} is not declared in {rel}"
    if len(ds) > 1:
        return f"{short} is declared {len(ds)} times in {rel}"
    return ds[0]


def qualified(rel, d):
    lib, _ = library_of(rel)
    if lib is None:
        return None
    mod = os.path.splitext(os.path.basename(rel))[0]
    return ".".join([lib, mod] + d.modules + [d.name])


# ---------------------------------------------------------------------------
# Mechanical statement reading.

_TOK = re.compile(r"<->|->|=>|:=|::|[()\[\]{},:|]|[A-Za-z_][A-Za-z_0-9'.]*|\S")
_BINDER_KW = ("forall", "exists", "exists2", "fun", "let", "match", "if", "fix", "cofix")


def split_statement(statement):
    """Read `Kind name binders : body` into binders, premises, conclusion.

    Returns a dict {binders: [str], premises: [str], conclusion: str} or
    None when the shape is not understood.  Binders are the binder groups
    before the colon and those of leading `forall`s; premises are the
    top-level `->` antecedents, read through nested `forall`s at the
    top level (A -> forall x, B -> C gives binders x, premises A, B)."""
    s = statement
    m = _HEAD.match(s)
    if not m or not m.group(2):
        return None
    rest = s[m.end():]
    i = _top_index(rest, ":")
    if i < 0:
        return None
    pre, body = rest[:i].strip(), rest[i + 1:].strip()
    if m.group(1) not in THEOREM_KINDS:
        j = _top_assign(body)          # a definition: its type ends at `:=`
        if j >= 0:
            body = body[:j].strip()
    binders = _binder_groups(pre)
    if binders is None:
        return None
    premises = []
    while True:
        body = body.strip()
        if body.startswith("forall ") or body.startswith("forall("):
            c = _top_index(body, ",")
            if c < 0:
                return None
            g = _binder_groups(body[len("forall"):c].strip())
            if g is None:
                return None
            binders += g
            body = body[c + 1:]
            continue
        parts = _top_arrows(body)
        if parts is None:
            return None
        if len(parts) == 1:
            break
        premises += [p.strip() for p in parts[:-1]]
        body = parts[-1]
    return {"binders": binders, "premises": premises, "conclusion": norm(body)}


def _top_index(s, ch):
    d = 0
    for i, c in enumerate(s):
        if c in "([{":
            d += 1
        elif c in ")]}":
            d -= 1
        elif c == ch and d == 0:
            if ch == ":" and (s[i:i + 2] in (":=", "::") or (i and s[i - 1] == ":")):
                continue
            return i
    return -1


def _top_assign(s):
    d = 0
    for i, c in enumerate(s):
        if c in "([{":
            d += 1
        elif c in ")]}":
            d -= 1
        elif d == 0 and s.startswith(":=", i):
            return i
    return -1


def _binder_groups(pre):
    """Split `x y (a b : T) {C : U} '(p, q)` into groups; None if odd."""
    out, i, n = [], 0, len(pre)
    while i < n:
        c = pre[i]
        if c.isspace():
            i += 1
            continue
        if c in "({[" or (c in "'`" and i + 1 < n and pre[i + 1] in "({["):
            # `{C x} and `(C x) are generalized (type class) binders
            j = _match_close(pre, i + (1 if c in "'`" else 0))
            if j < 0:
                return None
            out.append(norm(pre[i:j + 1]))
            i = j + 1
            continue
        m = re.match(r"[A-Za-z_][A-Za-z_0-9']*", pre[i:])
        if not m:
            return None
        out.append(m.group(0))
        i += m.end()
    return out


def _match_close(s, i):
    pairs = {"(": ")", "{": "}", "[": "]"}
    stack = [pairs[s[i]]]
    j = i + 1
    while j < len(s):
        c = s[j]
        if c in pairs:
            stack.append(pairs[c])
        elif stack and c == stack[-1]:
            stack.pop()
            if not stack:
                return j
        j += 1
    return -1


def _top_arrows(body):
    """Split at top-level `->`; stop at a top-level binder keyword (its
    scope runs to the end).  None if brackets do not balance."""
    toks = [(m.start(), m.group(0)) for m in _TOK.finditer(body)]
    d, cuts = 0, []
    for pos, t in toks:
        if t in ("(", "[", "{"):
            d += 1
        elif t in (")", "]", "}"):
            d -= 1
            if d < 0:
                return None
        elif d == 0 and t in _BINDER_KW:
            # The binder's scope runs to the end: no `->` after it is at
            # the top level.  A piece that starts with `forall` is read
            # again by the caller (A -> forall x, B -> C).
            break
        elif d == 0 and t == "->":
            cuts.append(pos)
    parts, last = [], 0
    for c in cuts:
        parts.append(body[last:c])
        last = c + 2
    parts.append(body[last:])
    return parts
