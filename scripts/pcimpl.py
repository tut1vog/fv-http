"""PC112, PC113, PC117, PC118: shared readers for the implementation
conformance method.

- implementations/<id>/pc-source/impl.json: one descriptor per
  implementation (format pc-impl/1): version, upstream source, build,
  configuration, input domain, run environment, trust rows, the source
  audit tables and model, the evidence theorems and the claim;
- docs/pc-compositions.json: the compositions of implementations
  (format pc-compositions/1);
- docs/pc-evidence.tsv: the evidence rows (scripts/check-pc-evidence.py).

Nothing here decides an evidence level: the readers only collect what the
files say, and the checkers compare them.
"""
import csv, glob, json, os, re

CATS = {
    'config': {'config'},
    'input_domain': {'domain', 'writes'},
    'runtime': {'runcond', 'domain'},
    'trust': {'trust'},
}
REQUIRED = ['format', 'id', 'name', 'role', 'version', 'language', 'upstream', 'build', 'config', 'input_domain',
            'runtime', 'trust', 'source_audit', 'evidence']


def lst(x):
    return [] if x in ('-', '') else x.split()


def load_impls(root):
    out = {}
    for p in sorted(glob.glob(os.path.join(root, 'implementations', '*', 'pc-source', 'impl.json'))):
        with open(p) as f:
            d = json.load(f)
        d['_path'] = os.path.relpath(p, root)
        d['_dir'] = os.path.basename(os.path.dirname(os.path.dirname(p)))
        out[d.get('id', d['_dir'])] = d
    return out


def load_compositions(root):
    p = os.path.join(root, 'docs', 'pc-compositions.json')
    if not os.path.exists(p):
        return []
    with open(p) as f:
        return json.load(f).get('compositions', [])


def load_evidence(root, tsv=None):
    tsv = tsv or os.path.join(root, 'docs', 'pc-evidence.tsv')
    with open(tsv, newline='') as f:
        return {r['id']: r for r in csv.DictReader(f, delimiter='\t')}


_V_FILES = {}
_TEXT = {}


def _v_index(root):
    root = os.path.abspath(root)
    if root not in _V_FILES:
        idx = {}
        for dp, dn, fn in os.walk(root, followlinks=True):
            dn[:] = [d for d in dn if d not in ('_build', '.git', 'node_modules')]
            for f in fn:
                if f.endswith('.v'):
                    idx.setdefault(f[:-2], []).append(os.path.join(dp, f))
        _V_FILES[root] = idx
    return _V_FILES[root]


def rocq_sources(root, mod):
    return sorted(_v_index(root).get(mod, []))


def read_text(p):
    if p not in _TEXT:
        _TEXT[p] = open(p, errors='replace').read()
    return _TEXT[p]


def find_def(root, ref):
    """ref is Module.name; True when a source of Module states it as a Theorem, Lemma or Corollary."""
    if '.' not in ref:
        return False
    mod, name = ref.split('.', 1)
    pat = re.compile(r'^\s*(Theorem|Lemma|Corollary)\s+' + re.escape(name) + r'\b', re.M)
    return any(pat.search(read_text(p)) for p in rocq_sources(root, mod))


def find_ctor(root, ref):
    """ref is Module.Name of an Inductive (a step relation)."""
    if '.' not in ref:
        return False
    mod, name = ref.split('.', 1)
    pat = re.compile(r'^\s*Inductive\s+' + re.escape(name) + r'\b', re.M)
    return any(pat.search(read_text(p)) for p in rocq_sources(root, mod))


def closure(ev, i, cols=('deps', 'trust')):
    seen, todo = set(), [i]
    while todo:
        x = todo.pop()
        for c in cols:
            for y in lst(ev[x][c]) if x in ev else []:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
    return seen


def rocq_size(root, files):
    lines = thms = 0
    for f in files:
        p = os.path.join(root, f)
        if os.path.exists(p):
            s = open(p, errors='replace').read()
            lines += s.count('\n')
            thms += len(re.findall(r'^\s*(?:Theorem|Lemma|Corollary)\s+\w+', s, re.M))
    return lines, thms


def source_rows(root, d):
    p = os.path.join(root, d['source_audit']['dir'], 'source-map.tsv')
    rows = [r for r in csv.reader((l for l in open(p) if not l.startswith('#')), delimiter='\t')]
    head, body = rows[0], [dict(zip(rows[0], r)) for r in rows[1:] if r]
    return body


# PC-F26: nothing below names an implementation.  The implementation
# keys, the tags a claim needs for each, the premise vocabulary and the
# claims are read from the descriptors and the composition list.

REQ_ALL = {'init', 'internal', 'obs', 'envback', 'trust'}


def keys(impls):
    return {d['evidence']['impl_key'] for d in impls.values()}


def families(impl, ks):
    """The implementation keys an impl column names (tokens split on blanks and '+')."""
    toks = set(re.split(r'[\s+]+', impl))
    return {k for k in ks if k in toks}


def required_tags(impls):
    return {d['evidence']['impl_key']: set(d['evidence'].get('required_tags', [])) for d in impls.values()}


def allowed_tags(impls):
    out = set(REQ_ALL)
    for d in impls.values():
        out |= set(d['evidence'].get('required_tags', [])) | set(d['evidence'].get('optional_tags', []))
    return out


def premise_vocab(impls):
    out = set()
    for d in impls.values():
        out |= set(d['evidence'].get('premise_names', []))
    return out


def registered_claims(impls, comps):
    return {d['evidence']['claim'] for d in impls.values()} | {c['claim'] for c in comps}


def load_premises(root, path=None):
    path = path or os.path.join(root, 'docs', 'pc-premises.tsv')
    if not os.path.exists(path):
        return []
    with open(path, newline='') as f:
        return [r for r in csv.DictReader((l for l in f if not l.startswith('#')), delimiter='\t')]


def rocq_theorem(src_root, ref):
    """(file, statement text, section hypotheses) of Module.name, or None.

    The statement is the text from the name to the first Proof or ':='.
    The section hypotheses are the names declared by Hypothesis,
    Hypotheses or Context in the Sections that enclose the theorem: an
    over-approximation of the premises Rocq adds when the section closes
    (it adds only those the proof uses)."""
    if '.' not in ref:
        return None
    mod, name = ref.split('.', 1)
    head = re.compile(r'^\s*(Theorem|Lemma|Corollary)\s+' + re.escape(name) + r'\b')
    for p in rocq_sources(src_root, mod):
        lines = read_text(p).split('\n')
        stack = []
        for n, ln in enumerate(lines):
            m = re.match(r'\s*Section\s+(\w+)\s*\.', ln)
            if m:
                stack.append((m.group(1), []))
                continue
            m = re.match(r'\s*End\s+(\w+)\s*\.', ln)
            if m and stack and stack[-1][0] == m.group(1):
                stack.pop()
                continue
            m = re.match(r'\s*(Hypothesis|Hypotheses|Context)\s+(.*)', ln)
            if m and stack:
                rest = m.group(2)
                if m.group(1) == 'Hypothesis':
                    names = re.findall(r'^(\w+)', rest)
                else:
                    names = re.findall(r'[({]\s*([\w\s]+?)\s*:', rest) or re.findall(r'^(\w+)', rest)
                    names = [x for g in names for x in g.split()]
                stack[-1][1].extend(names)
            if head.match(ln):
                text = '\n'.join(lines[n:])
                t = re.match(r'(.*?)(?=^\s*Proof\b|:=)', text, re.S | re.M)
                return p, (t.group(1) if t else text), [h for _, hs in stack for h in hs]
    return None


def mentions(text, name):
    return re.search(r"(?<![\w'.])(?:\w+\.)*" + re.escape(name) + r"(?![\w'])", text) is not None


def closure_from(ev, starts, cols, skip=frozenset()):
    seen, todo = set(), list(starts)
    while todo:
        x = todo.pop()
        for c in cols:
            for y in lst(ev[x].get(c, '-')) if x in ev else []:
                if c == 'premises' and y in skip:
                    continue
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
    return seen


def dischargers(ev, rows):
    return {x for x in rows if x in ev and lst(ev[x].get('discharges', '-'))}


def claim_closure(ev, i):
    """PC121, PC124: what row i rests on.

    logic: rows reached by deps and trust (the derivation and its source
      trust; a discharging row must be here);
    discharged: for a composed row, the 'alone' rows that the composed
      rows in logic discharge;
    full: rows reached by deps, trust and premises (the explicit
      premises of the machine theorems, PC122), where a premise edge into
      a discharged row is not followed: the composition proves it.
    Witnesses and auxiliary rows are never followed."""
    logic = closure_from(ev, [i], ('deps', 'trust'))
    dis = set()
    if ev[i]['scope'] == 'composed':
        for x in dischargers(ev, logic):
            dis |= set(lst(ev[x]['discharges']))
    full = closure_from(ev, [i], ('deps', 'trust', 'premises'), frozenset(dis))
    return {'logic': logic, 'discharged': dis, 'full': full}


def row_of_theorem(ev, ref):
    return [i for i, d in ev.items() if ref in lst(d.get('ref', '-'))]


def find_definition(root, ref):
    """ref is Module.name of a Definition or Fixpoint."""
    if '.' not in ref:
        return False
    mod, name = ref.split('.', 1)
    pat = re.compile(r'^\s*(Definition|Fixpoint)\s+' + re.escape(name) + r'\b', re.M)
    return any(pat.search(read_text(p)) for p in rocq_sources(root, mod))


# PC-F26: the audit kinds of machine rows.  'closed' is the repository's
# own Print Assumptions list; the others come with the implementation
# that needs them (descriptor evidence.audits): file and pattern (with
# {ref}) where the theorem must be printed, or a baseline table for
# units ('<kind>:*'), and the source directories ({unit}) to find it in.
AUDIT_CLOSED = {'id': 'closed', 'file': 'scripts/check-assumptions.sh',
                'pattern': r'^Print Assumptions {ref}\.$',
                'text': 'scripts/check-assumptions.sh runs Print Assumptions and requires "Closed under the global context"'}


def audits(impls):
    out = {'closed': AUDIT_CLOSED}
    for d in impls.values():
        for a in d['evidence'].get('audits', []):
            out[a['id']] = a
    return out
