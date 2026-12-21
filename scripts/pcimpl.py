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


def rocq_sources(root, mod):
    return [p for p in glob.glob(os.path.join(root, '**', mod + '.v'), recursive=True)
            if '/_build/' not in p and '/.git/' not in p]


def find_def(root, ref):
    """ref is Module.name; True when a source of Module states it as a Theorem, Lemma or Corollary."""
    if '.' not in ref:
        return False
    mod, name = ref.split('.', 1)
    pat = re.compile(r'^\s*(Theorem|Lemma|Corollary)\s+' + re.escape(name) + r'\b', re.M)
    return any(pat.search(open(p, errors='replace').read()) for p in rocq_sources(root, mod))


def find_ctor(root, ref):
    """ref is Module.Name of an Inductive (a step relation)."""
    if '.' not in ref:
        return False
    mod, name = ref.split('.', 1)
    pat = re.compile(r'^\s*Inductive\s+' + re.escape(name) + r'\b', re.M)
    return any(pat.search(open(p, errors='replace').read()) for p in rocq_sources(root, mod))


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
