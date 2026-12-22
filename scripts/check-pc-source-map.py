#!/usr/bin/env python3
"""PC81, PC82, PC89, PC92, PC113: check the source audit tables of an
implementation, implementations/<impl>/pc-source/ (--impl ID, default nginx).

- fingerprints.tsv: the files of the pinned source the audit reads, with sha256;
- source-map.tsv: function -> stage -> constructors of the descriptor's step relation;
- istep-basis.tsv: constructor -> source rows, or the reason it is not the
  implementation's code.

PC113: nothing here names an implementation.  The model, its step
relation and initial predicate, the connection rows, the source tree's
environment variable, the audit document and where function-body
evidence is looked up all come from the implementation's descriptor
implementations/<impl>/pc-source/impl.json (scripts/check-pc-impl.py
checks it): IMPLS is read from the descriptors.

Checks, always:
- istep-basis.tsv lists exactly the initial predicate and the constructors of the step relation;
- a 'source' constructor names rows, each of which names it back; an
  'abstraction' constructor names no row and gives a reason;
- every constructor a source-map row names is a 'source' constructor that
  lists the row;
- every file is in fingerprints.tsv; corr is review or open, never machine
  (a VST proof of a function body does not make the correspondence a
  machine proof); every body id is found where the descriptor's
  body_evidence says: a table (an id with the given prefix at the start
  of a line of the given file; nginx: VST units in
  docs/impl-closure-map.tsv, contract links in contract-links.tsv) or a
  machine row of docs/pc-evidence.tsv about the implementation (HAProxy); every audit id is a row of
  docs/pc-evidence.tsv; an open row names a finding (FA..) that
  the descriptor's audit document lists;
- the descriptor's connection-level rows (nginx N5, N6, N7, N13; HAProxy
  H5, H6, H7, H12) of docs/pc-evidence.tsv are still not machine.

With the descriptor's src_env (NGINX_SRC, HAPROXY_SRC) set to the source
tree: every file's sha256 and every function's line.

PC125: --impl takes any descriptor under --root, and --src says where
the Rocq model is when --root is not the repository (a component
kept outside the repository tree).  The step relation needs at least one
constructor (PC-F26: the old minimum of five was a property of the two
HTTP cases, not of the method).
"""
import argparse, csv, hashlib, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pcimpl  # noqa: E402

COLS_F = ['file', 'sha256', 'role']
COLS_S = ['id', 'stage', 'file', 'line', 'function', 'istep', 'audit', 'body', 'corr', 'note']
COLS_B = ['constructor', 'basis', 'rows', 'reason']
CORR = {'review', 'open'}


def load_impls(root):
    out = {}
    for i, d in pcimpl.load_impls(root).items():
        sa = d['source_audit']
        out[i] = {'model': tuple(sa['model'].split('/')), 'step': sa['step'], 'init': sa['init'],
                  'conn': tuple(sa['conn_rows']), 'src': d['upstream']['src_env'], 'doc': os.path.basename(sa['doc']),
                  'body': sa['body_evidence'], 'key': d['evidence']['impl_key']}
    return out


IMPLS = load_impls(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

def read(path, cols):
    rows = [r for r in csv.reader((l for l in open(path) if not l.startswith('#')), delimiter='\t')]
    if not rows or rows[0] != cols:
        raise SystemExit(f'{path}: header must be ' + '\t'.join(cols))
    return [dict(zip(cols, r)) for r in rows[1:] if r]


def lst(x):
    return [] if x == '-' else x.split()


def istep_ctors(root, cfg):
    s = open(os.path.join(cfg.get('src_root') or root, *cfg['model'])).read()
    i = s.index('Inductive ' + cfg['step'] + ' ')
    j = s.index('.\n', s.index(':=', i))
    return re.findall(r'^\s*\|\s*([A-Z][A-Za-z0-9_]*)\b', s[i:j], re.M)


def check(root, d, impl='nginx', cfg=None, src=None):
    cfg = dict(cfg or load_impls(root)[impl])
    cfg['src_root'] = src or cfg.get('src_root') or root
    errs = []
    fp = read(os.path.join(d, 'fingerprints.tsv'), COLS_F)
    sm = read(os.path.join(d, 'source-map.tsv'), COLS_S)
    ba = read(os.path.join(d, 'istep-basis.tsv'), COLS_B)
    files = {r['file']: r['sha256'] for r in fp}
    for r in fp:
        if not re.fullmatch(r'[0-9a-f]{64}', r['sha256']):
            errs.append(f'fingerprints: {r["file"]}: bad sha256')
    tables = []
    for b in cfg['body']:
        if b['kind'] == 'table':
            ids = set()
            for l in open(os.path.join(root, b['file'])):
                if l.startswith(b['prefix']) and '\t' in l:
                    ids.add(l.split('\t')[0])
            tables.append((b['prefix'], ids))
    by_ev = any(b['kind'] == 'evidence' for b in cfg['body'])
    ev = {}
    with open(os.path.join(root, 'docs', 'pc-evidence.tsv'), newline='') as f:
        for r in csv.DictReader(f, delimiter='\t'):
            ev[r['id']] = r
    audit_md = os.path.join(root, 'docs', cfg['doc'])
    audit_txt = open(audit_md).read() if os.path.exists(audit_md) else ''
    ctors = istep_ctors(root, cfg)
    if not ctors:
        errs.append(f'{cfg["step"]}: no constructor found')
    want = [cfg['init']] + ctors
    basis = {}
    for r in ba:
        if r['constructor'] in basis:
            errs.append(f'istep-basis: {r["constructor"]} twice')
        basis[r['constructor']] = r
    for c in want:
        if c not in basis:
            errs.append(f'istep-basis: {c} (a constructor of {cfg["step"]}) is missing')
    for c in basis:
        if c not in want:
            errs.append(f'istep-basis: {c} is not a constructor of {cfg["step"]}')
    by_id = {}
    for r in sm:
        if r['id'] in by_id:
            errs.append(f'source-map: {r["id"]} twice')
        by_id[r['id']] = r
    for c, r in basis.items():
        rows = lst(r['rows'])
        if r['basis'] == 'source':
            if not rows:
                errs.append(f'istep-basis: {c}: source basis with no row')
            for x in rows:
                if x not in by_id:
                    errs.append(f'istep-basis: {c}: unknown row {x}')
                elif c not in lst(by_id[x]['istep']):
                    errs.append(f'istep-basis: {c}: row {x} does not name {c}')
        elif r['basis'] == 'abstraction':
            if rows:
                errs.append(f'istep-basis: {c}: abstraction basis names rows')
            if r['reason'] in ('', '-'):
                errs.append(f'istep-basis: {c}: abstraction basis without a reason')
        else:
            errs.append(f'istep-basis: {c}: basis must be source or abstraction')
    for i, r in by_id.items():
        if r['file'] not in files:
            errs.append(f'source-map: {i}: {r["file"]} not in fingerprints.tsv')
        if not r['line'].isdigit():
            errs.append(f'source-map: {i}: bad line {r["line"]}')
        if r['corr'] not in CORR:
            errs.append(f'source-map: {i}: corr must be review or open, not {r["corr"]}')
        for c in lst(r['istep']):
            b = basis.get(c)
            if b is None or b['basis'] != 'source' or i not in lst(b['rows']):
                errs.append(f'source-map: {i}: {c} does not list this row in istep-basis.tsv')
        for x in lst(r['body']):
            ok = any(x.startswith(pre) and x in ids for pre, ids in tables) or \
                (by_ev and x in ev and ev[x]['kind'] == 'machine' and cfg['key'] in ev[x]['impl'])
            if not ok:
                errs.append(f'source-map: {i}: unknown body evidence {x}')
        for x in lst(r['audit']):
            if x not in ev:
                errs.append(f'source-map: {i}: audit id {x} not in docs/pc-evidence.tsv')
        if r['corr'] == 'open':
            fs = re.findall(r'\bF[A-Z]\b', r['note'])
            if not fs:
                errs.append(f'source-map: {i}: open row names no finding')
            for x in fs:
                if f'| {x} |' not in audit_txt:
                    errs.append(f'source-map: {i}: finding {x} not in docs/{cfg["doc"]}')
    for x in cfg['conn']:
        if x in ev and ev[x]['kind'] == 'machine':
            errs.append(f'pc-evidence: {x} is machine: the source audit is review at most')
    src = os.environ.get(cfg['src'])
    if src:
        for f, h in files.items():
            p = os.path.join(src, f)
            if not os.path.exists(p):
                errs.append(f'{cfg["src"]}: {f} missing')
                continue
            if hashlib.sha256(open(p, 'rb').read()).hexdigest() != h:
                errs.append(f'{cfg["src"]}: {f}: sha256 differs')
        for i, r in by_id.items():
            p = os.path.join(src, r['file'])
            if os.path.exists(p) and r['line'].isdigit():
                ls = open(p, errors='replace').read().split('\n')
                n = int(r['line'])
                if not (0 < n <= len(ls) and re.search(r'(^|[\s*])' + re.escape(r['function']) + r'\(', ls[n - 1])):
                    errs.append(f'{cfg["src"]}: {i}: {r["function"]} is not at {r["file"]}:{n}')
    return errs, sm, ba


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--src', help='where the Rocq model is (default --root; PC125)')
    ap.add_argument('--impl', default='nginx')
    ap.add_argument('--dir')
    a = ap.parse_args()
    impls = load_impls(a.root)
    if a.impl not in impls:
        ap.error(f'--impl must be one of {", ".join(sorted(impls))}')
    d = a.dir or os.path.join(a.root, 'implementations', a.impl, 'pc-source')
    errs, sm, ba = check(a.root, d, a.impl, impls[a.impl], a.src)
    for e in errs:
        print('error: ' + e, file=sys.stderr)
    if errs:
        return 1
    n_src = sum(1 for r in ba if r['basis'] == 'source')
    n_open = sum(1 for r in sm if r['corr'] == 'open')
    env = impls[a.impl]['src']
    print(f'pc-source-map ({a.impl}): {len(sm)} source rows ({n_open} open), {len(ba)} constructors '
          f'({n_src} source, {len(ba) - n_src} abstraction)'
          + ('; source checked' if os.environ.get(env) else f'; {env} unset, source not read'))
    return 0


if __name__ == '__main__':
    sys.exit(main())
