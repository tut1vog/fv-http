#!/usr/bin/env python3
"""PC81, PC82, PC89: check the nginx source audit tables in implementations/nginx/pc-source/.

- fingerprints.tsv: the files of nginx 1.31.10 the audit reads, with sha256;
- source-map.tsv: function -> stage -> PCNgxConn.IStep constructors;
- istep-basis.tsv: constructor -> source rows, or the reason it is not nginx code.

Checks, always:
- istep-basis.tsv lists exactly IInit and the constructors of PCNgxConn.IStep;
- a 'source' constructor names rows, each of which names it back; an
  'abstraction' constructor names no row and gives a reason;
- every constructor a source-map row names is a 'source' constructor that
  lists the row;
- every file is in fingerprints.tsv; corr is review or open, never machine
  (a VST proof of a function body does not make the correspondence a
  machine proof); every body id is a VST unit (docs/impl-closure-map.tsv)
  or a contract link (contract-links.tsv); every audit id is a row of
  docs/pc-evidence.tsv; an open row names a finding (FA..) that
  docs/pc-nginx-audit.md lists;
- the connection-level rows N5, N6, N7, N13 of docs/pc-evidence.tsv are
  still not machine.

With NGINX_SRC (the tree tools/nginx-src.sh prints): every file's sha256
and every function's line.
"""
import argparse, csv, hashlib, os, re, sys

COLS_F = ['file', 'sha256', 'role']
COLS_S = ['id', 'stage', 'file', 'line', 'function', 'istep', 'audit', 'body', 'corr', 'note']
COLS_B = ['constructor', 'basis', 'rows', 'reason']
CORR = {'review', 'open'}


def read(path, cols):
    rows = [r for r in csv.reader((l for l in open(path) if not l.startswith('#')), delimiter='\t')]
    if not rows or rows[0] != cols:
        raise SystemExit(f'{path}: header must be ' + '\t'.join(cols))
    return [dict(zip(cols, r)) for r in rows[1:] if r]


def lst(x):
    return [] if x == '-' else x.split()


def istep_ctors(root):
    s = open(os.path.join(root, 'implementations', 'nginx', 'bridge', 'PCNgxConn.v')).read()
    body = s[s.index('Inductive IStep'):s.index('Definition IInit')]
    return re.findall(r'^\s*\|\s*([A-Z][A-Za-z0-9_]*)\b', body, re.M)


def check(root, d):
    errs = []
    fp = read(os.path.join(d, 'fingerprints.tsv'), COLS_F)
    sm = read(os.path.join(d, 'source-map.tsv'), COLS_S)
    ba = read(os.path.join(d, 'istep-basis.tsv'), COLS_B)
    files = {r['file']: r['sha256'] for r in fp}
    for r in fp:
        if not re.fullmatch(r'[0-9a-f]{64}', r['sha256']):
            errs.append(f'fingerprints: {r["file"]}: bad sha256')
    m_ids, cl_ids = set(), set()
    for l in open(os.path.join(root, 'docs', 'impl-closure-map.tsv')):
        if re.match(r'M\d+\t', l):
            m_ids.add(l.split('\t')[0])
    for l in open(os.path.join(root, 'implementations', 'nginx', 'contract-links.tsv')):
        if re.match(r'CL\w+\t', l):
            cl_ids.add(l.split('\t')[0])
    ev = {}
    with open(os.path.join(root, 'docs', 'pc-evidence.tsv'), newline='') as f:
        for r in csv.DictReader(f, delimiter='\t'):
            ev[r['id']] = r
    audit_md = os.path.join(root, 'docs', 'pc-nginx-audit.md')
    audit_txt = open(audit_md).read() if os.path.exists(audit_md) else ''
    ctors = istep_ctors(root)
    if len(ctors) < 10:
        errs.append(f'PCNgxConn.IStep: only {len(ctors)} constructors found')
    want = ['IInit'] + ctors
    basis = {}
    for r in ba:
        if r['constructor'] in basis:
            errs.append(f'istep-basis: {r["constructor"]} twice')
        basis[r['constructor']] = r
    for c in want:
        if c not in basis:
            errs.append(f'istep-basis: {c} (a constructor of IStep) is missing')
    for c in basis:
        if c not in want:
            errs.append(f'istep-basis: {c} is not a constructor of IStep')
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
            if not ((x.startswith('M') and x in m_ids) or (x.startswith('CL') and x in cl_ids)):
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
                    errs.append(f'source-map: {i}: finding {x} not in docs/pc-nginx-audit.md')
    for x in ('N5', 'N6', 'N7', 'N13'):
        if x in ev and ev[x]['kind'] == 'machine':
            errs.append(f'pc-evidence: {x} is machine: the source audit is review at most')
    src = os.environ.get('NGINX_SRC')
    if src:
        for f, h in files.items():
            p = os.path.join(src, f)
            if not os.path.exists(p):
                errs.append(f'NGINX_SRC: {f} missing')
                continue
            if hashlib.sha256(open(p, 'rb').read()).hexdigest() != h:
                errs.append(f'NGINX_SRC: {f}: sha256 differs')
        for i, r in by_id.items():
            p = os.path.join(src, r['file'])
            if os.path.exists(p) and r['line'].isdigit():
                ls = open(p, errors='replace').read().split('\n')
                n = int(r['line'])
                if not (0 < n <= len(ls) and ls[n - 1].startswith(r['function'] + '(')):
                    errs.append(f'NGINX_SRC: {i}: {r["function"]} is not at {r["file"]}:{n}')
    return errs, sm, ba


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--dir')
    a = ap.parse_args()
    d = a.dir or os.path.join(a.root, 'implementations', 'nginx', 'pc-source')
    errs, sm, ba = check(a.root, d)
    for e in errs:
        print('error: ' + e, file=sys.stderr)
    if errs:
        return 1
    n_src = sum(1 for r in ba if r['basis'] == 'source')
    n_open = sum(1 for r in sm if r['corr'] == 'open')
    print(f'pc-source-map: {len(sm)} source rows ({n_open} open), {len(ba)} constructors '
          f'({n_src} source, {len(ba) - n_src} abstraction)'
          + ('; source checked' if os.environ.get('NGINX_SRC') else '; NGINX_SRC unset, source not read'))
    return 0


if __name__ == '__main__':
    sys.exit(main())
