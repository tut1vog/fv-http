#!/usr/bin/env python3
"""PC82, PC89, PC92: for nginx and HAProxy, mutations scripts/check-pc-source-map.py must reject.

- deleting any constructor from istep-basis.tsv, or adding one IStep lacks;
- for every source constructor and every row it lists: dropping the
  constructor from that row's istep column;
- for every source row that names a constructor: dropping the row from
  that constructor's rows;
- an abstraction constructor that names a row, or has no reason;
- any row's corr set to machine;
- an unknown body id, audit id or file;
- an open row whose note names no finding.
"""
import csv, importlib.util, os, shutil, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location('cps', os.path.join(ROOT, 'scripts', 'check-pc-source-map.py'))
cps = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cps)
IMPL = 'nginx'


def DIR():
    return os.path.join(ROOT, 'implementations', IMPL, 'pc-source')


NAMES = {'fingerprints.tsv': cps.COLS_F, 'source-map.tsv': cps.COLS_S, 'istep-basis.tsv': cps.COLS_B}


def load():
    return {f: cps.read(os.path.join(DIR(), f), c) for f, c in NAMES.items()}


def run(t):
    d = tempfile.mkdtemp()
    try:
        for f, rows in t.items():
            with open(os.path.join(d, f), 'w') as o:
                o.write('\t'.join(NAMES[f]) + '\n')
                for r in rows:
                    o.write('\t'.join(r[c] for c in NAMES[f]) + '\n')
        olds = {k: os.environ.pop(k, None) for k in ('NGINX_SRC', 'HAPROXY_SRC')}
        try:
            return cps.check(ROOT, d, IMPL)[0]
        finally:
            for k, v in olds.items():
                if v is not None:
                    os.environ[k] = v
    finally:
        shutil.rmtree(d)


def mut(f, i, key, val):
    t = load()
    t[f] = [dict(r) for r in t[f]]
    t[f][i][key] = val
    return t


def one():
    base = load()
    if run(base):
        return ['the real tables do not pass: ' + '; '.join(run(base))], 0
    fails, n = [], 0
    B, S = base['istep-basis.tsv'], base['source-map.tsv']
    sidx = {r['id']: k for k, r in enumerate(S)}
    for k, r in enumerate(B):
        n += 1
        t = load()
        del t['istep-basis.tsv'][k]
        if not run(t):
            fails.append(f'deleting {r["constructor"]} from istep-basis passes')
    n += 1
    t = load()
    t['istep-basis.tsv'].append({'constructor': 'SNoSuch', 'basis': 'abstraction', 'rows': '-', 'reason': 'x'})
    if not run(t):
        fails.append('a constructor IStep lacks passes')
    for k, r in enumerate(B):
        c = r['constructor']
        if r['basis'] == 'source':
            for x in cps.lst(r['rows']):
                n += 1
                j = sidx[x]
                rest = ' '.join(y for y in cps.lst(S[j]['istep']) if y != c) or '-'
                if not run(mut('source-map.tsv', j, 'istep', rest)):
                    fails.append(f'{x} without {c} passes')
                n += 1
                rest = ' '.join(y for y in cps.lst(r['rows']) if y != x) or '-'
                if not run(mut('istep-basis.tsv', k, 'rows', rest)):
                    fails.append(f'{c} without row {x} passes')
        else:
            n += 2
            if not run(mut('istep-basis.tsv', k, 'rows', 'S01')):
                fails.append(f'abstraction {c} with a row passes')
            if not run(mut('istep-basis.tsv', k, 'reason', '-')):
                fails.append(f'abstraction {c} without a reason passes')
    for j, r in enumerate(S):
        n += 1
        if not run(mut('source-map.tsv', j, 'corr', 'machine')):
            fails.append(f'{r["id"]} with corr machine passes')
    for key, val in [('body', 'M99'), ('audit', 'N99'), ('file', 'src/no/such.c')]:
        n += 1
        if not run(mut('source-map.tsv', 0, key, val if not (key == 'body' and IMPL == 'haproxy') else 'H99')):
            fails.append(f'unknown {key} {val} passes')
    for j, r in enumerate(S):
        if r['corr'] == 'open':
            n += 1
            if not run(mut('source-map.tsv', j, 'note', 'no finding named')):
                fails.append(f'open {r["id"]} without a finding passes')
    return fails, n


def main():
    global IMPL
    total, bad = 0, []
    for IMPL in sorted(cps.IMPLS):
        fails, n = one()
        bad += [f'{IMPL}: {f}' for f in fails]
        total += n
    for f in bad:
        print('error: ' + f, file=sys.stderr)
    if bad:
        return 1
    print(f'test_check_pc_source_map: {total} mutations ({", ".join(sorted(cps.IMPLS))}), all rejected')
    return 0


if __name__ == '__main__':
    sys.exit(main())
