#!/usr/bin/env python3
"""PC-F06: regression tests for scripts/check-pc-evidence.py.

The real list must pass.  Each of the following must fail:

- for every claim and every row it rests on: deleting that row from the
  claim's deps and trust, when the row is the claim's only source of a
  required tag for one of the implementations it names (PC-F07: for a
  composed claim, a tag the other implementation still provides does
  not count);
- for every composed claim and every tag both sides provide: deleting one
  side's rows with that tag;
- PC-F13: for every claim and every row carrying one of its
  implementations' required tags: deleting that row from the claim's
  deps and trust, even when other rows still carry the same tag;
- deleting a row other rows name;
- promoting a difftest, review or assumption row to proved, or a
  conditional claim to proved;
- a machine row naming a theorem no audit covers.
"""
import csv, importlib.util, os, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location('cpe', os.path.join(ROOT, 'scripts', 'check-pc-evidence.py'))
cpe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cpe)
TSV = os.path.join(ROOT, 'docs', 'pc-evidence.tsv')


def load():
    with open(TSV, newline='') as f:
        rows = list(csv.reader(f, delimiter='\t'))
    return rows[0], rows[1:]


def run(head, rows):
    with tempfile.NamedTemporaryFile('w', suffix='.tsv', delete=False) as f:
        for r in [head] + rows:
            f.write('\t'.join(r) + '\n')
        name = f.name
    try:
        return cpe.check(ROOT, name)[0]
    finally:
        os.unlink(name)


def main():
    head, rows = load()
    col = {c: i for i, c in enumerate(head)}
    fails = []
    if run(head, rows):
        print('error: the real list does not pass', file=sys.stderr)
        return 1
    ids = {r[col['id']]: r for r in rows}

    def tags_below(i, seen=None):
        seen = seen if seen is not None else set()
        if i in seen or i not in ids:
            return set()
        seen.add(i)
        r = ids[i]
        t = {(f, x) for f in cpe.families(r[col['impl']]) for x in cpe.lst(r[col['tags']])}
        for x in cpe.lst(r[col['deps']]) + cpe.lst(r[col['trust']]):
            t |= tags_below(x, seen)
        return t

    n = 0
    for r in rows:
        if r[col['kind']] != 'claim':
            continue
        cid = r[col['id']]
        below = cpe.lst(r[col['deps']]) + cpe.lst(r[col['trust']])
        for x in below:
            rest = [y for y in below if y != x]
            other = set().union(*[tags_below(y) for y in rest]) if rest else set()
            if tags_below(x) - other:
                n += 1
                new = []
                for q in rows:
                    q = list(q)
                    if q[col['id']] == cid:
                        q[col['deps']] = ' '.join(y for y in cpe.lst(q[col['deps']]) if y != x) or '-'
                        q[col['trust']] = ' '.join(y for y in cpe.lst(q[col['trust']]) if y != x) or '-'
                    new.append(q)
                if not run(head, new):
                    fails.append(f'{cid} without {x} passes')
    # PC-F07: one side of a composed claim, with a tag the other side has
    for r in rows:
        if r[col['kind']] != 'claim' or len(cpe.families(r[col['impl']])) < 2:
            continue
        cid = r[col['id']]
        below = cpe.lst(r[col['deps']]) + cpe.lst(r[col['trust']])
        for f in sorted(cpe.families(r[col['impl']])):
            for t in sorted(cpe.REQ_ALL):
                drop = [x for x in below if x in ids and (f, t) in {(g, y) for g in cpe.families(ids[x][col['impl']])
                                                                     for y in cpe.lst(ids[x][col['tags']])}]
                if not drop:
                    continue
                n += 1
                new = []
                for q in rows:
                    q = list(q)
                    if q[col['id']] == cid:
                        q[col['deps']] = ' '.join(y for y in cpe.lst(q[col['deps']]) if y not in drop) or '-'
                        q[col['trust']] = ' '.join(y for y in cpe.lst(q[col['trust']]) if y not in drop) or '-'
                    new.append(q)
                if not run(head, new):
                    fails.append(f'{cid} without the {f} rows tagged {t} ({" ".join(drop)}) passes')
    # PC-F13: each required row on its own, tag shared or not
    def reach(i, seen=None):
        seen = seen if seen is not None else set()
        if i in seen or i not in ids:
            return seen
        seen.add(i)
        for x in cpe.lst(ids[i][col['deps']]) + cpe.lst(ids[i][col['trust']]):
            reach(x, seen)
        return seen
    import re as _re
    for r in rows:
        if r[col['kind']] != 'claim' or not _re.search(r'\d', r[col['impl']]):
            continue
        cid = r[col['id']]
        below = cpe.lst(r[col['deps']]) + cpe.lst(r[col['trust']])
        for x in below:
            if x not in ids:
                continue
            e = ids[x]
            fams = cpe.families(r[col['impl']]) & cpe.families(e[col['impl']])
            if e[col['kind']] == 'claim' or not _re.search(r'\d', e[col['impl']]):
                continue
            if not any(set(cpe.lst(e[col['tags']])) & (cpe.REQ_ALL | cpe.REQ_IMPL[f]) for f in fams):
                continue
            rest = [y for y in below if y != x]
            if any(x in reach(y) for y in rest):
                continue
            n += 1
            new = []
            for q in rows:
                q = list(q)
                if q[col['id']] == cid:
                    q[col['deps']] = ' '.join(y for y in cpe.lst(q[col['deps']]) if y != x) or '-'
                    q[col['trust']] = ' '.join(y for y in cpe.lst(q[col['trust']]) if y != x) or '-'
                new.append(q)
            if not run(head, new):
                fails.append(f'{cid} without {x} passes (PC-F13)')
    named = {y for r in rows for y in cpe.lst(r[col['deps']]) + cpe.lst(r[col['trust']])}
    for x in sorted(named):
        n += 1
        if not run(head, [r for r in rows if r[col['id']] != x]):
            fails.append(f'deleting {x} passes')
    for r in rows:
        k = r[col['kind']]
        if k in ('difftest', 'review', 'assumption') or (k == 'claim' and r[col['status']] == 'conditional'):
            n += 1
            new = [list(q) for q in rows]
            for q in new:
                if q[col['id']] == r[col['id']]:
                    q[col['status']] = 'proved'
            if not run(head, new):
                fails.append(f'{r[col["id"]]} promoted to proved passes')
    n += 1
    new = [list(q) for q in rows]
    for q in new:
        if q[col['kind']] == 'machine' and q[col['audit']] == 'closed':
            q[col['ref']] += ' PCEvid.no_such_theorem'
            break
    if not run(head, new):
        fails.append('an unaudited theorem passes')
    for f in fails:
        print('error: ' + f, file=sys.stderr)
    if fails:
        return 1
    print(f'test_check_pc_evidence: {n} mutations, all rejected')
    return 0


if __name__ == '__main__':
    sys.exit(main())
