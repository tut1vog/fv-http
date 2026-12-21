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
- PC-F13, PC-F16: for every claim and every row in its scope (the scope
  column, not the impl text) carrying one of its implementations'
  required tags: deleting that row from the claim's deps and trust, even
  when other rows still carry the same tag; N10, N11, N14, N15, N16, N17,
  N18, H10, H13, H14a, H14b and H15 named one by one; an 'alone' row no composed row discharges; an
  unknown scope;
- PC116: removing H13 from every discharges column; a discharge of an
  unknown row, of a row that is not 'alone', or by a standalone row;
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
    def in_scope(c, e):
        if e[col['kind']] == 'claim' or e[col['scope']] not in cpe.SCOPE_COVERS.get(c[col['scope']], ()):
            return False
        fams = cpe.families(c[col['impl']]) & cpe.families(e[col['impl']])
        return any(set(cpe.lst(e[col['tags']])) & (cpe.REQ_ALL | cpe.REQ_IMPL[f]) for f in fams)

    def drop_dep(cid, x):
        new = []
        for q in rows:
            q = list(q)
            if q[col['id']] == cid:
                q[col['deps']] = ' '.join(y for y in cpe.lst(q[col['deps']]) if y != x) or '-'
                q[col['trust']] = ' '.join(y for y in cpe.lst(q[col['trust']]) if y != x) or '-'
            new.append(q)
        return new

    for r in rows:
        if r[col['kind']] != 'claim':
            continue
        cid = r[col['id']]
        below = cpe.lst(r[col['deps']]) + cpe.lst(r[col['trust']])
        for x in below:
            if x not in ids or not in_scope(r, ids[x]):
                continue
            rest = [y for y in below if y != x]
            if any(x in reach(y) for y in rest):
                continue
            n += 1
            if not run(head, drop_dep(cid, x)):
                fails.append(f'{cid} without {x} passes (PC-F13)')
    # PC-F16: rows whose impl names no version (the old digit filter
    # skipped them) are still in scope, one by one.
    for cid, x in [('N12', 'N10'), ('N12', 'N11'), ('N12', 'N14'), ('N12', 'N15'), ('N12', 'N16'), ('N12', 'N17'), ('N12', 'N18'),
                   ('P3', 'N10'), ('P3', 'N11'), ('P3', 'N14'), ('P3', 'N15'), ('P3', 'N16'), ('P3', 'N17'), ('P3', 'N18'),
                   ('H11', 'H10'), ('H11', 'H13'), ('H11', 'H14a'), ('H11', 'H14b'), ('H11', 'H15'),
                   ('P3', 'H14a'), ('P3', 'H14b'), ('P3', 'H15')]:
        n += 1
        if x not in cpe.lst(ids[cid][col['deps']]):
            fails.append(f'{cid} does not name {x} (PC-F16 regression list out of date)')
        elif not run(head, drop_dep(cid, x)):
            fails.append(f'{cid} without {x} passes (PC-F16)')
    # PC-F16: an 'alone' row is skipped by a composed claim only while a
    # composed row it rests on discharges it.
    n += 1
    new = [list(q) for q in rows]
    for q in new:
        q[col['discharges']] = ' '.join(y for y in cpe.lst(q[col['discharges']]) if y != 'H13') or '-'
    if not run(head, new):
        fails.append('P3 without the discharge of H13 passes (PC-F16)')
    # PC116: the discharges column is structured: an unknown row, a row
    # that is not 'alone', and a discharge by a standalone row all fail.
    for bad, why in [('P0', 'NOPE'), ('P0', 'H10'), ('H2', 'H13')]:
        n += 1
        new = [list(q) for q in rows]
        for q in new:
            if q[col['id']] == bad:
                q[col['discharges']] = why
        if not run(head, new):
            fails.append(f'{bad} discharging {why} passes (PC116)')
    n += 1
    new = [list(q) for q in rows]
    for q in new:
        if q[col['id']] == 'N15':
            q[col['scope']] = 'nowhere'
    if not run(head, new):
        fails.append('an unknown scope passes (PC-F16)')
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
