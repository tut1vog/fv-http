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
- PC116, PC124: removing H13 from every discharges column makes P3 rest
  on H13 again; a discharge of an unknown row, of a row that is not
  'alone', or by a standalone row;
- PC-F24, PC-F25, PC121-PC124, PC128, PC-F26: each mutation at the end
  fails with the error it is about (a review row discharging, a one-sided
  discharger, a discharger resting on what it discharges or off every
  composed claim's path, a claim resting on a discharged row, a premise
  registry line removed or wrong, a premises column out of step, missing
  or wrong witnesses and auxiliary rows, a row outside every claim, a
  difftest row as a dependency, an audit on a review row, a tag or a
  premise name a descriptor adds and nothing provides);
- deleting a row other rows name;
- promoting a difftest, review or assumption row to proved, or a
  conditional claim to proved;
- a machine row naming a theorem no audit covers.
"""
import csv, importlib.util, os, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import pcimpl  # noqa: E402
IMPLS = pcimpl.load_impls(ROOT)
KEYS = pcimpl.keys(IMPLS)
REQ_IMPL = pcimpl.required_tags(IMPLS)


def families(impl):
    return pcimpl.families(impl, KEYS)

spec = importlib.util.spec_from_file_location('cpe', os.path.join(ROOT, 'scripts', 'check-pc-evidence.py'))
cpe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cpe)
TSV = os.path.join(ROOT, 'docs', 'pc-evidence.tsv')


def load():
    with open(TSV, newline='') as f:
        rows = list(csv.reader(f, delimiter='\t'))
    return rows[0], rows[1:]


def run(head, rows, premises=None, impls=None):
    with tempfile.NamedTemporaryFile('w', suffix='.tsv', delete=False) as f:
        for r in [head] + rows:
            f.write('\t'.join(r) + '\n')
        name = f.name
    pname = None
    if premises is not None:
        with tempfile.NamedTemporaryFile('w', suffix='.tsv', delete=False) as f:
            f.write(''.join(premises))
            pname = f.name
    try:
        return cpe.check(ROOT, name, impls=impls, premises_tsv=pname)[0]
    finally:
        os.unlink(name)
        if pname:
            os.unlink(pname)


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
        t = {(f, x) for f in families(r[col['impl']]) for x in cpe.lst(r[col['tags']])}
        for x in cpe.lst(r[col['deps']]) + cpe.lst(r[col['trust']]) + cpe.lst(r[col['premises']]):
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
        if r[col['kind']] != 'claim' or len(families(r[col['impl']])) < 2:
            continue
        cid = r[col['id']]
        below = cpe.lst(r[col['deps']]) + cpe.lst(r[col['trust']])
        for f in sorted(families(r[col['impl']])):
            for t in sorted(cpe.REQ_ALL):
                drop = [x for x in below if x in ids and (f, t) in {(g, y) for g in families(ids[x][col['impl']])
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
        for x in cpe.lst(ids[i][col['deps']]) + cpe.lst(ids[i][col['trust']]) + cpe.lst(ids[i][col['premises']]):
            reach(x, seen)
        return seen
    def in_scope(c, e):
        if e[col['kind']] == 'claim' or e[col['scope']] not in cpe.SCOPE_COVERS.get(c[col['scope']], ()):
            return False
        fams = families(c[col['impl']]) & families(e[col['impl']])
        return any(set(cpe.lst(e[col['tags']])) & (cpe.REQ_ALL | REQ_IMPL[f]) for f in fams)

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
        below = cpe.lst(ids[cid][col['deps']]) + cpe.lst(ids[cid][col['trust']])
        if x not in below:
            fails.append(f'{cid} does not name {x} (PC-F16 regression list out of date)')
        elif any(x in reach(y) for y in below if y != x):
            # PC122: still rested on, as the premise of a machine row the
            # claim rests on; the checker must see that.
            ev = {q[col['id']]: dict(zip(head, q)) for q in drop_dep(cid, x)}
            if x not in pcimpl.claim_closure(ev, cid)['full']:
                fails.append(f'{cid} without {x}: {x} is reachable through premises but not in the closure')
        elif not run(head, drop_dep(cid, x)):
            fails.append(f'{cid} without {x} passes (PC-F16)')
    # PC-F16, PC124: without the discharge, P3 rests on H13 (the premise
    # of H3 and H16 is followed again); with it, it does not.
    n += 1
    new = [list(q) for q in rows]
    for q in new:
        q[col['discharges']] = ' '.join(y for y in cpe.lst(q[col['discharges']]) if y != 'H13') or '-'
    ev2 = {q[col['id']]: dict(zip(head, q)) for q in new}
    ev1 = {q[col['id']]: dict(zip(head, q)) for q in rows}
    if 'H13' not in pcimpl.claim_closure(ev2, 'P3')['full'] or 'H13' in pcimpl.claim_closure(ev1, 'P3')['full']:
        fails.append('the discharge of H13 does not decide whether P3 rests on H13 (PC124)')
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
    # PC-F24, PC-F25, PC121-PC124, PC128, PC-F26: each mutation must fail
    # with the error it is about.
    prem_lines = open(os.path.join(ROOT, 'docs', 'pc-premises.tsv')).readlines()

    def setcol(changes):
        new = [list(q) for q in rows]
        for q in new:
            for (i, c), v in changes.items():
                if q[col['id']] == i:
                    q[col[c]] = v
        return new

    def expect(why, want, new=None, premises=None, impls=None):
        nonlocal n
        n += 1
        errs = run(head, rows if new is None else new, premises, impls)
        if not any(want in e for e in errs):
            fails.append(f'{why}: no error containing {want!r} (got {errs[:3]})')

    expect('P0 as a review row discharging H13', 'only a proved machine row discharges',
           setcol({('P0', 'kind'): 'review', ('P0', 'audit'): '-', ('P0', 'status'): 'assumed', ('P0', 'ref'): 'docs/pc.md',
                   ('P0', 'premises'): '-', ('P1', 'deps'): 'G1 G2'}))
    expect('P0 about nginx only', 'at least two implementations', setcol({('P0', 'impl'): 'nginx'}))
    expect('P0 discharging its own premise N11', 'which its own deps or premises rest on',
           setcol({('N11', 'scope'): 'alone', ('P0', 'discharges'): 'H13 N11'}))
    expect('P0 discharging a row of an implementation it does not name', 'which is no component of',
           setcol({('P0', 'impl'): 'nginx+haproxy+curl', ('G5', 'scope'): 'alone', ('G5', 'impl'): 'curl',
                   ('P0', 'discharges'): 'H13 G5'}))
    expect('P0 off the path of every composed claim', 'on the logical path of no composed claim',
           setcol({('P1', 'deps'): 'G1 G2', ('P3', 'aux'): ids['P3'][col['aux']] + ' P0'}))
    expect('P3 resting on H13 by deps', 'rests on H13 through deps or trust',
           setcol({('P3', 'deps'): ids['P3'][col['deps']] + ' H13'}))
    expect('a registered premise line removed', 'which pc-premises.tsv does not register',
           premises=[l for l in prem_lines if not l.startswith('P4\t*\tstmt:IGave')])
    expect('P4 not discharging H12m', 'does not rest on H12m', setcol({('P4', 'discharges'): 'H13'}))
    expect('a Section hypothesis left unregistered', 'Section hypothesis Hh is not registered',
           premises=[l for l in prem_lines if not l.startswith('N1\t*\tsec:Hh')])
    expect('a premise column that differs from the registry', 'premises column',
           setcol({('P4', 'premises'): 'N10 N11 N15'}))
    expect('a registry line on a name the statement lacks', 'is not in the statement',
           premises=prem_lines + ['N1\t*\tstmt:IGave\tpremise\tH10\tx\n'])
    expect('a premise line with an unknown kind', 'kind maybe',
           premises=[l.replace('\tpremise\t', '\tmaybe\t', 1) if l.startswith('N1\t') else l for l in prem_lines])
    expect('P3 without a composed witness', 'no composed witness', setcol({('P3', 'witnesses'): 'N14w'}))
    expect('H11 without a witness', 'no witness for haproxy', setcol({('H11', 'witnesses'): '-'}))
    expect('a witness that is an assumption', 'is not a proved machine row', setcol({('H11', 'witnesses'): 'H16w H10'}))
    expect('a witness the claim rests on', 'a witness is not a logical dependency', setcol({('H11', 'witnesses'): 'H16w H16'}))
    expect('a witness about an implementation the claim does not name', 'is about no implementation N12 names',
           setcol({('N12', 'witnesses'): 'N14w P4w'}))
    expect('an auxiliary row the claim rests on', 'auxiliary row N14 is rested on', setcol({('N12', 'aux'): 'N14'}))
    expect('a row outside every claim', 'G5: no claim rests on it',
           setcol({('N12', 'aux'): ' '.join(x for x in ids['N12'][col['aux']].split() if x != 'G5'),
                   ('H11', 'aux'): ' '.join(x for x in ids['H11'][col['aux']].split() if x != 'G5'),
                   ('P3', 'aux'): ' '.join(x for x in ids['P3'][col['aux']].split() if x != 'G5')}))
    expect('a difftest row as a logical dependency', 'never a logical dependency or premise',
           setcol({('N12', 'deps'): ids['N12'][col['deps']] + ' N9'}))
    expect('a review row with an audit', 'only machine rows have an audit', setcol({('N5', 'audit'): 'closed'}))
    expect('premises on a non-machine row', 'only a machine row has premises', setcol({('N5', 'premises'): 'N10'}))
    expect('a machine row resting on an assumption by deps', 'a machine row depends on N10', setcol({('N14', 'deps'): ids['N14'][col['deps']] + ' N10'}))
    expect('an unknown tag', 'unknown tag', setcol({('N10', 'tags'): 'domain nosuchtag'}))
    import copy
    im = copy.deepcopy(IMPLS)
    im['haproxy']['evidence']['required_tags'] = im['haproxy']['evidence']['required_tags'] + ['fresh']
    im['haproxy']['evidence']['optional_tags'] = ['fresh']
    expect('a descriptor tag no row carries', 'rests on no row tagged fresh (haproxy)', impls=im)
    im = copy.deepcopy(IMPLS)
    im['nginx']['evidence']['premise_names'] = im['nginx']['evidence']['premise_names'] + ['ist']
    expect('a descriptor premise name the registry lacks', 'the statement names ist', impls=im)
    for f in fails:
        print('error: ' + f, file=sys.stderr)
    if fails:
        return 1
    print(f'test_check_pc_evidence: {n} mutations, all rejected')
    return 0


if __name__ == '__main__':
    sys.exit(main())
