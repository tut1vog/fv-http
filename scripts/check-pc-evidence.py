#!/usr/bin/env python3
"""PC40: check the implementation evidence list docs/pc-evidence.tsv.

Each row is one piece of evidence or one obligation.  The kinds are kept
apart and none is promoted to another:

  machine     a Rocq theorem; status must be proved; every name in ref
              must be a Theorem or Lemma of its module's source, and must
              be in scripts/check-assumptions.sh (so its assumptions are
              audited)
  review      a reading by hand; status assumed or open
  difftest    an empirical check; status checked or open, never proved
  assumption  an explicit premise (input domain, configuration, run
              condition, deployment); status assumed
  open        an obligation nobody has discharged; status open
  claim       a derived claim; its status is computed from deps: proved
              only if every dep is proved, otherwise conditional

Non-machine refs that look like paths must exist.  deps must name rows of
the list and must not form a cycle.  Exit status 1 on any error.

usage: check-pc-evidence.py [--root DIR]
"""
import argparse, csv, glob, os, re, sys

KINDS = {
    'machine': {'proved'},
    'review': {'assumed', 'open'},
    'difftest': {'checked', 'open'},
    'assumption': {'assumed'},
    'open': {'open'},
    'claim': {'proved', 'conditional'},
}
COLS = ['id', 'impl', 'edge', 'obligation', 'kind', 'ref', 'status', 'deps']


def module_file(root, mod, cache={}):
    if mod not in cache:
        hits = [p for p in glob.glob(os.path.join(root, '**', mod + '.v'), recursive=True)
                if '/_build/' not in p and '/.git/' not in p]
        cache[mod] = hits
    return cache[mod]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    a = ap.parse_args()
    root = a.root
    errs = []
    with open(os.path.join(root, 'docs', 'pc-evidence.tsv'), newline='') as f:
        rows = list(csv.reader(f, delimiter='\t'))
    if not rows or rows[0] != COLS:
        print('error: header must be ' + '\t'.join(COLS), file=sys.stderr)
        return 1
    audit = open(os.path.join(root, 'scripts', 'check-assumptions.sh')).read()
    by_id = {}
    for n, r in enumerate(rows[1:], start=2):
        if len(r) != len(COLS):
            errs.append(f'line {n}: {len(r)} columns, expected {len(COLS)}')
            continue
        d = dict(zip(COLS, r))
        if d['id'] in by_id:
            errs.append(f'line {n}: duplicate id {d["id"]}')
        by_id[d['id']] = d
        k, st = d['kind'], d['status']
        if k not in KINDS:
            errs.append(f'{d["id"]}: unknown kind {k}')
            continue
        if st not in KINDS[k]:
            errs.append(f'{d["id"]}: kind {k} cannot have status {st}')
        refs = [] if d['ref'] == '-' else d['ref'].split()
        if k == 'machine':
            if not refs:
                errs.append(f'{d["id"]}: machine row without a theorem')
            for ref in refs:
                if '.' not in ref:
                    errs.append(f'{d["id"]}: {ref} is not Module.name')
                    continue
                mod, name = ref.split('.', 1)
                files = module_file(root, mod)
                if not files:
                    errs.append(f'{d["id"]}: no source for module {mod}')
                elif not any(re.search(r'^\s*(Theorem|Lemma)\s+' + re.escape(name) + r'\b', open(p).read(), re.M)
                             for p in files):
                    errs.append(f'{d["id"]}: {ref} is not a Theorem or Lemma of {mod}')
                if not re.search(r'^Print Assumptions ' + re.escape(ref) + r'\.$', audit, re.M):
                    errs.append(f'{d["id"]}: {ref} is not in scripts/check-assumptions.sh')
        else:
            for ref in refs:
                if '/' in ref and not os.path.exists(os.path.join(root, ref.split('#')[0])):
                    errs.append(f'{d["id"]}: {ref} does not exist')
        if k == 'claim' and d['deps'] == '-':
            errs.append(f'{d["id"]}: a claim needs deps')
    deps = {i: ([] if d['deps'] == '-' else d['deps'].split()) for i, d in by_id.items()}
    for i, ds in deps.items():
        for x in ds:
            if x not in by_id:
                errs.append(f'{i}: unknown dep {x}')
    state, order = {}, []

    def visit(i, path):
        if state.get(i) == 2:
            return
        if state.get(i) == 1:
            errs.append('dependency cycle: ' + ' -> '.join(path + [i]))
            return
        state[i] = 1
        for x in deps[i]:
            if x in by_id:
                visit(x, path + [i])
        state[i] = 2
        order.append(i)
    for i in by_id:
        visit(i, [])
    computed = {}
    for i in order:
        d = by_id[i]
        if d['kind'] == 'claim':
            ok = all(computed.get(x) == 'proved' for x in deps[i])
            computed[i] = 'proved' if ok else 'conditional'
            if d['status'] != computed[i]:
                errs.append(f'{i}: status {d["status"]}, computed {computed[i]} from ' + ' '.join(deps[i]))
        else:
            computed[i] = d['status']
            if d['kind'] == 'machine':
                for x in deps[i]:
                    if x in by_id and by_id[x]['kind'] != 'machine':
                        errs.append(f'{i}: a machine row depends on {x} ({by_id[x]["kind"]})')
    for e in errs:
        print('error: ' + e, file=sys.stderr)
    if errs:
        return 1
    counts = {}
    for d in by_id.values():
        counts[d['kind']] = counts.get(d['kind'], 0) + 1
    print('pc-evidence: %d rows (%s); claims: %s' % (
        len(by_id), ', '.join(f'{k} {counts[k]}' for k in KINDS if k in counts),
        ', '.join(f'{i} {computed[i]}' for i in by_id if by_id[i]['kind'] == 'claim')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
