#!/usr/bin/env python3
"""PC40, PC-F06: check the implementation evidence list docs/pc-evidence.tsv.

Columns: id impl scope edge obligation kind audit ref status deps trust tags
discharges.

Kinds are kept apart and none is promoted to another:

  machine     a Rocq theorem; status proved; audit says which audit covers
              it, and every name in ref must be found there and in its
              source (see AUDITS below)
  review      a reading by hand; status assumed or open
  difftest    an empirical check; status checked or open, never proved
  assumption  an explicit premise (input domain, configuration, run
              condition, trusted function model); status assumed
  open        an obligation nobody has discharged; status open
  claim       a derived claim; status computed: proved only if every row
              it rests on (deps and trust, transitively) is proved,
              otherwise conditional

DISCHARGES (PC116).  A row of scope 'alone' holds only for an
implementation standing alone.  A composed row that removes it names it in
its discharges column: the named row must exist and have scope 'alone',
and only a composed row that is not a claim may discharge.  A composed
claim skips an 'alone' row only when a row it rests on discharges it; the
obligation's wording is not read.

Two kinds of dependency are kept apart:

  deps   logical dependency: the theorems and premises the claim is
         derived from;
  trust  source trust: what makes the objects of those theorems the real
         program (hand copies checked by difftest, pinned files).

A machine row may have logical deps on machine rows only.  trust may name
difftest, review or assumption rows only.

AUDITS.  "Print Assumptions" lists the axioms a Rocq statement rests on.
It does not check that the statement's objects are the real program (that
is what trust rows are for), it does not see a statement's own premises
(a Record of contracts is a premise, not an axiom), and it covers only the
statements it is run on.  So each machine row names its audit:

  closed       scripts/check-assumptions.sh runs Print Assumptions on it
               and requires "Closed under the global context"
  e2e          implementations/nginx/e2e/Audit.v prints it and
               tools/check-e2e.py compares with e2e/axioms.txt (VST and
               CompCert axioms, listed)
  unit:ID      a VST unit of implementations/nginx/proofs/ID, audited by
               the unit build against implementations/nginx/audit-baseline.tsv
               (audit ok, or extra: a declared extra axiom)
  hap:main     a VST theorem of implementations/haproxy/theories (PC96):
               implementations/haproxy/scripts/check-assumptions.sh prints
               it as FvHap.<dir>.<Module>.<name> and allows VST's axioms only
  hap:h1       a Clight theorem of implementations/haproxy/h1/theories:
               scripts/check-assumptions-h1.sh prints it as FvH1.<Module>.<name>

POLICY (PC-F06, PC-F07).  A claim about a real implementation (impl with
a version) must rest, through deps and trust, on rows carrying every
required tag, separately for each implementation it names: a tag counts
for an implementation only on a row whose impl names that
implementation.  So a composed claim needs nginx's tags from nginx rows
and HAProxy's from HAProxy rows; one side cannot stand in for the other.
  every implementation   init internal obs envback trust
  nginx                  domain config, and the decision's obligations
                         one by one: callee-compose callee-line
                         callee-caller callee-exec callee-host
                         callee-headers callee-prh callee-body
                         callee-handlers callee-target callee-close
                         callee-coverage
  haproxy                callee runcond writes config (PC98)
Deleting a row a claim needs therefore fails the check
(scripts/test_check_pc_evidence.py).

usage: check-pc-evidence.py [--root DIR] [--tsv FILE]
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
COLS = ['id', 'impl', 'scope', 'edge', 'obligation', 'kind', 'audit', 'ref', 'status', 'deps', 'trust', 'tags', 'discharges']
NGX_CALLEE = {'callee-compose', 'callee-line', 'callee-caller', 'callee-exec', 'callee-host', 'callee-headers',
              'callee-prh', 'callee-body', 'callee-handlers', 'callee-target', 'callee-close', 'callee-coverage'}
TAGS = {'init', 'internal', 'obs', 'envback', 'callee', 'trust', 'domain', 'config', 'runcond', 'writes'} | NGX_CALLEE
REQ_ALL = {'init', 'internal', 'obs', 'envback', 'trust'}
REQ_IMPL = {'nginx': {'domain', 'config'} | NGX_CALLEE, 'haproxy': {'callee', 'runcond', 'writes', 'config'}}


# PC-F16: which row scopes a claim of each scope must rest on.  A row
# of scope 'alone' holds only for an implementation standing alone; a
# composed claim skips it only by resting on a composed row whose
# obligation says '<id> is discharged'.
SCOPE_COVERS = {'standalone': {'-', 'standalone', 'alone'}, 'composed': {'-', 'standalone', 'alone', 'composed'}}
ROW_SCOPES = {'-', 'standalone', 'alone', 'composed'}


def families(impl):
    return {f for f in REQ_IMPL if f in impl}


def lst(x):
    return [] if x == '-' else x.split()


def find_def(files, name):
    pat = re.compile(r'^\s*(Theorem|Lemma|Corollary)\s+' + re.escape(name) + r'\b', re.M)
    return any(pat.search(open(p, errors='replace').read()) for p in files)


def check(root, tsv):
    errs = []
    with open(tsv, newline='') as f:
        rows = list(csv.reader(f, delimiter='\t'))
    if not rows or rows[0] != COLS:
        return ['header must be ' + '\t'.join(COLS)], {}, {}
    audit_closed = open(os.path.join(root, 'scripts', 'check-assumptions.sh')).read()
    e2e_path = os.path.join(root, 'implementations', 'nginx', 'e2e', 'Audit.v')
    audit_e2e = open(e2e_path).read() if os.path.exists(e2e_path) else ''
    units = {}
    bl = os.path.join(root, 'implementations', 'nginx', 'audit-baseline.tsv')
    if os.path.exists(bl):
        for line in open(bl):
            p = line.rstrip('\n').split('\t')
            if len(p) >= 5 and not line.startswith('#') and p[0] != 'id':
                units[p[0]] = p[4]
    srcs = {}

    def sources(mod):
        if mod not in srcs:
            srcs[mod] = [p for p in glob.glob(os.path.join(root, '**', mod + '.v'), recursive=True)
                         if '/_build/' not in p and '/.git/' not in p]
        return srcs[mod]

    by_id = {}
    for n, r in enumerate(rows[1:], start=2):
        if len(r) != len(COLS):
            errs.append(f'line {n}: {len(r)} columns, expected {len(COLS)}')
            continue
        d = dict(zip(COLS, r))
        i = d['id']
        if i in by_id:
            errs.append(f'line {n}: duplicate id {i}')
        by_id[i] = d
        k, st = d['kind'], d['status']
        if d['scope'] not in ROW_SCOPES:
            errs.append(f'{i}: unknown scope {d["scope"]}')
        if k not in KINDS:
            errs.append(f'{i}: unknown kind {k}')
            continue
        if st not in KINDS[k]:
            errs.append(f'{i}: kind {k} cannot have status {st}')
        for t in lst(d['tags']):
            if t not in TAGS:
                errs.append(f'{i}: unknown tag {t}')
        refs = lst(d['ref'])
        if k == 'machine':
            a = d['audit']
            if not refs:
                errs.append(f'{i}: machine row without a theorem')
            for ref in refs:
                if '.' not in ref:
                    errs.append(f'{i}: {ref} is not Module.name')
                    continue
                mod, name = ref.split('.', 1)
                if a == 'closed':
                    files = sources(mod)
                    if not re.search(r'^Print Assumptions ' + re.escape(ref) + r'\.$', audit_closed, re.M):
                        errs.append(f'{i}: {ref} is not in scripts/check-assumptions.sh')
                elif a == 'e2e':
                    files = sources(mod)
                    if not re.search(r'^Print Assumptions (\S+\.)?' + re.escape(ref) + r'\.$', audit_e2e, re.M):
                        errs.append(f'{i}: {ref} is not in implementations/nginx/e2e/Audit.v')
                elif a in ('hap:main', 'hap:h1'):
                    hb = os.path.join(root, 'implementations', 'haproxy')
                    sh, tdir, pre = (('check-assumptions.sh', os.path.join(hb, 'theories'), r'FvHap\.\w+\.')
                                     if a == 'hap:main' else
                                     ('check-assumptions-h1.sh', os.path.join(hb, 'h1', 'theories'), r'FvH1\.'))
                    shp = os.path.join(hb, 'scripts', sh)
                    txt = open(shp).read() if os.path.exists(shp) else ''
                    if not re.search(r'^Print Assumptions ' + pre + re.escape(ref) + r'\.$', txt, re.M):
                        errs.append(f'{i}: {ref} is not in implementations/haproxy/scripts/{sh}')
                    files = glob.glob(os.path.join(tdir, '**', mod + '.v'), recursive=True)
                elif a.startswith('unit:'):
                    u = a[5:]
                    if units.get(u) not in ('ok', 'extra'):
                        errs.append(f'{i}: unit {u} is not audited in implementations/nginx/audit-baseline.tsv')
                    base = os.path.join(root, 'implementations', 'nginx', 'proofs')
                    files = [p for p in [os.path.join(base, u, mod + '.v'), os.path.join(base, '_shared', mod + '.v')]
                             if os.path.exists(p)]
                else:
                    errs.append(f'{i}: machine row with audit {a!r} (closed, e2e, unit:ID, hap:main or hap:h1)')
                    continue
                if not files:
                    errs.append(f'{i}: no source for module {mod}')
                elif not find_def(files, name):
                    errs.append(f'{i}: {ref} is not a Theorem or Lemma of {mod}')
        else:
            if d['audit'] != '-':
                errs.append(f'{i}: only machine rows have an audit')
            for ref in refs:
                if '/' in ref and not os.path.exists(os.path.join(root, ref.split('#')[0])):
                    errs.append(f'{i}: {ref} does not exist')
        if k == 'claim' and d['deps'] == '-':
            errs.append(f'{i}: a claim needs deps')
    for i, d in by_id.items():
        for r in lst(d['discharges']):
            if d['scope'] != 'composed' or d['kind'] == 'claim':
                errs.append(f'{i}: only a composed row that is not a claim may discharge ({r})')
            if r not in by_id:
                errs.append(f'{i}: discharges unknown row {r}')
            elif by_id[r]['scope'] != 'alone':
                errs.append(f'{i}: discharges {r}, which is not an alone row')
    deps = {i: lst(d['deps']) for i, d in by_id.items()}
    trust = {i: lst(d['trust']) for i, d in by_id.items()}
    for i in by_id:
        for x in deps[i] + trust[i]:
            if x not in by_id:
                errs.append(f'{i}: unknown dep {x}')
        for x in trust[i]:
            if x in by_id and by_id[x]['kind'] not in ('difftest', 'review', 'assumption'):
                errs.append(f'{i}: trust dep {x} is a {by_id[x]["kind"]} row')
        if by_id[i]['kind'] == 'machine':
            for x in deps[i]:
                if x in by_id and by_id[x]['kind'] != 'machine':
                    errs.append(f'{i}: a machine row depends on {x} ({by_id[x]["kind"]})')
    state, order = {}, []

    def visit(i, path):
        if state.get(i) == 2:
            return
        if state.get(i) == 1:
            errs.append('dependency cycle: ' + ' -> '.join(path + [i]))
            return
        state[i] = 1
        for x in deps[i] + trust[i]:
            if x in by_id:
                visit(x, path + [i])
        state[i] = 2
        order.append(i)
    for i in by_id:
        visit(i, [])
    computed, tags = {}, {}
    for i in order:
        d = by_id[i]
        below = [x for x in deps[i] + trust[i] if x in by_id]
        tags[i] = {(f, t) for f in families(d['impl']) for t in lst(d['tags'])}.union(*[tags.get(x, set()) for x in below])
        if d['kind'] == 'claim':
            computed[i] = 'proved' if all(computed.get(x) == 'proved' for x in below) else 'conditional'
            if d['status'] != computed[i]:
                errs.append(f'{i}: status {d["status"]}, computed {computed[i]}')
            if re.search(r'\d', d['impl']):
                need = {(f, t) for f in families(d['impl']) for t in REQ_ALL | REQ_IMPL[f]}
                miss = sorted(need - tags[i])
                if miss:
                    errs.append(f'{i}: rests on no row tagged ' + ', '.join(f'{t} ({f})' for f, t in miss))
        else:
            computed[i] = d['status']
    # PC-F13, PC-F16: a claim about an implementation rests on every row
    # in its scope that carries one of the implementation's required tags,
    # one by one: a tag another row still provides does not stand in for a
    # deleted row.  The scope is read from the scope column, not from the
    # impl text: a standalone claim covers the rows of its family whose
    # scope is '-', standalone or alone; a composed claim covers every row
    # of its families, except an 'alone' row that a composed row it rests
    # on discharges (its discharges column, PC116).
    reach = {}
    for i in order:
        reach[i] = {i}.union(*[reach.get(x, set()) for x in deps[i] + trust[i] if x in by_id])
    for i in order:
        d = by_id[i]
        if d['kind'] != 'claim':
            continue
        if d['scope'] not in SCOPE_COVERS:
            errs.append(f'{i}: claim scope must be one of {sorted(SCOPE_COVERS)}')
            continue
        dis = {r for x in reach[i] if by_id[x]['scope'] == 'composed' and by_id[x]['kind'] != 'claim'
               for r in lst(by_id[x]['discharges'])}
        for f in families(d['impl']):
            for r, e in by_id.items():
                if e['kind'] == 'claim' or f not in families(e['impl']) or e['scope'] not in SCOPE_COVERS[d['scope']]:
                    continue
                if d['scope'] == 'composed' and e['scope'] == 'alone' and r in dis:
                    continue
                if set(lst(e['tags'])) & (REQ_ALL | REQ_IMPL[f]) and r not in reach[i]:
                    errs.append(f'{i}: does not rest on {r} ({f}, scope {e["scope"]}, tagged {e["tags"]})')
    return errs, by_id, computed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--tsv')
    a = ap.parse_args()
    tsv = a.tsv or os.path.join(a.root, 'docs', 'pc-evidence.tsv')
    errs, by_id, computed = check(a.root, tsv)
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
