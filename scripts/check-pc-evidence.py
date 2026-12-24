#!/usr/bin/env python3
"""PC40, PC-F06, PC-F24-F26, PC121-PC124, PC128: check the implementation
evidence list docs/pc-evidence.tsv.

Columns: id impl scope edge obligation kind audit ref status deps trust tags
discharges premises witnesses aux.

Kinds are kept apart and none is promoted to another (PC123):

  machine     a Rocq theorem; status proved; audit says which audit covers
              it, and every name in ref must be found there and in its
              source (see AUDITS below)
  review      a reading by hand; status assumed or open
  difftest    an empirical check; status checked or open, never proved
  assumption  an explicit premise (input domain, configuration, run
              condition, trusted function model); status assumed
  open        an obligation nobody has discharged; status open
  claim       a derived claim; status computed: proved only if every row
              it rests on (deps, trust and premises, transitively) is
              proved, otherwise conditional

Edges (PC-F24).  Five columns name other rows, and they are kept apart:

  deps        logical dependency: the theorems and premises a row is
              derived from.  A machine row depends on machine rows only.
  trust       source trust: what makes the objects of those theorems the
              real program (difftest, review or assumption rows only).  A
              difftest row is reached through trust only.
  premises    PC122: the explicit premises of a machine row's theorems
              (Section hypotheses, the environment of a conformance
              statement, a function contract's precondition), as rows of
              any kind but claim.  A machine row stays proved: it is an
              implication; a claim that reaches it rests on its premises.
              The column must be what docs/pc-premises.tsv registers for
              the row, and that file must cover every Section hypothesis
              and every premise name (from the descriptors) the theorem
              statements mention (scripts/pcimpl.py rocq_theorem).
  witnesses   PC128: non-emptiness evidence: machine rows, proved, about
              the implementations the claim names, that the claim does
              not rest on.  That a witness runs the step relation of the
              claim's theorems is checked on its statement
              (scripts/check-pc-impl.py); its deps are only what its
              proof uses (PC-F27).  Every claim has witnesses covering each
              implementation it names.
  aux         auxiliary evidence named for the reader (a projection
              lemma, a model-level run, an interface instance); not
              rested on, not a witness.  Neither witnesses nor aux change
              a status.

DISCHARGES (PC116, PC-F25, PC124).  A row of scope 'alone' holds only
for an implementation standing alone.  A composed row that removes it
names it in its discharges column.  The discharging row must be a
machine row, proved (a review or an assumption never discharges), of
scope composed, about at least two implementations, among them the
discharged row's; its own premises (transitively, with its deps) must
not reach a row it discharges; and it must be on the logical path (deps
and trust) of a composed claim.  A composed claim skips a premise edge
into a row a discharger on its logical path discharges; it may not rest
on such a row through deps or trust.  The discharger's other premises
stay in the claim's closure.

CLOSURE (PC121).  Every row is rested on by a claim, or is a witness or
auxiliary row of one, or is reached from such a row: nothing in the list
is outside every claim.

AUDITS (PC-F26: the kinds come from scripts/pcimpl.py AUDIT_CLOSED and
the descriptors' "audits" lists, not from this file).  "Print
Assumptions" lists the axioms a Rocq statement rests on.
It does not check that the statement's objects are the real program (that
is what trust rows are for), it does not see a statement's own premises
(that is the premises column), and it covers only the statements it is
run on.  So each machine row names its audit:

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

POLICY (PC-F06, PC-F07, PC-F26).  Nothing here names an implementation:
the implementation keys, the tags each needs and the premise names come
from the descriptors (implementations/*/pc-source/impl.json,
evidence.required_tags, evidence.premise_names), and a claim is about a
real implementation when a descriptor or docs/pc-compositions.json names
it.  Such a claim must rest, through deps, trust and premises, on rows
carrying every required tag, separately for each implementation it
names (a tag counts for an implementation only on a row whose impl names
it), and on every row of its scope that carries one of those tags,
except an 'alone' row a composed row on its path discharges.

--root is where the list, the descriptors and the documents are; --src
is where the Rocq sources and audit scripts are (default: --root), so a
component kept outside the repository's tree (PC125)
is checked by the same code.

usage: check-pc-evidence.py [--root DIR] [--src DIR] [--tsv FILE] [--premises FILE]
"""
import argparse, csv, functools, glob, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pcimpl  # noqa: E402

KINDS = {
    'machine': {'proved'},
    'review': {'assumed', 'open'},
    'difftest': {'checked', 'open'},
    'assumption': {'assumed'},
    'open': {'open'},
    'claim': {'proved', 'conditional'},
}
COLS = ['id', 'impl', 'scope', 'edge', 'obligation', 'kind', 'audit', 'ref', 'status', 'deps', 'trust', 'tags',
        'discharges', 'premises', 'witnesses', 'aux']
PREMISE_COLS = ['row', 'theorem', 'premise', 'kind', 'rows', 'note']
PREMISE_KINDS = {'premise', 'contract', 'generic', 'concl'}
REQ_ALL = pcimpl.REQ_ALL

# PC-F16: which row scopes a claim of each scope must rest on.
SCOPE_COVERS = {'standalone': {'-', 'standalone', 'alone'}, 'composed': {'-', 'standalone', 'alone', 'composed'}}
ROW_SCOPES = {'-', 'standalone', 'alone', 'composed'}


def lst(x):
    return [] if x == '-' else x.split()


# The tests call check() hundreds of times on the same sources, with more
# patterns than re keeps compiled.  Kept per text, never per file name: a
# file that changes is seen.
@functools.lru_cache(maxsize=None)
def found(pat, text):
    return re.search(pat, text, re.M) is not None


def find_def(files, name):
    pat = r'^\s*(Theorem|Lemma|Corollary)\s+' + re.escape(name) + r'\b'
    return any(found(pat, pcimpl.read_text(p)) for p in files)


def check(root, tsv, src=None, impls=None, comps=None, premises_tsv=None):
    src = src or root
    errs = []
    impls = pcimpl.load_impls(root) if impls is None else impls
    comps = pcimpl.load_compositions(root) if comps is None else comps
    ks = pcimpl.keys(impls)
    req = pcimpl.required_tags(impls)
    tagset = pcimpl.allowed_tags(impls)
    vocab = pcimpl.premise_vocab(impls)
    real = pcimpl.registered_claims(impls, comps)

    def families(impl):
        return pcimpl.families(impl, ks)

    with open(tsv, newline='') as f:
        rows = list(csv.reader(f, delimiter='\t'))
    if not rows or rows[0] != COLS:
        return ['header must be ' + '\t'.join(COLS)], {}, {}
    audits = pcimpl.audits(impls)
    texts, bls = {}, {}

    def audit_text(f):
        if f not in texts:
            q = os.path.join(src, f)
            texts[f] = open(q).read() if os.path.exists(q) else ''
        return texts[f]

    def baseline(f):
        if f not in bls:
            bls[f] = {}
            q = os.path.join(src, f)
            if os.path.exists(q):
                for line in open(q):
                    p = line.rstrip('\n').split('\t')
                    if len(p) >= 5 and not line.startswith('#') and p[0] != 'id':
                        bls[f][p[0]] = p[4]
        return bls[f]
    srcs = {}

    def sources(mod):
        if mod not in srcs:
            srcs[mod] = pcimpl.rocq_sources(src, mod)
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
            if t not in tagset:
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
                au = audits.get(a) or (audits.get(a.split(':', 1)[0] + ':*') if ':' in a else None)
                if au is None:
                    errs.append(f'{i}: machine row with audit {a!r} (one of {", ".join(sorted(audits))})')
                    continue
                unit = a.split(':', 1)[1] if au['id'].endswith(':*') else ''
                if 'baseline' in au:
                    if baseline(au['baseline']).get(unit) not in ('ok', 'extra'):
                        errs.append(f'{i}: unit {unit} is not audited in {au["baseline"]}')
                else:
                    pat = au['pattern'].replace('{ref}', re.escape(ref))
                    if not found(pat, audit_text(au['file'])):
                        errs.append(f'{i}: {ref} is not in {au["file"]}')
                if au.get('sources'):
                    files = [q for d0 in au['sources'] for q in glob.glob(
                        os.path.join(src, d0.replace('{unit}', unit), '**', mod + '.v'), recursive=True)
                        if '/_build/' not in q]
                else:
                    files = sources(mod)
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
        if k != 'machine' and d['premises'] != '-':
            errs.append(f'{i}: only a machine row has premises')
        if k != 'claim' and d['aux'] != '-':
            errs.append(f'{i}: only a claim names auxiliary rows')
        if k not in ('claim', 'machine') and d['witnesses'] != '-':
            errs.append(f'{i}: only a claim or a machine row names witnesses')
    if errs:
        return errs, by_id, {}
    ev = by_id
    deps = {i: lst(d['deps']) for i, d in ev.items()}
    trust = {i: lst(d['trust']) for i, d in ev.items()}
    prem = {i: lst(d['premises']) for i, d in ev.items()}
    for i, d in ev.items():
        for col in ('deps', 'trust', 'premises', 'witnesses', 'aux', 'discharges'):
            for x in lst(d[col]):
                if x not in ev:
                    errs.append(f'{i}: unknown {col} row {x}')
                elif x == i:
                    errs.append(f'{i}: names itself in {col}')
        for x in trust[i]:
            if x in ev and ev[x]['kind'] not in ('difftest', 'review', 'assumption'):
                errs.append(f'{i}: trust dep {x} is a {ev[x]["kind"]} row')
        for x in deps[i] + prem[i]:
            if x in ev and ev[x]['kind'] == 'difftest':
                errs.append(f'{i}: {x} is a difftest row: it is source trust, never a logical dependency or premise')
        for x in prem[i]:
            if x in ev and ev[x]['kind'] == 'claim':
                errs.append(f'{i}: premise {x} is a claim')
        if d['kind'] == 'machine':
            for x in deps[i]:
                if x in ev and ev[x]['kind'] != 'machine':
                    errs.append(f'{i}: a machine row depends on {x} ({ev[x]["kind"]})')
    if errs:
        return errs, ev, {}
    # cycles over every edge that is followed
    state = {}

    def visit(i, path):
        if state.get(i) == 2:
            return
        if state.get(i) == 1:
            errs.append('dependency cycle: ' + ' -> '.join(path + [i]))
            return
        state[i] = 1
        for x in deps[i] + trust[i] + prem[i]:
            visit(x, path + [i])
        state[i] = 2
    for i in ev:
        visit(i, [])
    if errs:
        return errs, ev, {}
    cl = {i: pcimpl.claim_closure(ev, i) for i in ev}

    # PC122: the premises column against docs/pc-premises.tsv and the sources.
    errs += check_premises(root, src, ev, vocab, premises_tsv)

    # PC116, PC-F25, PC124: discharges.
    composed_claims = [i for i, d in ev.items() if d['kind'] == 'claim' and d['scope'] == 'composed']
    for i, d in ev.items():
        out = lst(d['discharges'])
        if not out:
            continue
        if d['kind'] != 'machine' or d['status'] != 'proved':
            errs.append(f'{i}: only a proved machine row discharges (kind {d["kind"]}); a review or an assumption never does')
        if d['scope'] != 'composed':
            errs.append(f'{i}: only a composed row discharges')
        fam = families(d['impl'])
        if len(fam) < 2:
            errs.append(f'{i}: a discharging row names at least two implementations ({d["impl"]})')
        # what it rests on, a premise discharged by another composed row on
        # its own logical path aside (P4 rests on P0 for the models)
        other = set()
        for x in pcimpl.dischargers(ev, cl[i]['logic']) - {i}:
            other |= set(lst(ev[x]['discharges']))
        own = pcimpl.closure_from(ev, [i], ('deps', 'trust', 'premises'), frozenset(other))
        for r in out:
            if ev[r]['scope'] != 'alone':
                errs.append(f'{i}: discharges {r}, which is not an alone row')
            if not families(ev[r]['impl']) or not families(ev[r]['impl']) <= fam:
                errs.append(f'{i}: discharges {r} ({ev[r]["impl"]}), which is no component of {d["impl"]}')
            if r in own:
                errs.append(f'{i}: discharges {r}, which its own deps or premises rest on')
        if not any(i in cl[c]['logic'] for c in composed_claims):
            errs.append(f'{i}: discharges {" ".join(out)} but is on the logical path of no composed claim')
    for c in composed_claims:
        for r in cl[c]['discharged']:
            if r in cl[c]['logic']:
                errs.append(f'{c}: rests on {r} through deps or trust, although a row on its path discharges it')

    # Status, tags and scope coverage, over the full closure.
    computed = {}
    for i, d in ev.items():
        if d['kind'] != 'claim':
            computed[i] = d['status']
    for i, d in ev.items():
        if d['kind'] != 'claim':
            continue
        below = cl[i]['full']
        bad = [x for x in below if ev[x]['kind'] == 'claim']
        if bad:
            errs.append(f'{i}: rests on another claim ({" ".join(sorted(bad))})')
        computed[i] = 'proved' if all(ev[x]['status'] == 'proved' for x in below) else 'conditional'
        if d['status'] != computed[i]:
            errs.append(f'{i}: status {d["status"]}, computed {computed[i]}')
        if d['scope'] not in SCOPE_COVERS:
            errs.append(f'{i}: claim scope must be one of {sorted(SCOPE_COVERS)}')
            continue
        if i not in real:
            continue
        tags = {(f, t) for x in below | {i} for f in families(ev[x]['impl']) for t in lst(ev[x]['tags'])}
        need = {(f, t) for f in families(d['impl']) for t in REQ_ALL | req.get(f, set())}
        miss = sorted(need - tags)
        if miss:
            errs.append(f'{i}: rests on no row tagged ' + ', '.join(f'{t} ({f})' for f, t in miss))
        # PC-F13, PC-F16: every row of its scope that carries a required tag.
        for f in families(d['impl']):
            for r, e in ev.items():
                if e['kind'] == 'claim' or f not in families(e['impl']) or e['scope'] not in SCOPE_COVERS[d['scope']]:
                    continue
                if d['scope'] == 'composed' and e['scope'] == 'alone' and r in cl[i]['discharged']:
                    continue
                if set(lst(e['tags'])) & (REQ_ALL | req.get(f, set())) and r not in below:
                    errs.append(f'{i}: does not rest on {r} ({f}, scope {e["scope"]}, tagged {e["tags"]})')

    # PC128, PC-F24: witnesses and auxiliary rows.
    for i, d in ev.items():
        below = cl[i]['full']
        cover = set()
        for w in lst(d['witnesses']):
            e = ev[w]
            if e['kind'] != 'machine' or e['status'] != 'proved':
                errs.append(f'{i}: witness {w} is not a proved machine row')
            if w in below:
                errs.append(f'{i}: witness {w} is rested on: a witness is not a logical dependency')
            fw = families(e['impl'])
            if not fw or not fw <= families(d['impl']):
                errs.append(f'{i}: witness {w} ({e["impl"]}) is about no implementation {i} names')
            cover |= families(e['impl'])
        for x in lst(d['aux']):
            if x in below:
                errs.append(f'{i}: auxiliary row {x} is rested on')
            if x in lst(d['witnesses']):
                errs.append(f'{i}: {x} is both a witness and an auxiliary row')
        if d['kind'] == 'claim' and i in real:
            miss = families(d['impl']) - cover
            if miss:
                errs.append(f'{i}: no witness for {", ".join(sorted(miss))}')
            if d['scope'] == 'composed' and not any(families(ev[w]['impl']) >= families(d['impl'])
                                                     and ev[w]['scope'] == 'composed' for w in lst(d['witnesses'])):
                errs.append(f'{i}: no composed witness')

    # PC121: nothing outside every claim.
    covered = set()
    for i, d in ev.items():
        if d['kind'] == 'claim':
            starts = {i} | cl[i]['full'] | set(lst(d['witnesses'])) | set(lst(d['aux']))
            covered |= starts | pcimpl.closure_from(ev, starts, ('deps', 'trust', 'premises'))
    for i in ev:
        if i not in covered:
            errs.append(f'{i}: no claim rests on it, and it is no witness or auxiliary row of one')
    return errs, ev, computed


def check_premises(root, src, ev, vocab, path=None):
    """PC122: docs/pc-premises.tsv registers, for each machine row, the
    explicit premises of its theorems; the row's premises column is the
    union of the rows registered for premise and contract lines."""
    errs = []
    path = path or os.path.join(root, 'docs', 'pc-premises.tsv')
    if not os.path.exists(path):
        return [f'{path} missing']
    with open(path, newline='') as f:
        rows = [r for r in csv.reader((l for l in f if not l.startswith('#')), delimiter='\t')]
    if not rows or rows[0] != PREMISE_COLS:
        return ['pc-premises: header must be ' + '\t'.join(PREMISE_COLS)]
    lines = [dict(zip(PREMISE_COLS, r)) for r in rows[1:] if r]
    thm = {}
    for i, d in ev.items():
        if d['kind'] == 'machine':
            for ref in lst(d['ref']):
                t = pcimpl.rocq_theorem(src, ref)
                if t is not None:
                    thm[(i, ref)] = t
    want = {}
    for n, l in enumerate(lines, start=2):
        if len(l) != len(PREMISE_COLS):
            errs.append(f'pc-premises line {n}: {len(l)} columns')
            continue
        r, th, pr, k = l['row'], l['theorem'], l['premise'], l['kind']
        if r not in ev or ev[r]['kind'] != 'machine':
            errs.append(f'pc-premises line {n}: {r} is not a machine row')
            continue
        refs = lst(ev[r]['ref']) if th == '*' else [th]
        if th != '*' and th not in lst(ev[r]['ref']):
            errs.append(f'pc-premises line {n}: {th} is not a theorem of {r}')
            continue
        if k not in PREMISE_KINDS:
            errs.append(f'pc-premises line {n}: kind {k} (one of {sorted(PREMISE_KINDS)})')
        rs = lst(l['rows'])
        if k in ('premise', 'contract') and not rs:
            errs.append(f'pc-premises line {n}: a {k} line names the rows that register it')
        if k in ('generic', 'concl') and rs:
            errs.append(f'pc-premises line {n}: a {k} line names no row')
        if k in ('generic', 'concl', 'contract') and l['note'] in ('', '-'):
            errs.append(f'pc-premises line {n}: a {k} line says why')
        for x in rs:
            if x not in ev or ev[x]['kind'] == 'claim':
                errs.append(f'pc-premises line {n}: {x} is not a row that can carry a premise')
        if k in ('premise', 'contract'):
            want.setdefault(r, set()).update(rs)
        m = re.fullmatch(r'(sec|stmt):(\*|[\w\']+)', pr)
        if not m:
            errs.append(f'pc-premises line {n}: premise must be sec:NAME, sec:* or stmt:NAME')
            continue
        where, name = m.groups()
        if name == '*' and (where != 'sec' or k != 'contract'):
            errs.append(f'pc-premises line {n}: sec:* is for the precondition of a function contract only')
        found = [thm[(r, x)] for x in refs if (r, x) in thm]
        if not found:
            errs.append(f'pc-premises line {n}: no source for {th} of {r}')
        elif name != '*' and not any((name in t[2]) if where == 'sec' else pcimpl.mentions(t[1], name) for t in found):
            errs.append(f'pc-premises line {n}: {pr} is not in the statement or the sections of {th} ({r})')
    cov = {}
    for l in lines:
        cov.setdefault(l.get('row'), []).append(l)
    for (i, ref), (_, text, hyps) in thm.items():
        ls = [l for l in cov.get(i, []) if l['theorem'] in ('*', ref)]
        sec = {l['premise'][4:] for l in ls if l['premise'].startswith('sec:')}
        st = {l['premise'][5:] for l in ls if l['premise'].startswith('stmt:')}
        for h in hyps:
            if h not in sec and '*' not in sec:
                errs.append(f'{i}: {ref}: Section hypothesis {h} is not registered in pc-premises.tsv')
        for v in sorted(vocab):
            if pcimpl.mentions(text, v) and v not in st:
                errs.append(f'{i}: {ref}: the statement names {v}, which pc-premises.tsv does not register')
    for i, d in ev.items():
        if d['kind'] == 'machine' and set(lst(d['premises'])) != want.get(i, set()):
            errs.append(f'{i}: premises column {d["premises"]}, pc-premises.tsv gives '
                        + (' '.join(sorted(want.get(i, set()))) or '-'))
    return errs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--src')
    ap.add_argument('--tsv')
    ap.add_argument('--premises')
    a = ap.parse_args()
    tsv = a.tsv or os.path.join(a.root, 'docs', 'pc-evidence.tsv')
    errs, by_id, computed = check(a.root, tsv, a.src, premises_tsv=a.premises)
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
