#!/usr/bin/env python3
"""PC119: regression tests of the method's tools on the two cases.

The real nginx and HAProxy descriptors, the composition list, the
dependency graph and the report must pass.  Each of the following must
fail scripts/check-pc-impl.py:

- a descriptor without configuration rows, with a configuration row that
  carries no config tag, with a bad commit, with a claim that is not a
  claim row, with a trust row that is machine, with an evidence theorem
  that does not exist, with an implementation model that is not an
  Inductive, with a machine connection row, with an input-domain row the
  claim does not rest on;
- a composition with an unknown part, with a claim that is not composed,
  with a discharging row that discharges nothing;
- deleting the composition list or a descriptor (a claim loses its
  descriptor);
- PC-F24: discharging rows that are not the claim's, a composition
  theorem or witness off the claim's path, an evidence or witness theorem
  of a row the claim neither rests on nor names as a witness;
- PC128: an observation whose label or projection is no Definition of
  the implementation model, without projection rows, with a choice row
  not tagged obs, or missing;
- PC-F26: a version series that is not the version's, a row about
  another version, no or unknown required tags, a malformed audit;
- PC-F27: deps a proof does not use, or a use the deps do not register
  (scripts/pc-proof-deps.py), among them H16g's old registration.

And for the generated files:

- the report names every row each claim rests on, every theorem of those
  machine rows, and each implementation's commit (traceability);
- the graph keeps deps and trust apart (N9 and H9 are trust of P3, not
  logical) and changes when a row's dependency changes.

usage: test_pc_framework.py
"""
import copy, importlib.util, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import pcimpl  # noqa: E402


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(ROOT, 'scripts', file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


cpi = load('cpi', 'check-pc-impl.py')
ppd = load('ppd', 'pc-proof-deps.py')
graph = load('graph', 'pc-evidence-graph.py')
rep = load('rep', 'pc-report.py')


def main():
    impls = pcimpl.load_impls(ROOT)
    comps = pcimpl.load_compositions(ROOT)
    ev = pcimpl.load_evidence(ROOT)
    fails, n = [], 0
    if cpi.check(ROOT, impls, comps, ev):
        print('error: the real descriptors do not pass', file=sys.stderr)
        return 1

    def mut_impl(i, f, why):
        nonlocal n
        n += 1
        m = copy.deepcopy(impls)
        f(m[i])
        if not cpi.check(ROOT, m, comps, ev):
            fails.append(f'{i}: {why} passes')

    def setk(path, val):
        def f(d):
            x = d
            for k in path[:-1]:
                x = x[k]
            x[path[-1]] = val
        return f

    for i in sorted(impls):
        mut_impl(i, setk(['config', 'rows'], []), 'no configuration row')
        mut_impl(i, setk(['upstream', 'commit'], 'deadbeef'), 'a bad commit')
        mut_impl(i, setk(['evidence', 'claim'], 'G1'), 'a claim that is not a claim row')
        mut_impl(i, setk(['trust', 'rows'], ['G1']), 'a machine trust row')
        mut_impl(i, setk(['evidence', 'evidence_theorem'], 'PCEvid.no_such_theorem'), 'an unknown evidence theorem')
        mut_impl(i, setk(['evidence', 'impl_model'], 'PCEvid.Evidence'), 'an implementation model that is no Inductive')
        mut_impl(i, setk(['source_audit', 'step'], 'NoSuchStep'), 'a step relation the model lacks')
        mut_impl(i, lambda d: d.pop('runtime'), 'a missing runtime field')
    mut_impl('nginx', setk(['config', 'rows'], ['N10']), 'a configuration row without the config tag')
    mut_impl('haproxy', setk(['source_audit', 'conn_rows'], ['H5', 'H6', 'H7', 'H12', 'H5m']), 'a machine connection row')
    mut_impl('haproxy', setk(['input_domain', 'rows'], ['H13', 'P0']), 'an input-domain row the claim does not rest on')

    def mut_comp(f, why):
        nonlocal n
        n += 1
        m = copy.deepcopy(comps)
        f(m[0])
        if not cpi.check(ROOT, impls, m, ev):
            fails.append(f'composition: {why} passes')

    mut_comp(lambda c: c.__setitem__('parts', ['nginx', 'pingora']), 'an unknown part')
    mut_comp(lambda c: c.__setitem__('claim', 'H11'), 'a claim that is not composed')
    mut_comp(lambda c: c.__setitem__('discharging_rows', ['P1']), 'a discharging row that discharges nothing')
    mut_comp(lambda c: c.__setitem__('theorem', 'PCNgxHapStage.no_such_theorem'), 'an unknown composition theorem')
    # PC-F24: what the report shows is what the list rests on.
    mut_comp(lambda c: c.__setitem__('discharging_rows', ['P0']), 'discharging rows short of the claim\'s path')
    mut_comp(lambda c: c.__setitem__('theorem', 'PCNgxHapStage.nh_stage_profile'), 'a composition theorem off the claim\'s path (P4e)')
    mut_comp(lambda c: c.__setitem__('witness', 'PCNginxHapRun.nginx_hap_witness'), 'a composition witness that is no witness row (P2)')
    mut_comp(lambda c: c.__setitem__('parts', ['nginx', 'nginx']), 'parts that are not the claim\'s implementations')
    mut_impl('nginx', setk(['evidence', 'witness'], 'PCNgxDecide.idec_acc09'), 'a witness theorem of no witness row of the claim')
    mut_impl('nginx', setk(['evidence', 'evidence_theorem'], 'PCNgxConnRun.conn_witness'), 'an evidence theorem the claim does not rest on')
    # PC128: the observation.
    mut_impl('nginx', setk(['observation', 'label'], 'PCNgxConn.no_label'), 'a label that is no Definition')
    mut_impl('haproxy', setk(['observation', 'projection'], 'PCHap.hinit'), 'a projection outside the implementation model')
    mut_impl('nginx', setk(['observation', 'projection_rows'], []), 'no projection row')
    mut_impl('haproxy', setk(['observation', 'choice_rows'], ['H10']), 'an observation choice not tagged obs')
    mut_impl('nginx', lambda d: d.pop('observation'), 'no observation')
    # PC-F26: what the checkers read from the descriptors.
    mut_impl('nginx', setk(['version_series'], '1.30.x'), 'a version series that is not the version\'s')
    # PC126: versions, commits and configuration, one by one.
    for i in sorted(impls):
        mut_impl(i, setk(['version'], impls[i]['version'] + '9'), 'a version the fingerprints do not name')
        mut_impl(i, setk(['upstream', 'commit'], 'a' * 40), 'a commit the fingerprints do not name')
        mut_impl(i, setk(['config', 'rows'], ['NOPE']), 'a configuration row not in the list')
        mut_impl(i, setk(['evidence', 'profile_theorem'], impls[i]['evidence']['profile_theorem'] + '_old'),
                 'a renamed profile theorem')
    mut_impl('haproxy', setk(['evidence', 'required_tags'], []), 'no required tags')
    mut_impl('haproxy', setk(['evidence', 'required_tags'], ['callee', 'never-carried']), 'a required tag no row carries')
    mut_impl('nginx', setk(['evidence', 'audits'], [{'id': 'e2e', 'text': 'x'}]), 'an audit with neither file nor baseline')
    n += 1
    ev2 = copy.deepcopy(ev)
    ev2['N10']['impl'] = 'nginx 1.30.0'
    if not cpi.check(ROOT, impls, comps, ev2):
        fails.append('a row about another nginx version passes')
    n += 1
    if not cpi.check(ROOT, impls, [], ev):
        fails.append('deleting the composition list passes')
    for i in sorted(impls):
        n += 1
        m = {k: v for k, v in impls.items() if k != i}
        if not cpi.check(ROOT, m, comps, ev):
            fails.append(f'deleting the {i} descriptor passes')

    # Traceability of the report: every row each claim rests on (the
    # closure of scripts/pcimpl.py, premises included), every witness and
    # auxiliary row, and every theorem of those machine rows.
    txt = rep.report(ROOT)
    for cl in [d['evidence']['claim'] for d in impls.values()] + [c['claim'] for c in comps]:
        named = pcimpl.claim_closure(ev, cl)['full'] | set(pcimpl.lst(ev[cl]['witnesses'])) | set(pcimpl.lst(ev[cl]['aux']))
        for x in sorted(named):
            n += 1
            if f'{x} ' not in txt and f'`{x}`' not in txt and f' {x} |' not in txt:
                fails.append(f'the report does not name {x}, which {cl} rests on or names')
            if ev[x]['kind'] == 'machine':
                for r in pcimpl.lst(ev[x]['ref']):
                    n += 1
                    if f'`{r}`' not in txt and r not in txt:
                        fails.append(f'the report does not name {r} ({x})')
    for d in impls.values():
        n += 1
        if d['upstream']['commit'] not in txt:
            fails.append(f'the report does not name the {d["id"]} commit')

    # The graph keeps deps and trust apart, and follows the list.
    g = graph.graph(ev)
    n += 1
    p3 = g['claims']['P3']
    if not ({'N9', 'H9'} <= set(p3['trust']) and not ({'N9', 'H9'} & set(p3['logical']))):
        fails.append('the graph mixes trust into logical dependency for P3')
    # PC-F24: P3 rests on P4, names P4w as a witness, and does not rest on
    # the discharged H13; the graph's closure is the report's.
    n += 1
    if not ('P4' in p3['rests_on'] and p3['witnesses'][:1] == ['P4w'] and 'P4w' not in p3['rests_on']
            and p3['discharged'] == ['H12m', 'H13'] and 'H13' not in p3['rests_on']):
        fails.append('the graph does not show P4, P4w and the discharge of H13 for P3')
    for cl, c in g['claims'].items():
        n += 1
        if set(c['rests_on']) != pcimpl.claim_closure(ev, cl)['full']:
            fails.append(f'the graph and pcimpl.claim_closure differ for {cl}')
    n += 1
    ev2 = copy.deepcopy(ev)
    ev2['H11']['deps'] = ev2['H11']['deps'].replace('H15', '').strip()
    if graph.render(graph.graph(ev2)) == graph.render(g):
        fails.append('the graph does not change when H11 loses H15')

    # PC-F27: the deps of machine rows against the proofs, both ways.
    import csv, tempfile
    head = list(next(iter(ev.values())).keys())
    for why, rid, deps in [('H16g resting on evidence_weaken (G4) and H12m again', 'H16g', 'H5m H6m H7m H12g G4'),
                           ('H16g without the obligations it uses', 'H16g', 'H12g'),
                           ('N3 without N2', 'N3', 'G3 N1'),
                           ('P4w resting on P4, which its proof does not use', 'P4w', 'P4')]:
        n += 1
        ev2 = copy.deepcopy(ev)
        ev2[rid]['deps'] = deps
        with tempfile.NamedTemporaryFile('w', suffix='.tsv', delete=False, newline='') as f:
            w = csv.writer(f, delimiter='\t', lineterminator='\n')
            w.writerow(head)
            for d in ev2.values():
                w.writerow([d[c] for c in head])
            name = f.name
        try:
            if not ppd.check(ROOT, tsv=name)[0]:
                fails.append(f'pc-proof-deps: {why} passes')
        finally:
            os.unlink(name)
    for f in fails:
        print('error: ' + f, file=sys.stderr)
    if fails:
        return 1
    print(f'test_pc_framework: {n} checks and mutations, all as expected')
    return 0


if __name__ == '__main__':
    sys.exit(main())
