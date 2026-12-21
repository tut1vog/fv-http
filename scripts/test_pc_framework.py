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
  descriptor).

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
    n += 1
    if not cpi.check(ROOT, impls, [], ev):
        fails.append('deleting the composition list passes')
    for i in sorted(impls):
        n += 1
        m = {k: v for k, v in impls.items() if k != i}
        if not cpi.check(ROOT, m, comps, ev):
            fails.append(f'deleting the {i} descriptor passes')

    # Traceability of the report.
    txt = rep.report(ROOT)
    for cl in [d['evidence']['claim'] for d in impls.values()] + [c['claim'] for c in comps]:
        for x in sorted(pcimpl.closure(ev, cl)):
            n += 1
            if f'{x} ' not in txt and f'`{x}`' not in txt and f' {x} |' not in txt:
                fails.append(f'the report does not name {x}, which {cl} rests on')
            if ev[x]['kind'] == 'machine':
                for r in pcimpl.lst(ev[x]['ref']):
                    n += 1
                    if f'`{r}`' not in txt:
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
    n += 1
    ev2 = copy.deepcopy(ev)
    ev2['H11']['deps'] = ev2['H11']['deps'].replace('H15', '').strip()
    if graph.render(graph.graph(ev2)) == graph.render(g):
        fails.append('the graph does not change when H11 loses H15')

    for f in fails:
        print('error: ' + f, file=sys.stderr)
    if fails:
        return 1
    print(f'test_pc_framework: {n} checks and mutations, all as expected')
    return 0


if __name__ == '__main__':
    sys.exit(main())
