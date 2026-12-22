#!/usr/bin/env python3
"""PC125: take a synthetic component through the method's generic tools.

examples/pc-synthetic holds a component that is not an HTTP
implementation: a relay (implementations/relay/src/relay.c, modelled by
theories/PCSynth.v), with its own descriptor, evidence list, premise
registry, source audit tables, dependency graph and report.  This test
runs the same scripts the repository uses for nginx and HAProxy on it,
with --root examples/pc-synthetic and --src . (the Rocq sources and the
Print Assumptions list stay in the repository), and checks:

1. every tool passes on it, and the generated graph and report are up to
   date (an independent report, docs/pc-report.md of the fixture, that
   names no HTTP implementation);
2. no generic tool names the component: adding it needed no change to a
   checker (the changes PC125 led to are listed in docs/pc-method.md);
3. the tools reject a missing piece of evidence and a wrong discharge:
   a row the claim needs deleted, the claim's witness removed, the
   claim promoted to proved, the premise registry losing the
   environment, a discharge by a one-implementation row, a composition
   with an unknown part, a descriptor without required tags, a source
   row whose function is not at its line.

usage: test_pc_synthetic.py
"""
import copy, csv, importlib.util, json, os, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIX = os.path.join(ROOT, 'examples', 'pc-synthetic')
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import pcimpl  # noqa: E402

GENERIC = ['pcimpl.py', 'check-pc-evidence.py', 'check-pc-impl.py', 'check-pc-source-map.py', 'pc-evidence-graph.py',
           'pc-report.py', 'pc-repro.py', 'pc-proof-deps.py']


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, os.path.join(ROOT, 'scripts', file))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


cpe = load('cpe', 'check-pc-evidence.py')
cpi = load('cpi', 'check-pc-impl.py')
csm = load('csm', 'check-pc-source-map.py')


def tools(root):
    """Every error the generic tools give on a component tree."""
    errs = []
    errs += cpe.check(root, os.path.join(root, 'docs', 'pc-evidence.tsv'), ROOT)[0]
    errs += cpi.check(root, src=ROOT)
    impls = csm.load_impls(root)
    for i, cfg in impls.items():
        errs += csm.check(root, os.path.join(root, 'implementations', i, 'pc-source'), i, cfg, ROOT)[0]
    return errs


def main():
    fails, n = [], 0
    env = dict(os.environ, PC_SYNTH_SRC=os.path.join(FIX, 'implementations', 'relay', 'src'))
    py = sys.executable
    for args in (['check-pc-evidence.py', '--root', FIX, '--src', ROOT],
                 ['check-pc-impl.py', '--root', FIX, '--src', ROOT],
                 ['check-pc-source-map.py', '--root', FIX, '--src', ROOT, '--impl', 'relay'],
                 ['pc-evidence-graph.py', '--root', FIX, '--check'],
                 ['pc-report.py', '--root', FIX, '--src', ROOT, '--check']):
        n += 1
        r = subprocess.run([py, os.path.join(ROOT, 'scripts', args[0])] + args[1:], env=env,
                           capture_output=True, text=True)
        if r.returncode != 0:
            fails.append(f'{args[0]} fails on the synthetic component: {r.stderr.strip()[:300]}')
    n += 1
    rep = open(os.path.join(FIX, 'docs', 'pc-report.md')).read()
    if 'synthetic relay 0.1.0' not in rep or 'S10' not in rep or 'nginx' in rep.lower() or 'haproxy' in rep.lower():
        fails.append('the synthetic report is not an independent report of the relay')
    for f in GENERIC:
        n += 1
        txt = open(os.path.join(ROOT, 'scripts', f)).read().lower()
        for w in ('relay', 'pcsynth', 'pc-synthetic', 's10'):
            if w in txt:
                fails.append(f'scripts/{f} names the synthetic component ({w})')

    def mutate(why, edit):
        nonlocal n
        n += 1
        with tempfile.TemporaryDirectory() as t:
            root = os.path.join(t, 'fix')
            shutil.copytree(FIX, root)
            edit(root)
            if not tools(root):
                fails.append(f'{why} passes')

    def ev_edit(f):
        def g(root):
            p = os.path.join(root, 'docs', 'pc-evidence.tsv')
            rows = list(csv.reader(open(p, newline=''), delimiter='\t'))
            rows = f(rows[0], rows[1:])
            with open(p, 'w') as o:
                for r in rows:
                    o.write('\t'.join(r) + '\n')
        return g

    def setc(i, c, v):
        def f(head, rows):
            k = head.index(c)
            for r in rows:
                if r[0] == i:
                    r[k] = v
            return [head] + rows
        return f

    def json_edit(path, f):
        def g(root):
            p = os.path.join(root, path)
            d = json.load(open(p))
            f(d)
            open(p, 'w').write(json.dumps(d))
        return g

    mutate('deleting S6 (input domain)', ev_edit(lambda h, rows: [h] + [r for r in rows if r[0] != 'S6']))
    mutate('S10 without S5m and S9', ev_edit(setc('S10', 'deps', 'S1 S2 S3 S4 S6 S7')))
    mutate('S10 without its witness', ev_edit(setc('S10', 'witnesses', '-')))
    mutate('S10 promoted to proved', ev_edit(setc('S10', 'status', 'proved')))
    mutate('S9 as a witness the claim rests on', ev_edit(setc('S10', 'witnesses', 'S9w S9')))
    mutate('a discharge by a one-implementation row',
           ev_edit(lambda h, rows: setc('S9', 'discharges', 'S6')(h, setc('S6', 'scope', 'alone')(h, rows)[1:])))

    def drop_env(root):
        p = os.path.join(root, 'docs', 'pc-premises.tsv')
        ls = [l for l in open(p) if 'stmt:SEnv\tpremise' not in l]
        open(p, 'w').write(''.join(ls))
    mutate('the premise registry without SEnv', drop_env)
    mutate('a composition with an unknown part', json_edit('docs/pc-compositions.json', lambda d: d['compositions'].append(
        {'id': 'relay+x', 'parts': ['relay', 'x'], 'claim': 'S10', 'profile': 'PCSynth.RStep',
         'theorem': 'PCSynth.synth_conforms', 'witness': 'PCSynth.synth_witness', 'discharging_rows': []})))
    mutate('a descriptor without required tags', json_edit('implementations/relay/pc-source/impl.json',
                                                           lambda d: d['evidence'].__setitem__('required_tags', [])))

    def bad_line(root):
        p = os.path.join(root, 'implementations', 'relay', 'pc-source', 'source-map.tsv')
        txt = open(p).read()
        open(p, 'w').write(txt.replace('relay.c\t36\trelay_move', 'relay.c\t37\trelay_move'))
    n += 1
    with tempfile.TemporaryDirectory() as t:
        root = os.path.join(t, 'fix')
        shutil.copytree(FIX, root)
        bad_line(root)
        old = os.environ.get('PC_SYNTH_SRC')
        os.environ['PC_SYNTH_SRC'] = os.path.join(root, 'implementations', 'relay', 'src')
        try:
            if not tools(root):
                fails.append('a source row off its function passes')
        finally:
            if old is None:
                os.environ.pop('PC_SYNTH_SRC')
            else:
                os.environ['PC_SYNTH_SRC'] = old
    # PC127: the manifest and the generated files notice a changed input.
    for why, f in [('a changed evidence list', 'docs/pc-evidence.tsv'), ('a changed descriptor',
                                                                         'implementations/relay/pc-source/impl.json')]:
        n += 1
        with tempfile.TemporaryDirectory() as t:
            root = os.path.join(t, 'fix')
            shutil.copytree(FIX, root)
            with open(os.path.join(root, f), 'a') as o:
                o.write('\n' if f.endswith('.json') else '')
            if f.endswith('.tsv'):
                p = os.path.join(root, f)
                txt = open(p).read()
                open(p, 'w').write(txt.replace('every byte received is below 256', 'every byte received is below 255'))
            r = subprocess.run([py, os.path.join(ROOT, 'scripts', 'pc-repro.py'), '--root', root, '--src', ROOT, '--check'],
                               capture_output=True, text=True)
            if r.returncode == 0:
                fails.append(f'pc-repro --check passes with {why}')
    for f in fails:
        print('error: ' + f, file=sys.stderr)
    if fails:
        return 1
    print(f'test_pc_synthetic: {n} checks and mutations, all as expected')
    return 0


if __name__ == '__main__':
    sys.exit(main())
