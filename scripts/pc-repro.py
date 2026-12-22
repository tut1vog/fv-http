#!/usr/bin/env python3
"""PC127: the reproducibility manifest of the implementation conformance
method, docs/pc-repro.json.

It records, for the files under --root:

- data: the sha256 of every file the method's tools read
  (docs/pc-evidence.tsv, docs/pc-premises.tsv, docs/pc-compositions.json,
  each descriptor and its source audit tables);
- sources: per implementation, the pinned version, upstream commit and the
  sha256 of fingerprints.tsv (the file that pins each source file's hash;
  scripts/check-pc-source-map.py checks the source tree against it when
  the descriptor's src_env is set);
- outputs: the sha256 of the generated docs/pc-evidence-graph.json and
  docs/pc-report.md;
- toolchain: the nixpkgs revision and narHash of flake.lock, and the
  sha256 of flake.nix and dune-project (the proof environment the
  machine rows are checked in);
- rocq: the sha256 of every Rocq file that states a theorem a machine
  row names, under --src.

--check recomputes and compares.  data, sources and outputs must match;
a difference in toolchain or rocq is reported as a note, not an error:
those files belong to the whole repository, the proofs are rechecked by
the build and by scripts/check-assumptions.sh, and the manifest only says
which ones the last regeneration saw.  --check also generates the graph
and the report twice, under two different PYTHONHASHSEED values, and
requires both to be byte-identical to the committed files (the
generation does not depend on hash order or on the run).

The manifest records hashes; it sets no evidence level.

usage: pc-repro.py [--root DIR] [--src DIR] [--check]
"""
import argparse, hashlib, json, os, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pcimpl  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else None


def manifest(root, src):
    impls = pcimpl.load_impls(root)
    rel = lambda p: os.path.relpath(p, root)  # noqa: E731
    data = {}
    for f in ('docs/pc-evidence.tsv', 'docs/pc-premises.tsv', 'docs/pc-compositions.json'):
        data[f] = sha(os.path.join(root, f))
    sources = {}
    for i, d in sorted(impls.items()):
        data[d['_path']] = sha(os.path.join(root, d['_path']))
        sa = os.path.join(root, d['source_audit']['dir'])
        for f in ('source-map.tsv', 'istep-basis.tsv', 'fingerprints.tsv'):
            data[rel(os.path.join(sa, f))] = sha(os.path.join(sa, f))
        sources[i] = {'version': d['version'], 'commit': d['upstream']['commit'],
                      'fingerprints': sha(os.path.join(sa, 'fingerprints.tsv'))}
    outputs = {f: sha(os.path.join(root, f)) for f in ('docs/pc-evidence-graph.json', 'docs/pc-report.md')}
    lock = os.path.join(src, 'flake.lock')
    tool = {'flake.nix': sha(os.path.join(src, 'flake.nix')), 'dune-project': sha(os.path.join(src, 'dune-project'))}
    if os.path.exists(lock):
        n = json.load(open(lock)).get('nodes', {})
        for k, v in sorted(n.items()):
            if 'locked' in v:
                tool[f'flake.lock:{k}'] = {'rev': v['locked'].get('rev'), 'narHash': v['locked'].get('narHash')}
    rocq = {}
    ev = pcimpl.load_evidence(root)
    for d in ev.values():
        if d['kind'] != 'machine':
            continue
        for ref in pcimpl.lst(d['ref']):
            t = pcimpl.rocq_theorem(src, ref)
            if t is not None:
                rocq[os.path.relpath(t[0], src)] = sha(t[0])
    return {'format': 'pc-repro/1', 'data': data, 'sources': sources, 'outputs': outputs,
            'toolchain': tool, 'rocq': dict(sorted(rocq.items()))}


def render(m):
    return json.dumps(m, indent=1, sort_keys=True) + '\n'


def regenerate(root, src, seed):
    """The graph and the report as a fresh process with this hash seed gives them."""
    env = dict(os.environ, PYTHONHASHSEED=str(seed))
    code = ('import importlib.util, sys\n'
            'def load(n, f):\n'
            '    s = importlib.util.spec_from_file_location(n, f); m = importlib.util.module_from_spec(s)\n'
            '    s.loader.exec_module(m); return m\n'
            f'g = load("g", {os.path.join(HERE, "pc-evidence-graph.py")!r})\n'
            f'r = load("r", {os.path.join(HERE, "pc-report.py")!r})\n'
            f'sys.path.insert(0, {HERE!r}); import pcimpl\n'
            f'sys.stdout.write(g.render(g.graph(pcimpl.load_evidence({root!r}))))\n'
            'sys.stdout.write("\\0")\n'
            f'sys.stdout.write(r.report({root!r}, {src!r}))\n')
    out = subprocess.run([sys.executable, '-c', code], env=env, capture_output=True, text=True, check=True).stdout
    return out.split('\0')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(HERE))
    ap.add_argument('--src')
    ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    src = a.src or a.root
    path = os.path.join(a.root, 'docs', 'pc-repro.json')
    m = manifest(a.root, src)
    if not a.check:
        open(path, 'w').write(render(m))
        print(f'pc-repro: wrote docs/pc-repro.json ({len(m["data"])} data files, {len(m["rocq"])} Rocq files)')
        return 0
    errs, notes = [], []
    if not os.path.exists(path):
        errs.append('docs/pc-repro.json missing (run scripts/pc-repro.py)')
    else:
        old = json.load(open(path))
        for sec in ('data', 'sources', 'outputs'):
            for k in sorted(set(old.get(sec, {})) | set(m[sec])):
                if old.get(sec, {}).get(k) != m[sec].get(k):
                    errs.append(f'{sec} {k}: the manifest records {old.get(sec, {}).get(k)}, the tree has {m[sec].get(k)}')
        for sec in ('toolchain', 'rocq'):
            diff = [k for k in sorted(set(old.get(sec, {})) | set(m[sec])) if old.get(sec, {}).get(k) != m[sec].get(k)]
            if diff:
                notes.append(f'{sec}: {len(diff)} changed since the manifest ({", ".join(diff[:5])}'
                             + (', ...' if len(diff) > 5 else '') + ')')
    gfile = open(os.path.join(a.root, 'docs', 'pc-evidence-graph.json')).read()
    rfile = open(os.path.join(a.root, 'docs', 'pc-report.md')).read()
    for seed in (0, 4242):
        g, r = regenerate(a.root, src, seed)
        if g != gfile:
            errs.append(f'the graph generated with PYTHONHASHSEED={seed} differs from docs/pc-evidence-graph.json')
        if r != rfile:
            errs.append(f'the report generated with PYTHONHASHSEED={seed} differs from docs/pc-report.md')
    for e in errs:
        print('error: ' + e, file=sys.stderr)
    for x in notes:
        print('note: ' + x)
    if errs:
        return 1
    print(f'pc-repro: {len(m["data"])} data files, {len(m["sources"])} pinned sources and 2 outputs as recorded; '
          'graph and report reproduced under two hash seeds')
    return 0


if __name__ == '__main__':
    sys.exit(main())
