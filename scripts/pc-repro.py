#!/usr/bin/env python3
"""PC127: the reproducibility manifest of the implementation conformance
method, docs/pc-repro.json.

It records, for the files under --root:

- data: the sha256 of every file the method's tools read
  (docs/pc-evidence.tsv, docs/pc-premises.tsv, docs/pc-compositions.json,
  docs/pc-layers.tsv, docs/pc-cross-build.tsv,
  each descriptor and its source audit tables);
- sources: per implementation, the pinned version, upstream commit and the
  sha256 of fingerprints.tsv (the file that pins each source file's hash;
  scripts/check-pc-source-map.py checks the source tree against it when
  the descriptor's src_env is set);
- outputs: the sha256 of the generated docs/pc-evidence-graph.json,
  docs/pc-report.md and docs/pc-statements.md;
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

PC-F28: three reproduction levels, kept apart (the manifest's "levels"
section says what each records and which command checks it):

  R1  the data, the evidence graph and the report regenerate: checked by
      this script's --check (data, sources and outputs as recorded; two
      hash seeds), part of scripts/pc-accept.sh;
  R2  in the pinned proof environment (flake.lock), the Rocq theorems and
      their axiom audit pass again: checked by scripts/pc-accept.sh
      --with-proofs (dune build, scripts/check-assumptions.sh); this
      script only records the toolchain and Rocq hashes R2 ran on;
  R3  the pinned upstream sources, the extraction (VST/Clight files from
      the C sources) and the whole proof reproduce from scratch: recorded
      (commits, fingerprints.tsv), and the source audit tables are checked
      against a source tree when the descriptor's src_env is set; the
      extraction and the source trees are not provided by the method.

The manifest records hashes; it sets no evidence level.

usage: pc-repro.py [--root DIR] [--src DIR] [--check]
"""
import argparse, hashlib, json, os, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pcimpl  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest() if os.path.exists(p) else None


OPTIONAL = ('docs/pc-layers.tsv', 'docs/pc-cross-build.tsv')  # as scripts/pc-report.py reads them


def manifest(root, src):
    impls = pcimpl.load_impls(root)
    rel = lambda p: os.path.relpath(p, root)  # noqa: E731
    data = {}
    for f in ('docs/pc-evidence.tsv', 'docs/pc-premises.tsv', 'docs/pc-compositions.json',
              'docs/pc-layers.tsv', 'docs/pc-cross-build.tsv'):
        if f in OPTIONAL and not os.path.exists(os.path.join(root, f)):
            continue
        data[f] = sha(os.path.join(root, f))
    sources = {}
    for i, d in sorted(impls.items()):
        data[d['_path']] = sha(os.path.join(root, d['_path']))
        sa = os.path.join(root, d['source_audit']['dir'])
        for f in ('source-map.tsv', 'istep-basis.tsv', 'fingerprints.tsv'):
            data[rel(os.path.join(sa, f))] = sha(os.path.join(sa, f))
        sources[i] = {'version': d['version'], 'commit': d['upstream']['commit'],
                      'fingerprints': sha(os.path.join(sa, 'fingerprints.tsv'))}
    outputs = {f: sha(os.path.join(root, f)) for f in ('docs/pc-evidence-graph.json', 'docs/pc-report.md', 'docs/pc-statements.md')}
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
    levels = {
        'R1': {'what': 'data, evidence graph and report regenerate byte for byte',
               'records': ['data', 'sources', 'outputs'], 'check': 'scripts/pc-repro.py --check (in scripts/pc-accept.sh)',
               'status': 'checked'},
        'R2': {'what': 'Rocq theorems and their Print Assumptions audit pass in the pinned proof environment',
               'records': ['toolchain', 'rocq'], 'check': 'scripts/pc-accept.sh --with-proofs (CI: build, check-assumptions)',
               'status': 'checked by the proof build, not by this script'},
        'R3': {'what': 'pinned upstream sources, extraction and the whole proof reproduce from scratch',
               'records': ['sources'],
               'check': 'scripts/check-pc-source-map.py with each descriptor src_env set (hashes and lines only)',
               'status': 'recorded, not provided: source trees and the extraction run are outside the method'}}
    return {'format': 'pc-repro/2', 'levels': levels, 'data': data, 'sources': sources, 'outputs': outputs,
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
            f'sys.stdout.write(r.report({root!r}, {src!r}))\n'
            'sys.stdout.write("\\0")\n'
            f'sys.stdout.write(r.statements({root!r}, {src!r}))\n')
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
        if old.get('levels') != m['levels']:
            errs.append('levels: the manifest\'s reproduction levels differ from the script\'s')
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
    sfile = open(os.path.join(a.root, 'docs', 'pc-statements.md')).read()
    for seed in (0, 4242):
        g, r, st = regenerate(a.root, src, seed)
        if st != sfile:
            errs.append(f'the statements generated with PYTHONHASHSEED={seed} differ from docs/pc-statements.md')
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
    print(f'pc-repro: R1 checked: {len(m["data"])} data files, {len(m["sources"])} pinned sources and 3 outputs as recorded, '
          'graph and report reproduced under two hash seeds; R2: toolchain and Rocq hashes recorded, '
          're-run by scripts/pc-accept.sh --with-proofs; R3: recorded only')
    return 0


if __name__ == '__main__':
    sys.exit(main())
