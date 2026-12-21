#!/usr/bin/env python3
"""PC117: the evidence dependency graph of docs/pc-evidence.tsv.

Nodes are rows (id, kind, status, impl, scope); edges are of two types,
kept apart as in scripts/check-pc-evidence.py:

  deps        logical dependency (the theorems and premises a row is
              derived from);
  trust       source trust (what makes the objects of those theorems the
              real program);
  discharges  a composed row removes an 'alone' row (PC116).

For every claim the graph records:

  logical  the rows reached from the claim by deps edges only;
  trust    the rows reached through at least one trust edge (the source
           trust the claim rests on, with what those rows rest on);
  by_kind  the rows reached by deps or trust, grouped by kind.

The graph is written to docs/pc-evidence-graph.json; --check fails when
that file is not what the list gives now; --dot prints Graphviz.

usage: pc-evidence-graph.py [--root DIR] [--check | --dot]
"""
import argparse, json, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pcimpl  # noqa: E402


def graph(ev):
    nodes = [{'id': i, 'kind': d['kind'], 'status': d['status'], 'impl': d['impl'], 'scope': d['scope']}
             for i, d in ev.items()]
    edges = []
    for i, d in ev.items():
        for t in ('deps', 'trust', 'discharges'):
            for y in pcimpl.lst(d.get(t, '-')):
                edges.append({'from': i, 'to': y, 'type': t})
    claims = {}
    for i, d in ev.items():
        if d['kind'] != 'claim':
            continue
        logical = pcimpl.closure(ev, i, ('deps',))
        allr = pcimpl.closure(ev, i, ('deps', 'trust'))
        trust = set()
        for x in {i} | allr:
            for y in pcimpl.lst(ev[x]['trust']) if x in ev else []:
                trust |= {y} | pcimpl.closure(ev, y, ('deps', 'trust'))
        by_kind = {}
        for x in sorted(allr):
            if x in ev:
                by_kind.setdefault(ev[x]['kind'], []).append(x)
        claims[i] = {'status': d['status'], 'logical': sorted(logical), 'trust': sorted(trust), 'by_kind': by_kind}
    return {'format': 'pc-evidence-graph/1', 'nodes': nodes, 'edges': edges, 'claims': claims}


def render(g):
    return json.dumps(g, indent=1, sort_keys=True, ensure_ascii=False) + '\n'


def dot(g):
    out = ['digraph pc_evidence {', '  rankdir=LR;']
    shape = {'machine': 'box', 'review': 'ellipse', 'difftest': 'diamond', 'assumption': 'hexagon',
             'open': 'octagon', 'claim': 'doubleoctagon'}
    for n in g['nodes']:
        out.append(f'  "{n["id"]}" [shape={shape.get(n["kind"], "plain")}];')
    style = {'deps': 'solid', 'trust': 'dashed', 'discharges': 'dotted'}
    for e in g['edges']:
        out.append(f'  "{e["from"]}" -> "{e["to"]}" [style={style[e["type"]]}];')
    out.append('}')
    return '\n'.join(out) + '\n'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--dot', action='store_true')
    a = ap.parse_args()
    g = graph(pcimpl.load_evidence(a.root))
    if a.dot:
        sys.stdout.write(dot(g))
        return 0
    path = os.path.join(a.root, 'docs', 'pc-evidence-graph.json')
    txt = render(g)
    if a.check:
        if not os.path.exists(path) or open(path).read() != txt:
            print('error: docs/pc-evidence-graph.json is out of date (run scripts/pc-evidence-graph.py)', file=sys.stderr)
            return 1
        print(f'pc-evidence-graph: {len(g["nodes"])} rows, {len(g["edges"])} edges, up to date')
        return 0
    open(path, 'w').write(txt)
    print(f'pc-evidence-graph: wrote {len(g["nodes"])} rows, {len(g["edges"])} edges')
    return 0


if __name__ == '__main__':
    sys.exit(main())
