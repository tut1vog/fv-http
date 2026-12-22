#!/usr/bin/env python3
"""Checks of the one-kernel build (tools/build-e2e.sh, docs/vst-link.md).

  check-e2e.py --closure        e2e/closure.txt is exactly the fv-http files
                                (theories/, bridge/) that e2e/*.v needs,
                                transitively (the Require lines, read from source)
  check-e2e.py --audit FILE     FILE is the output of `rocq c e2e/Audit.v`: every
                                axiom of the end-to-end theorems is in
                                e2e/axioms.txt, and both theorems were printed
  check-e2e.py --closure --write   rewrite e2e/closure.txt

No e2e/*.v file may contain Admitted, admit, Axiom, Parameter or Conjecture
(checked by both modes), nor the command Abbreviation: these files are compiled
as they stand by Rocq 9.1.1, which does not have it (build-e2e.sh respells it
only in the fv-http files it stages).
"""
import glob
import os
import re
import sys

NGX = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = os.path.dirname(os.path.dirname(NGX))
ROOTS = {'FvHttp': 'theories', 'FvNgxBridge': 'implementations/nginx/bridge'}
HEADER = ('# fv-http sources of the end-to-end theorems\' closure (FvHttp: theories/, '
          'FvNgxBridge: bridge/), staged by tools/build-e2e.sh; tools/check-e2e.py --closure\n')


def strip_comments(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith('(*', i):
            depth += 1; i += 2
        elif s.startswith('*)', i) and depth:
            depth -= 1; i += 2
        else:
            if not depth:
                out.append(s[i])
            i += 1
    return ''.join(out)


def modules():
    m = {}
    for pre, d in ROOTS.items():
        for f in glob.glob(os.path.join(REPO, d, '**', '*.v'), recursive=True):
            rel = os.path.relpath(f, os.path.join(REPO, d))[:-2].replace(os.sep, '.')
            m[(pre, rel)] = os.path.relpath(f, REPO)
    return m


REQ = re.compile(r'(?:From\s+([\w.]+)\s+)?Require\s+((?:Import|Export)\s+)?([^.]*(?:\.[A-Za-z_][\w]*)*)\s*\.(?:\s|$)')


def deps(path, mods):
    s = strip_comments(open(os.path.join(REPO, path) if not os.path.isabs(path) else path).read())
    out = set()
    for mt in REQ.finditer(s):
        pre, names = mt.group(1), mt.group(3).split()
        for n in names:
            for (p, r), f in mods.items():
                if pre:
                    if pre == p and (r == n or r.endswith('.' + n)):
                        out.add(f)
                    elif pre.startswith(p + '.') and (pre[len(p) + 1:] + '.' + n == r):
                        out.add(f)
                elif n == p + '.' + r or (n.startswith(p + '.') and r.endswith(n[len(p) + 1:])):
                    out.add(f)
    return out


def closure():
    mods = modules()
    roots = sorted(glob.glob(os.path.join(NGX, 'e2e', '*.v')))
    seen, todo = set(), []
    for r in roots:
        todo += list(deps(r, mods))
    while todo:
        f = todo.pop()
        if f in seen:
            continue
        seen.add(f)
        todo += list(deps(f, mods))
    return sorted(seen)


def no_admits():
    bad = []
    for f in sorted(glob.glob(os.path.join(NGX, 'e2e', '*.v'))):
        s = strip_comments(open(f).read())
        for w in ('Admitted', 'admit', 'Axiom', 'Parameter', 'Conjecture'):
            if re.search(r'\b%s\b' % w, s):
                bad.append('%s: %s' % (os.path.relpath(f, REPO), w))
        if re.search(r'^\s*((Local|Global)\s+)?Abbreviation\s', s, re.M):
            bad.append('%s: Abbreviation (Rocq 9.1.1 reads it as Notation)' % os.path.relpath(f, REPO))
    return bad


def main(argv):
    errs = no_admits()
    if '--closure' in argv:
        want = closure()
        path = os.path.join(NGX, 'e2e', 'closure.txt')
        if '--write' in argv:
            open(path, 'w').write(HEADER + ''.join(f + '\n' for f in want))
        have = [l.strip() for l in open(path) if l.strip() and not l.startswith('#')]
        for f in sorted(set(want) - set(have)):
            errs.append('closure.txt lacks %s' % f)
        for f in sorted(set(have) - set(want)):
            errs.append('closure.txt has %s, which e2e/*.v does not need' % f)
        if not errs:
            print('e2e closure: %d files, as e2e/*.v needs' % len(want))
    if '--audit' in argv:
        out = open(argv[argv.index('--audit') + 1]).read()
        allowed = {l.split()[0] for l in open(os.path.join(NGX, 'e2e', 'axioms.txt'))
                   if l.strip() and not l.startswith('#')}
        blocks = re.split(r'\n(?=Axioms:|Closed under the global context)', out)
        printed = out.count('Axioms:') + out.count('Closed under the global context')
        # one block per Print Assumptions of e2e/Audit.v (comments stripped)
        audit_src = re.sub(r'\(\*.*?\*\)', '', open(os.path.join(NGX, 'e2e', 'Audit.v')).read(), flags=re.S)
        expected = len(re.findall(r'^\s*Print Assumptions\s', audit_src, re.M))
        if printed != expected:
            errs.append('audit: expected the axioms of %d theorems (e2e/Audit.v), found %d' % (expected, printed))
        names = set(re.findall(r'^([A-Za-z_][\w.\']*)\s*:', out, re.M)) - {'Axioms'}
        for n in sorted(names - allowed):
            errs.append('audit: axiom %s is not in e2e/axioms.txt' % n)
        if not errs:
            print('e2e audit: %d axioms, all in e2e/axioms.txt' % len(names))
    for e in errs:
        print('check-e2e: ' + e, file=sys.stderr)
    return 1 if errs else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
