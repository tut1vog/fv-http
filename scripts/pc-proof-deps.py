#!/usr/bin/env python3
"""PC-F27: check the deps of the machine rows of docs/pc-evidence.tsv
against the proofs.

The deps column is written by hand.  This script reads the proof text of
every theorem a machine row names (audit 'closed', the repository's own
theories) and follows, transitively, the names of other theorems and
lemmas the proofs cite, through the files of the modules involved and the
modules they Require.  Then, for each such row:

  forward   every machine row in its deps has a theorem among the names
            reached: a registered dependency is used by the proof;
  backward  every theorem reached that a machine row names belongs to a
            row in its deps closure (or to itself): a dependency the proof
            uses is registered.

So the dependency graph is still a registration checked against the
proofs, not a dependency graph extracted from Rocq's proof terms:

- names are matched as short identifiers, so two lemmas with the same
  short name in the files read are not told apart (the over-approximation
  can only add uses, which the backward direction then asks to register);
- tactics that find lemmas themselves (auto with hints, eauto using a
  database, rewrite strategies by name of a hint database) are not
  followed;
- VST and Clight rows (audits other than 'closed') are not read: their
  deps are machine rows of the same unit or none.

The reverse question, which Rocq constants a proof term really contains,
is answered by Print Assumptions only for axioms.  A complete extraction
would read the compiled proof terms (for instance with a plugin that
prints the constants of a term); the project does not do it.

usage: pc-proof-deps.py [--root DIR] [--src DIR]
"""
import argparse, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pcimpl  # noqa: E402

THM = re.compile(r"^\s*(?:Theorem|Lemma|Corollary|Fact|Remark|Proposition)\s+([\w']+)\b(.*?)\b(?:Qed|Defined)\.",
                 re.S | re.M)
REQ = re.compile(r'Require\s+(?:Import\s+|Export\s+)?([\w\s.]+?)\.\s*$', re.M)


def proof_index(src, ev):
    files = set()
    for d in ev.values():
        if d['kind'] == 'machine' and d['audit'] == 'closed':
            for r in pcimpl.lst(d['ref']):
                files |= set(pcimpl.rocq_sources(src, r.split('.')[0]))
    more = set()
    for f in files:
        for m in REQ.findall(pcimpl.read_text(f)):
            for mod in m.split():
                more |= set(pcimpl.rocq_sources(src, mod.split('.')[-1]))
    files |= more
    body = {}
    for f in sorted(files):
        for m in THM.finditer(pcimpl.read_text(f)):
            body[m.group(1)] = body.get(m.group(1), '') + ' ' + m.group(2)
    return body


def check(root, src=None, tsv=None):
    src = src or root
    ev = pcimpl.load_evidence(root, tsv)
    body = proof_index(src, ev)
    names = set(body)
    toks = {n: set(re.findall(r"\b[A-Za-z_][\w']*\b", b)) & names for n, b in body.items()}
    memo = {}

    def reach(n):
        if n in memo:
            return memo[n]
        seen, todo = {n}, [n]
        while todo:
            x = todo.pop()
            for y in toks.get(x, ()):
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        memo[n] = seen
        return seen

    owner = {}
    for i, d in ev.items():
        if d['kind'] == 'machine':
            for r in pcimpl.lst(d['ref']):
                owner.setdefault(r.split('.', 1)[1], set()).add(i)
    errs, n_rows = [], 0
    for i, d in ev.items():
        if d['kind'] != 'machine' or d['audit'] != 'closed':
            continue
        n_rows += 1
        own = [r.split('.', 1)[1] for r in pcimpl.lst(d['ref'])]
        missing = [x for x in own if x not in body]
        if missing:
            errs.append(f'{i}: no proof found for {" ".join(missing)}')
        used = set()
        for x in own:
            used |= reach(x) - {x}
        for x in pcimpl.lst(d['deps']):
            if x not in ev or ev[x]['kind'] != 'machine' or ev[x]['audit'] != 'closed':
                continue
            if not {r.split('.', 1)[1] for r in pcimpl.lst(ev[x]['ref'])} & (used | set(own)):
                errs.append(f'{i}: deps names {x}, whose theorems no proof of {i} uses')
        cl = pcimpl.closure_from(ev, [i], ('deps',)) | {i}
        for t in sorted(used):
            os_ = owner.get(t, set())
            if os_ and not os_ & cl:
                errs.append(f'{i}: a proof uses {t} ({" ".join(sorted(os_))}), which is not in its deps closure')
    return errs, n_rows, len(body)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--src')
    a = ap.parse_args()
    errs, n, m = check(a.root, a.src)
    for e in errs:
        print('error: ' + e, file=sys.stderr)
    if errs:
        return 1
    print(f'pc-proof-deps: {n} machine rows (audit closed) match the {m} proofs read, both ways')
    return 0


if __name__ == '__main__':
    sys.exit(main())
