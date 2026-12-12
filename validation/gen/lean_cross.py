#!/usr/bin/env python3
"""Cross-check against Proven-Commons/http (Lean 4, reference only).

Feeds the requests gen.py draws from the RFC grammar, and one-octet
mutants of them, to both the extracted spec (strict and lenient profiles)
and the Lean library's `httphead serve` (head + chunk), one request each.
Compares the decision accept/refuse and, when both accept, the body and the
boundary (octets left over).  Each disagreement is put in one class:

  lean-in-range   Lean accepts what strict refuses but lenient accepts
                  (an RFC-allowed choice), or refuses what lenient
                  accepts but strict refuses: no finding.
  lean-wider      Lean accepts what even the lenient profile refuses.
  lean-narrower   Lean refuses what the strict profile accepts.
  boundary        both accept, different body or leftover octets.
Each class is then triaged by hand into spec-too-narrow, spec-too-wide or
implementation deviation (see validation/README.md).

`httphead` gives `none` both for a refusal and for input that has not fully
arrived, so the spec's MORE counts as a refusal here.

Usage: lean_cross.py ORACLE_EXE HTTPHEAD [--n N] [--seed S]
"""
import os, random, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen  # noqa: E402

def batch(cmd, lines):
    out = subprocess.run(cmd, input=''.join(l + '\n' for l in lines), capture_output=True,
                         text=True, timeout=3600).stdout.split('\n')
    return [l.split('\t') for l in out[:len(lines)]]

def cause(kind, x):
    """The triage of a disagreement, by the features that explain it."""
    head = x.split(b'\r\n\r\n')[0].split(b'\r\n')
    rl = head[0].split(b' ')
    m, t = (rl[0], rl[1]) if len(rl) >= 3 else (b'', b'')
    hosts = [l.partition(b':')[2].strip(b' \t') for l in head[1:] if l.partition(b':')[0].lower() == b'host']
    if kind == 'lean-narrower':
        if m == b'CONNECT':
            port = t.rpartition(b':')[2]
            if t.startswith(b':'): return 'CONNECT target with an empty host (spec too wide, optional: V13)'
            if port.isdigit() and not 0 < int(port) <= 65535: return 'CONNECT port 0 or > 65535 (spec too wide: V2)'
        if any(h.startswith(b':') for h in hosts):
            return 'Host with an empty uri-host and a port (RFC 9112 §3.3 lets a server reject; Allowed permits it since #52): in range'
    if kind == 'lean-wider':
        if (t == b'*' and m != b'OPTIONS') or (m != b'CONNECT' and not t.startswith(b'/') and b'://' not in t and t != b'*'):
            return 'authority-/asterisk-form with another method (implementation deviation: no form/method binding)'
    return 'untriaged'

def main():
    exe, lean = sys.argv[1], sys.argv[2]
    n = int(sys.argv[sys.argv.index('--n') + 1]) if '--n' in sys.argv else 1000
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 7
    rnd = random.Random(seed)
    xs = []
    for _ in range(n):
        kind = rnd.choice(['none', 'cl', 'chunked'])
        x, hlen, _ = gen.gen_request(rnd, kind)
        xs.append(x)
        xs.append(gen.mutate(rnd, x, 0, len(x)))
    st = batch([exe], [f'REQ {x.hex()}' for x in xs])
    le = batch([exe], [f'REQL {x.hex()}' for x in xs])
    lh = batch([lean, 'serve'], [f'head {x.hex()}' for x in xs])
    lc = batch([lean, 'serve'], [f'chunk {x.hex()}' for x in xs])
    classes = {}
    def note(c, x, why):
        c = f'{c}: {cause(c, x)}'
        cur = classes.setdefault(c, [0, None, ''])
        cur[0] += 1
        if cur[1] is None or len(x) < len(cur[1]): cur[1], cur[2] = x, why
    agree = 0
    for x, s, l, h, c in zip(xs, st, le, lh, lc):
        lean_ok = h[0] == 'OK' and h[3] != 'reject' and c[0] == 'OK'
        s_ok, l_ok = s[0] == 'ACCEPT', l[0] == 'ACCEPT'
        if lean_ok and s_ok:
            if bytes.fromhex(c[2]) != bytes.fromhex(s[5]) or bytes.fromhex(c[3]) != bytes.fromhex(s[7]):
                note('boundary', x, f'lean body={bytes.fromhex(c[2])!r} rest={bytes.fromhex(c[3])!r}; '
                     f'strict body={bytes.fromhex(s[5])!r} rest={bytes.fromhex(s[7])!r}')
            else: agree += 1
        elif not lean_ok and not l_ok: agree += 1
        elif lean_ok and not s_ok and l_ok: note('lean-in-range', x, 'Lean accepts, strict refuses, lenient accepts')
        elif not lean_ok and not s_ok and l_ok: agree += 1
        elif lean_ok and not l_ok: note('lean-wider', x, f'Lean accepts; spec lenient: {" ".join(l[:2])}')
        elif not lean_ok and s_ok:
            note('lean-narrower', x, f'Lean: {" ".join(h[:1] + h[3:4])} / {" ".join(c[:1])}; spec strict accepts')
    print(f'{len(xs)} requests (seed {seed}): {agree} agree')
    for k, (cnt, x, why) in sorted(classes.items()):
        print(f'- {k}: {cnt}; shortest witness {x!r} — {why}')

if __name__ == '__main__':
    main()
