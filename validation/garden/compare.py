#!/usr/bin/env python3
"""Compare the current spec with the HTTP Garden measurements in data/.

For every archived payload (data/payloads-7.json) and every minimised fuzz
finding (data/fuzz-7srv.json) this runs the extracted spec over the bytes
(garden_spec.exe: strict, lenient and the 4096 framing profiles) and compares
each real server's request stream with the spec's.

Per (payload, server) the verdict is one of
  strict      the server's requests equal the strict profile's
  profile     they equal some other profile's (a choice the RFC leaves open)
  closes      they are a proper prefix of some profile's and the server sent no
              error: it closed the connection early, which RFC 9112 §9.6 allows
  stricter    they are a proper prefix of some profile's and the server then
              answered an error: the server refused a message the spec accepts
  wider       some profile's requests are a proper prefix of the server's:
              the server accepted a message no profile accepts
  other       the requests differ in content (framing or field parsing)
Usage: compare.py [--exe PATH] [--markdown OUT] [--json OUT]
"""
import argparse, ast, json, os, subprocess, sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
REAL = ['nginx', 'go_stdlib', 'node_stdlib', 'hyper', 'gunicorn']


def garden_req(e):
    """'REQ GET /1 v1.1 body=b\\'..\\'' -> (method, target, ver, body) bytes."""
    head, body = e[4:].split(' body=', 1)
    mt, ver = head.rsplit(' v', 1)
    m, _, t = mt.partition(' ')
    enc = lambda s: s.encode('utf-8', 'surrogateescape')
    return (enc(m), enc(t), ver.strip(), ast.literal_eval(body))


def garden_stream(st):
    reqs = [garden_req(e) for e in st if e.startswith('REQ ')]
    resp = [e.split()[1] for e in st if e.startswith('RESP')]
    return tuple(reqs), (resp[0] if resp else None)


def spec_stream(s):
    reqs, end = s.split('|')
    out = []
    for r in filter(None, reqs.split(';')):
        m, t, v, b = r.split(',')
        out.append((bytes.fromhex(m), bytes.fromhex(t), v, bytes.fromhex(b)))
    return tuple(out), end


def run_spec(exe, hexes):
    p = subprocess.run([exe], input='\n'.join(hexes) + '\n', capture_output=True, text=True, check=True)
    res = []
    for line in p.stdout.splitlines():
        f = line.split('\t')
        d = {'strict': spec_stream(f[1]), 'lenient': spec_stream(f[3]), 'profiles': []}
        for i in range(4, len(f), 2):
            d['profiles'].append(([int(x) for x in f[i].split(',')], spec_stream(f[i + 1])))
        res.append(d)
    assert len(res) == len(hexes)
    return res


# Hand triage of each disagreement, keyed by (case, server); '*' matches any
# server.  Every label names who departs from the RFC and the clause.
TRIAGE = {
    ('payload:http10-close', 'node_stdlib'): 'impl: refuses the whole connection because bytes follow a closing request (llhttp "data after Connection: close"); RFC 9112 §9.6 only says the server stops reading after the response',
    ('payload:connection-close', 'node_stdlib'): 'impl: same as http10-close',
    ('payload:version-1.2', '*'): 'impl: RFC 9110 §2.5 SHOULD process HTTP/1.2 as 1.1',
    ('fuzz:7', '*'): 'impl: HTTP/1.2 refused (RFC 9110 §2.5 SHOULD)',
    ('fuzz:8', '*'): 'impl: HTTP/1.2 refused (RFC 9110 §2.5 SHOULD)',
    ('payload:method-weird', '*'): 'impl: G!T is a token (RFC 9110 §9.1); 501 would be the RFC answer for an unknown method, not 400',
    ('payload:target-obs-text', '*'): 'impl: 0xFF is not allowed in request-target (RFC 9112 §3.2); 400 is a SHOULD (RFC 9112 §3), so accepting is a tolerated deviation the spec does not model',
    ('payload:no-host-11', '*'): 'impl: RFC 9112 §3.2 MUST answer 400 to an HTTP/1.1 request without Host',
    ('payload:two-hosts', '*'): 'impl: RFC 9112 §3.2 MUST answer 400 to more than one Host',
    ('payload:no-colon', 'nginx'): 'impl: a line without a colon is not a field-line (RFC 9112 §5); nginx ignores it (ignore_invalid_headers)',
    ('payload:te-identity', 'gunicorn'): 'impl: identity is not a transfer coding any more (RFC 9112 §7); MUST answer 501',
    ('payload:te-empty-elems', '*'): 'impl: RFC 9110 §5.6.1.2 MUST accept empty list elements, so ",chunked" is chunked',
    ('payload:te-cl', '*'): 'impl: RFC 9112 §6.1 MUST close the connection after a request with both TE and CL; the server read a second request',
    ('payload:cl-te', '*'): 'impl: same as te-cl',
    ('payload:te-http10', 'go_stdlib'): 'impl: RFC 9112 §6.1 MUST treat TE in HTTP/1.0 as faulty framing; Go ignores TE and reads the chunks as the next request',
    ('payload:chunk-size-sp', '*'): 'impl: "3 " is not chunk-size [chunk-ext] (RFC 9112 §7.1); no profile allows it',
    ('payload:chunk-ext-bws', '*'): 'impl: BWS around ";" and "=" is in the chunk-ext grammar (RFC 9112 §7.1.1) and MUST be parsed (RFC 9110 §5.6.3)',
    ('payload:chunk-ext-bare-lf', 'gunicorn'): 'impl: bare LF inside a chunk extension is not allowed anywhere in RFC 9112',
    ('payload:chunk-ext-no-name', '*'): 'impl: "3;" has no ext-name (RFC 9112 §7.1.1)',
    ('payload:chunk-trailer-cl', '*'): 'allowed: a Content-Length trailer may be discarded (RFC 9110 §6.5.1); refusing it is a server choice the spec does not model',
    ('fuzz:0', 'hyper'): 'impl: target "1" is none of the four forms (RFC 9112 §3.2); old spec accepted it too, current spec rejects',
    ('fuzz:1', 'hyper'): 'impl: same as fuzz:0',
    ('fuzz:17', 'hyper'): 'impl: target "1" (RFC 9112 §3.2)',
    ('fuzz:23', 'hyper'): 'impl: target "1" (RFC 9112 §3.2)',
    ('fuzz:3', 'hyper'): 'impl: accepts target "2" and "1" (RFC 9112 §3.2)',
    ('fuzz:4', 'hyper'): 'impl: same as fuzz:3',
    ('fuzz:3', '*'): 'impl: method "T" is a token (RFC 9110 §9.1); llhttp and gunicorn refuse unknown or short methods',
    ('fuzz:4', '*'): 'impl: same as fuzz:3',
    ('fuzz:11', '*'): 'impl: "3 " chunk-size (RFC 9112 §7.1), together with bare LF lines',
    ('fuzz:12', '*'): 'impl: same as fuzz:11',
    ('fuzz:15', '*'): 'impl: method "a" is a token (RFC 9110 §9.1, methods are case-sensitive but any token is allowed)',
    ('fuzz:21', '*'): 'impl: "3 ;" has no ext-name (RFC 9112 §7.1.1)',
    ('fuzz:22', '*'): 'impl: same as fuzz:21',
    ('fuzz:24', 'gunicorn'): 'impl: Host 0xAE is not uri-host (RFC 9112 §3.2 MUST 400)',
    ('fuzz:24', '*'): 'impl: HTTP/1.2 refused (RFC 9110 §2.5 SHOULD)',
    ('fuzz:25', '*'): 'impl: "3 ;a" is valid (BWS, RFC 9112 §7.1.1); gunicorn also refuses method T',
    ('fuzz:26', '*'): 'impl: Host 0xA9 is not uri-host (RFC 9112 §3.2 MUST 400)',
}


def triage(case, server):
    return TRIAGE.get((case, server)) or TRIAGE.get((case, '*')) or 'UNTRIAGED'


def verdict(srv, spec):
    reqs, resp = srv
    if reqs == spec['strict'][0]:
        return 'strict'
    alts = [s[0] for _, s in spec['profiles']] + [spec['lenient'][0]]
    if reqs in alts:
        return 'profile'
    if any(len(a) > len(reqs) and a[:len(reqs)] == reqs for a in alts + [spec['strict'][0]]):
        return 'stricter' if resp else 'closes'
    if any(len(a) < len(reqs) and reqs[:len(a)] == a for a in alts + [spec['strict'][0]]):
        return 'wider'
    return 'other'


def fmt(reqs):
    return ' ; '.join('%s %s %s body=%r' % (m.decode('latin-1'), t.decode('latin-1'), v, b) for m, t, v, b in reqs) or '(none)'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--exe', default=os.path.join(HERE, '../../_build/default/validation/garden/garden_spec.exe'))
    ap.add_argument('--markdown')
    ap.add_argument('--json')
    a = ap.parse_args()
    pay = json.load(open(os.path.join(HERE, 'data/payloads-7.json')))
    fz = json.load(open(os.path.join(HERE, 'data/fuzz-7srv.json')))
    cases = [('payload:' + p['name'], p['data_hex'], p['streams']) for p in pay]
    cases += [('fuzz:%d' % i, f['minimized_hex'], f['streams']) for i, f in enumerate(fz['findings'])]
    specs = run_spec(a.exe, [c[1] for c in cases])

    tally = defaultdict(Counter)
    rows = []
    changed = []
    for (name, hx, st), spec in zip(cases, specs):
        old = garden_stream(st['fvh_strict'])[0]
        if old != spec['strict'][0]:
            changed.append((name, fmt(old), fmt(spec['strict'][0])))
        for s in REAL:
            if s not in st:
                continue
            srv = garden_stream(st[s])
            v = verdict(srv, spec)
            tally[name.split(':')[0]][v] += 1
            tally[s][v] += 1
            if v not in ('strict', 'profile', 'closes'):
                rows.append({'case': name, 'hex': hx, 'server': s, 'verdict': v,
                             'server_reqs': fmt(srv[0]), 'server_resp': srv[1],
                             'strict': fmt(spec['strict'][0]), 'strict_end': spec['strict'][1],
                             'lenient': fmt(spec['lenient'][0]), 'lenient_end': spec['lenient'][1],
                             'triage': triage(name, s)})
    out = ['# HTTP Garden measurements vs current spec', '',
           '%d payloads + %d minimised fuzz findings, %d real servers; spec from this tree, '
           'servers as recorded in data/versions.json.' % (len(pay), len(fz['findings']), len(REAL)), '',
           '| | strict | profile | closes | stricter | wider | other |', '|---|---|---|---|---|---|---|']
    for k in ['payload', 'fuzz'] + REAL:
        c = tally[k]
        out.append('| %s | %s |' % (k, ' | '.join(str(c[v]) for v in ['strict', 'profile', 'closes', 'stricter', 'wider', 'other'])))
    out += ['', '## Spec streams that changed since the archived run (fv-http@96adbd78)', '']
    out += ['- %s: was `%s`, now `%s`' % c for c in changed] or ['(none)']
    out += ['', '## Disagreements', '']
    for r in rows:
        out.append('- **%s** %s **%s**: server `%s` → %s; strict `%s` (%s); lenient `%s` (%s); bytes `%s`  \n  %s' % (
            r['case'], r['server'], r['verdict'], r['server_reqs'], r['server_resp'], r['strict'],
            r['strict_end'], r['lenient'], r['lenient_end'], r['hex'], r['triage']))
    labels = Counter(r['triage'].split(':')[0] for r in rows)
    out[out.index('## Disagreements') + 1:out.index('## Disagreements') + 1] = [
        '', 'Triage: ' + ', '.join('%s %d' % kv for kv in sorted(labels.items())) +
        ' (impl = the server departs from the RFC; allowed = the server makes a choice the RFC permits but the spec does not model; spec = the spec departs from the RFC).', '']
    text = '\n'.join(out) + '\n'
    if a.markdown:
        open(a.markdown, 'w').write(text)
    if a.json:
        json.dump(rows, open(a.json, 'w'), indent=1)
    print('\n'.join(out[:14 + len(changed)]))
    print('%d disagreements; untriaged: %d' % (len(rows), sum(r['triage'] == 'UNTRIAGED' for r in rows)))
    return 1 if any(r['triage'] == 'UNTRIAGED' for r in rows) else 0


if __name__ == '__main__':
    sys.exit(main())
