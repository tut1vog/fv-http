#!/usr/bin/env python3
"""Send the witnesses of theories/NodeReq.v to a real Node.js http.Server.

Usage: python3 witnesses.py /path/to/node > results.md

Starts two echo servers (server.js): one without and one with an 'upgrade'
listener, sends each witness over a fresh TCP connection (one send() per
listed segment, 150 ms apart), and prints what the application saw (one JSON
line per request, or the clientError code) and what came back on the wire.
"""
import json, os, socket, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
CRLF = b'\r\n'

def R(lines, body=b''):
    return b''.join(l.encode('latin1') + CRLF for l in lines) + CRLF + body

def send(port, segs, wait=0.4):
    s = socket.create_connection(('127.0.0.1', port))
    for seg in segs:
        s.sendall(seg)
        time.sleep(0.15)
    s.settimeout(wait)
    out = b''
    try:
        while True:
            d = s.recv(65536)
            if not d:
                break
            out += d
    except (socket.timeout, ConnectionResetError):
        pass
    s.close()
    return out

N2 = R(['GET /n2 HTTP/1.1', 'Host: a'])
N3 = R(['GET /n3 HTTP/1.1', 'Host: a'])
U = R(['GET /u HTTP/1.1', 'Host: a', 'Upgrade: x', 'Connection: upgrade'])
CH = b'1\r\nZ\r\n0\r\n\r\n'

# (name in NodeReq.v, listener?, segments)
CASES = [
    ('D1 node_dev_lead_cr', False, [b'\r\r\n' + R(['GET /d1 HTTP/1.1', 'Host: a'])]),
    ('D2 node_dev_h20', False, [R(['GET /d2 HTTP/2.0', 'Host: a'])]),
    ('D3 node_dev_rtsp', False, [R(['GET /d3 RTSP/1.0', 'Host: a'])]),
    ('D4 node_dev_target', False, [R(['GET /a{b}#f HTTP/1.1', 'Host: a'])]),
    ('D5 node_dev_star', False, [R(['GET *x HTTP/1.1', 'Host: a'])]),
    ('D6 node_dev_two_at', False, [R(['GET http://a@b@c/ HTTP/1.1', 'Host: c'])]),
    ('D7 node_dev_h09', False, [R(['GET /d7', 'Host: a', 'Connection: keep-alive', 'Content-Length: 3'], b'abc') + N2]),
    ('D8 node_dev_te_junk', False, [R(['POST /d8 HTTP/1.1', 'Host: a', 'Transfer-Encoding: a@b, chunked'], b'0\r\n\r\n')]),
    ('D9 node_dev_ext_*', False, [R(['POST /d9 HTTP/1.1', 'Host: a', 'Transfer-Encoding: chunked'], b'1;=x\r\na\r\n1;a=b"c"\r\nb\r\n0;a=\r\n\r\n')]),
    ('D10 node_dev_two_host', False, [R(['GET /d10 HTTP/1.1', 'Host: a', 'Host: b'])]),
    ('D11 node_dev_connect_path', False, [R(['CONNECT /x HTTP/1.1', 'Host: a'])]),
    ('D12 node_dev_upg_te', False, [R(['GET /d12 HTTP/1.1', 'Host: a', 'Upgrade: x', 'Connection: upgrade', 'Transfer-Encoding: gzip']) + N2]),
    ('D13 node_dev_ka_close', False, [R(['GET /d13 HTTP/1.0', 'Connection: keep-alive, close']) + N2]),
    ('D14 node_dev_proxy_ka', False, [R(['GET /d14 HTTP/1.0', 'Proxy-Connection: keep-alive']) + N2]),
    ('D15 node_dev_h10_chunked', False, [R(['POST /d15 HTTP/1.0', 'Connection: keep-alive', 'Transfer-Encoding: chunked'], b'0\r\n\r\n') + N2]),
    ('D16 node_dev_upgrade_split (one read)', False, [U + N2]),
    ('D16 node_dev_upgrade_split (two reads)', False, [U, N2]),
    ('D16 node_upgrade_next_read', False, [U + N2, N3]),
    ('D16 node_upgrade_listener', True, [U + N2]),
    ('D17 node_close_pipe', False, [R(['GET /d17 HTTP/1.1', 'Host: a', 'Connection: close']) + N2]),
    ('D17 node_trailer_close', False, [R(['POST /d17t HTTP/1.1', 'Host: a', 'Transfer-Encoding: chunked'], b'0\r\nConnection: close\r\n\r\n') + N2]),
    ('D18 node_dev_upgrade_chunked', False, [R(['GET /d18 HTTP/1.1', 'Host: a', 'Upgrade: x', 'Connection: upgrade', 'Transfer-Encoding: chunked;x=1'], CH) + N2]),
    ('D18 node_dev_upgrade_chunked (listener)', True, [R(['GET /d18 HTTP/1.1', 'Host: a', 'Upgrade: x', 'Connection: upgrade', 'Transfer-Encoding: chunked;x=1'], CH) + N2]),
    ('JS: HTTP/1.1 without Host, pipelined', False, [R(['GET /h HTTP/1.1']) + N2]),
    ('JS: CONNECT without listener', False, [R(['CONNECT a:1 HTTP/1.1', 'Host: a:1']) + N2]),
    ('JS: Expect: foo', False, [R(['POST /e HTTP/1.1', 'Host: a', 'Expect: foo', 'Content-Length: 1'], b'x') + N2]),
]

# Decision points of node_profile (theories/LlhttpHeaders.v): (point, expected, segments).
CHOICES = [
    ('bare_lf_start = false', 'reject', [b'GET /p HTTP/1.1\nHost: a\r\n\r\n']),
    ('bare_lf_fields = false', 'reject', [b'GET /p HTTP/1.1\r\nHost: a\n\r\n']),
    ('bare_lf_trailer = false', 'reject', [R(['POST /p HTTP/1.1', 'Host: a', 'Transfer-Encoding: chunked'], b'0\r\nT: 1\n\r\n')]),
    ('skip_leading_empty = true', 'accept', [b'\r\n' + R(['GET /p HTTP/1.1', 'Host: a'])]),
    ('lenient_request_line = true (SP runs)', 'accept', [R(['GET  /p  HTTP/1.1', 'Host: a'])]),
    ('lenient_request_line: HTAB is not a separator', 'reject', [R(['GET\t/p HTTP/1.1', 'Host: a'])]),
    ('consume_ws_lines = false', 'reject', [R(['GET /p HTTP/1.1', ' X: y', 'Host: a'])]),
    ('unfold_obs_fold_fields = false', 'reject', [R(['GET /p HTTP/1.1', 'Host: a', 'X: y', ' z'])]),
    ('unfold_obs_fold_trailer = false', 'reject', [R(['POST /p HTTP/1.1', 'Host: a', 'Transfer-Encoding: chunked'], b'0\r\nT: 1\r\n 2\r\n\r\n')]),
    ('te_with_cl = false', 'reject', [R(['POST /p HTTP/1.1', 'Host: a', 'Content-Length: 5', 'Transfer-Encoding: chunked'], b'0\r\n\r\n')]),
    ('cl_duplicates = false (two lines)', 'reject', [R(['POST /p HTTP/1.1', 'Host: a', 'Content-Length: 1', 'Content-Length: 1'], b'x')]),
    ('cl_duplicates = false (list)', 'reject', [R(['POST /p HTTP/1.1', 'Host: a', 'Content-Length: 1, 1'], b'x')]),
    ('te_in_http10 = true', 'accept', [R(['POST /p HTTP/1.0', 'Transfer-Encoding: chunked'], b'0\r\n\r\n')]),
    ('other_codings = true', 'accept', [R(['POST /p HTTP/1.1', 'Host: a', 'Transfer-Encoding: gzip, chunked'], b'0\r\n\r\n')]),
    ('comp_params = true', 'accept', [R(['POST /p HTTP/1.1', 'Host: a', 'Transfer-Encoding: gzip;q=1, chunked'], b'0\r\n\r\n')]),
    ('chunked_params = false', 'reject', [R(['POST /p HTTP/1.1', 'Host: a', 'Transfer-Encoding: chunked;x=1'], b'0\r\n\r\n')]),
    ('bare_cr_start = false', 'reject', [b'GET /p\rx HTTP/1.1\r\nHost: a\r\n\r\n']),
    ('bare_cr_fields = false', 'reject', [b'GET /p HTTP/1.1\r\nHost: a\rb\r\n\r\n']),
    ('bare_cr_chunk = false', 'reject', [R(['POST /p HTTP/1.1', 'Host: a', 'Transfer-Encoding: chunked'], b'1\rx\r\na\r\n0\r\n\r\n')]),
    ('nul_sp_fields = false', 'reject', [b'GET /p HTTP/1.1\r\nHost: a\r\nX: a\x00b\r\n\r\n']),
    ('ctl_fields = false', 'reject', [b'GET /p HTTP/1.1\r\nHost: a\r\nX: a\x01b\r\n\r\n']),
    ('userinfo_ok = true', 'accept', [R(['GET http://u@a/p HTTP/1.1', 'Host: a'])]),
    ('ws_colon = false', 'reject', [R(['GET /p HTTP/1.1', 'Host : a'])]),
    ('limit: method not in llhttp\'s list', 'reject', [R(['FOO /p HTTP/1.1', 'Host: a'])]),
    ('limit: HTTP/1.2', 'reject', [R(['GET /p HTTP/1.2', 'Host: a'])]),
]

def start(node, port, upgrade):
    p = subprocess.Popen([node, os.path.join(HERE, 'server.js'), str(port)] + (['upgrade'] if upgrade else []),
                         stdout=subprocess.PIPE, text=True)
    assert p.stdout.readline().strip() == 'ready'
    os.set_blocking(p.stdout.fileno(), False)
    return p

def drain(p):
    time.sleep(0.2)
    out = []
    while True:
        line = p.stdout.readline()
        if not line:
            return out
        out.append(json.loads(line))

def main():
    node = sys.argv[1]
    version = subprocess.run([node, '-p', 'process.version + " llhttp " + process.versions.llhttp'],
                             capture_output=True, text=True).stdout.strip()
    servers = {False: (start(node, 9101, False), 9101), True: (start(node, 9102, True), 9102)}
    print(f'# Node.js witnesses ({version})\n')
    print('| witness | listener | reads | application saw | wire |')
    print('| --- | --- | --- | --- | --- |')
    try:
        for name, upg, segs in CASES:
            p, port = servers[upg]
            drain(p)
            wire = send(port, segs)
            seen = drain(p)
            def short(r):
                if 'err' in r: return 'clientError ' + r['err']
                if 'upgrade' in r: return f"upgrade {r['upgrade']} head={r['head']!r}"
                return f"{r['m']} {r['u']} v{r['v']} body={r['b']!r}"
            statuses = [l.split(b' ')[1].decode() for l in wire.split(b'\r\n') if l.startswith(b'HTTP/1.1 ')]
            print(f"| {name} | {'yes' if upg else 'no'} | {len(segs)} | {'; '.join(short(r) for r in seen) or '-'} | {' '.join(statuses) or '-'} |")
        print('\n## Decision points of node_profile\n')
        print('| point | expected | wire | application saw | agrees |')
        print('| --- | --- | --- | --- | --- |')
        p, port = servers[False]
        for name, exp, segs in CHOICES:
            drain(p)
            wire = send(port, segs)
            seen = drain(p)
            statuses = [l.split(b' ')[1].decode() for l in wire.split(b'\r\n') if l.startswith(b'HTTP/1.1 ')]
            got = 'accept' if any(st.startswith('2') for st in statuses) else 'reject'
            app = '; '.join(('clientError ' + r['err']) if 'err' in r else f"{r['m']} {r['u']}" for r in seen) or '-'
            print(f"| {name} | {exp} | {' '.join(statuses) or '-'} | {app} | {'yes' if got == exp else 'NO'} |")
    finally:
        for p, _ in servers.values():
            p.kill()

if __name__ == '__main__':
    main()
