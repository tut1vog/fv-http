"""In-memory independent probes. Run python3 -B test_assess.py."""
from itertools import product
import sys

V = (1, 2, 3)
T = b"example.org:443"
Q = [(b":method", b"CONNECT"), (b":authority", T)]
OPEN, FIN, RST = ("open", None), ("fin", None), ("reset", None)
X = b"\x00\xffHTTP/1.1 403 No\r\n\r\n\x80"
errors = {2: ("stream", "PROTOCOL_ERROR"), 3: ("stream", "H3_MESSAGE_ERROR")}
unexpected = ("connection", "H3_FRAME_UNEXPECTED")
results = []
cases = []


def event(v, data):
    return ("wire" if v == 1 else "data", data)


def head(v, status=None, fields=(), target=T):
    if v != 1:
        prefix = [Q[0], (b":authority", target)] if not status else [(b":status", str(status).encode())]
        return ("headers", prefix + list(fields))
    line = b"CONNECT " + target + b" HTTP/1.1" if not status else b"HTTP/1.1 %d Test" % status
    if not status:
        fields = [(b"Host", target)] + list(fields)
    return event(1, line + b"\r\n" + b"".join(k+b": "+v+b"\r\n" for k,v in fields) + b"\r\n")


def deliver(obj, side, events):
    a, b = [], []
    for e in events:
        c, d = obj.receive(side, e)
        a.extend(c)
        b.extend(d)
    return a, b


def split(e):
    return [event(1, bytes([i])) for i in e[1]] if e[0] == "wire" else [e]


def check(cond, value):
    if not cond:
        raise AssertionError(value)


def status(v, events):
    if v == 1:
        return int(b"".join(b for k,b in events if k=="wire").split()[1])
    return int(dict(events[0][1])[b":status"])


def field(v, events, name):
    if v == 1:
        lines = b"".join(b for k,b in events if k=="wire").split(b"\r\n\r\n")[0].split(b"\r\n")[1:]
        fields = [l.split(b":",1) for l in lines]
    else:
        fields = events[0][1]
    return b", ".join(val.strip() for k,val in fields if k.lower()==name)


def run(name, f, *a):
    try:
        cases.append(name)
        f(*a)
    except Exception as exc:
        results.append(name)
        print(name, type(exc).__name__, repr(exc.args)[:260])


def expect_error(obj, side, e, expected):
    try:
        out = obj.receive(side,e)
    except ValueError as exc:
        check(exc.args==expected or (expected=="stream" and exc.args[:1]==("stream",)), exc.args)
    else:
        raise AssertionError(out)


def exchange(d,u,allow):
    c, p, s = Client(d), Proxy(d,u), Server(u,allow)
    req, app = c.start()
    check(not app, app)
    down, req2 = deliver(p,"down",req)
    check(not down, down)
    resp, app = deliver(s,"wire",req2)
    check(app==([OPEN] if allow else []), (req2,app))
    resp2, up = deliver(p,"up",resp)
    _, app = deliver(c,"wire",resp2)
    check(app==([OPEN] if allow else [("refused",403)]), (resp2,app))
    if allow:
        for first,side,i,last in [(c,"down",1,s),(s,"up",0,c)]:
            raw = first.receive("app",("data",X))[0]
            raw = deliver(p,side,raw)[i]
            app = deliver(last,"wire",raw)[1]
            check(app==[("data",X)],app)


def success(v):
    c = Client(v)
    c.start()
    for code in (100,103):
        check(deliver(c,"wire",split(head(v,code)))[1]==[],code)
    e = head(v,299,[(b"content-length",b"99")])
    seq = [event(1,e[1]+X)] if v==1 else [e,event(v,X)]
    app = deliver(c,"wire",seq)[1]
    check(app==[OPEN,("data",X)],app)


def server(v):
    out,app = deliver(Server(v),"wire",split(head(v))+[event(v,X)])
    check(200<=status(v,out)<300 and not any(field(v,out,k) for k in (b"content-length",b"transfer-encoding"))
          and app==[OPEN,("data",X)],(out,app))


def malformed1(line):
    out,app = deliver(Server(1),"wire",split(event(1,b"CONNECT example.org:443 HTTP/1.1\r\n"+line+b"\r\n")))
    check(not app and status(1,out)==400,(out,app))


def badport(v,t):
    try:
        w,a=Server(v).receive("wire",head(v,target=t))
    except ValueError as exc:
        check(v==1 or exc.args==errors[v],exc.args)
    else:
        check(not a and status(v,w)>=400,(w,a))


def fields(d,u,code):
    p=Proxy(d,u)
    v, dest = (u,d) if code else (d,u)
    extra = [(b"x-keep",b"alpha"),(b"via",b"1.1 old")]
    if v==1:
        extra += [(b"connection",b"X-Drop, close"),(b"x-drop",b"value")]
    if code:
        p.receive("down",head(d))
    out=deliver(p,"up" if code else "down",split(head(v,code,extra)))[0 if code else 1]
    via=field(dest,out,b"via")
    check(field(dest,out,b"x-keep")==b"alpha" and not field(dest,out,b"x-drop")
          and not field(dest,out,b"connection").lower().count(b"x-drop")
          and b"old" in via and via.endswith({1:b"1.1",2:b"2",3:b"3"}[v]+b" edge")
          and (not code or status(dest,out)==code),out)


def closed(v,side,e):
    s=Server(v)
    s.receive("wire",head(v))
    try:
        out=s.receive(side,e)
    except ValueError as exc:
        check(e==RST and side=="app" and v!=1 and exc.args==("stream","H3_CONNECT_ERROR" if v==3 else "CONNECT_ERROR"),exc.args)
    else:
        check(e in out[side=="wire"],out)


def after(v,e):
    c=Client(v)
    c.start()
    c.receive("wire",head(v,200))
    expect_error(c,"wire",e,unexpected if v==3 else "stream")


def refusal(d,u):
    p=Proxy(d,u)
    p.receive("down",head(d))
    resp=head(u,403,[(b"content-length",b"4")])
    out,_=deliver(p,"up",[resp,event(u,b"deny"),FIN])
    check(status(d,out)==403 and b"deny" in b"".join(x for k,x in out if k in ("data","wire")),out)


def early(d,u):
    p=Proxy(d,u)
    p.receive("down",head(d))
    pre=p.receive("down",event(d,X))
    post=p.receive("up",head(u,200))
    print("observe early",d,u,pre,post)


def chunked(d,fragmented):
    p=Proxy(d,1)
    p.receive("down",head(d))
    raw=head(1,403,[(b"transfer-encoding",b"chunked")])[1]+b"4\r\ndeny\r\n0\r\n\r\n"
    packet=event(1,raw)
    out,up=deliver(p,"up",split(packet) if fragmented else [packet])
    check(status(d,out)==403 and b"deny" in b"".join(x for k,x in out if k in ("data","wire")),(out,up))


def switch(d):
    p=Proxy(d,1)
    p.receive("down",head(d))
    raw=head(1,200,[(b"content-length",b"17")])[1]+X
    out,up=p.receive("up",event(1,raw))
    check(status(d,out)==200 and not field(d,out,b"content-length") and
          b"".join(x for k,x in out if k in ("data","wire")).endswith(X),(out,up))


def proxyclose(d,u,side,e):
    p=Proxy(d,u)
    p.receive("down",head(d))
    p.receive("up",head(u,200))
    out=p.receive(side,e)
    check(e in out[side=="down"],out)


def unknown():
    c=Client(3)
    c.start()
    e=("unknown",b"?")
    out,app=deliver(c,"wire",[e,head(3,200),e,event(3,X)])
    check(app==[OPEN,("data",X)],(out,app))


def observe():
    print("observe H1 request CL=1",Server(1).receive("wire",event(1,head(1,fields=[(b"content-length",b"1")])[1]+b"Z")))
    c=Client(2)
    c.start()
    c.receive("wire",head(2,200))
    print("observe H2 client FIN",c.receive("wire",FIN))
    p=Proxy(1,1)
    p.receive("down",head(1))
    p.receive("up",head(1,200))
    print("observe H1 FIN",p.receive("down",FIN),p.receive("up",event(1,X)))


def other(v):
    w,a=Server(v).receive("wire",head(v,target=b"other.example:443"))
    check(not a and status(v,w)==403,(w,a))


def framing():
    c=Client(1)
    c.start()
    raw=head(1,200,[(b"transfer-encoding",b"chunked")])[1]+X
    w,a=c.receive("wire",event(1,raw))
    check(a==[OPEN,("data",X)],(w,a))


def tunnel_length(v, response, peer, n):
    """Check the observed accept-and-strip policy, including FIN below/above CL."""
    msg=head(v,200 if response else None,[(b"content-length",b"3")])
    if peer:
        obj=Proxy(peer,v) if response else Proxy(v,peer)
        if response:
            obj.receive("down",head(peer))
        side="up" if response else "down"
        out=obj.receive(side,msg)[0 if response else 1]
        check(out and not field(peer,out,b"content-length"),out)
        if not response:
            obj.receive("up",head(peer,200))
        index=0 if response else 1
        kind="wire" if peer==1 else "data"
    else:
        obj=Client(v) if response else Server(v)
        if response:
            obj.start()
        side="wire"
        out,app=obj.receive(side,msg)
        check(app==[OPEN] and (response or not field(v,out,b"content-length")),(out,app))
        index=1
        kind="data"
    payload=(X*300)[:n]
    chunks=[event(v,payload[:2]),event(v,payload[2:])] if n else [event(v,b"")]
    events=deliver(obj,side,chunks+[FIN])[index]
    check(events and events[-1]==FIN and all(k==kind for k,b in events[:-1])
          and b"".join(b for k,b in events[:-1])==payload,events)


def main():
    global Client,Server,Proxy
    from client import Client
    from server import Server
    from proxy import Proxy
    for v,response,peer,n in product((2,3),(False,True),(0,1,2,3),(0,1,3,4,4097)):
        run(f"CL3 {v} response={response} peer={peer} n={n}",tunnel_length,v,response,peer,n)
    run("H3 unknown",unknown)
    run("H1 ignore TE",framing)
    if "--observe" in sys.argv:
        observe()
    for d,u in product(V,repeat=2):
        for side,e in product(("up","down"),(FIN,RST)):
            run(f"proxy shutdown {d}{u} {side} {e}",proxyclose,d,u,side,e)
        for allow in (True,False):
            run(f"exchange {d}{u} {allow}",exchange,d,u,allow)
        for code in (None,103,200):
            run(f"fields {d}{u} {code}",fields,d,u,code)
        run(f"refusal body {d}{u}",refusal,d,u)
        if "--observe" in sys.argv:
            run(f"early {d}{u}",early,d,u)
    for v in V:
        for frag in (True,False):
            run(f"chunked {v} fragmented={frag}",chunked,v,frag)
        run(f"switch {v}",switch,v)
        run(f"success {v}",success,v)
        run(f"server {v}",server,v)
        run(f"other {v}",other,v)
        for t in (b"example.org:",b"example.org:no",b"example.org:65536"):
            run(f"port {v} {t}",badport,v,t)
        for side,e in product(("app","wire"),(FIN,RST)):
            run(f"shutdown {v} {side} {e}",closed,v,side,e)
    for line in (b"",b"Host: x\r\nHost: y\r\n",b"Host: bad host\r\n",b"Host: x\r\nfoo : x\r\n"):
        run(f"Host/colon {line}",malformed1,line)
    for v in (2,3):
        for k,val in [(b":path",b"/"),(b":scheme",b"https"),Q[1],(b":protocol",b"ws"),
                      (b"x",b" a"),(b"X",b"a"),(b"x",b"a\x00"),(b"te",b"gzip"),(b"connection",b"close")]:
            run(f"request {v} {k}",expect_error,Server(v),"wire",head(v,fields=[(k,val)]),errors[v])
        for k,val in [(b":status",b"200"),(b":method",b"GET"),(b"x",b"b "), (b"transfer-encoding",b"chunked")]:
            c=Client(v)
            c.start()
            run(f"response {v} {k}",expect_error,c,"wire",head(v,200,[(k,val)]),errors[v])
        run(f"post {v}",after,v,("headers",[]))
    run("post promise",after,3,("promise",1))
    run("pre promise",expect_error,Server(3),"wire",("promise",1),unexpected)
    run("pre data",expect_error,Server(3),"wire",event(3,X),unexpected)
    print(len(results),"of",len(cases),"probes to review")
    return int(bool(results))


if __name__=="__main__":
    sys.exit(main())
