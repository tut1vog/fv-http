#!/usr/bin/env python3
"""HTTP/3 request streams over a QPACK decoder connection, against
QpackH3.qc_step and H3Msg.h3_outcome_q (fifth external review, 5.3).

The cases of h3msg_cases.py hand a field list to H3Msg.h3_accept; QPACK
and framing stay out.  These cases go through the whole composition: the
request stream's bytes are split into frames by H3Wire.h3_frames, each
HEADERS frame's field section arrives on the QPACK connection of
QpackH3 (which decides when it is decoded, against which table, and
stores the result), and H3Msg.h3_outcome_q reads the stream through
QpackH3.dq_conn.  Each case says, from RFC 9114 and RFC 9204, what the
outcome must be at each OUT step: the three-way outcomes BLOCKED
(waiting for the encoder stream), WAIT (waiting for the request stream)
and a decision, and that a decision does not change afterwards.

The encoder below writes the wire formats of RFC 9204 §4.3 and §4.5 and
RFC 9114 §7 by hand (no Huffman); the static table indices are RFC 9204
Appendix A's.

  python3 validation/xcheck/h3q_cases.py _build/default/validation/xcheck/xcheck.exe
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def qint(n, prefix, flags=0):
    m = (1 << prefix) - 1
    if n < m:
        return bytes([flags | n])
    out = [flags | m]
    n -= m
    while n >= 128:
        out.append((n % 128) | 128)
        n //= 128
    out.append(n)
    return bytes(out)


def qstr(s, prefix, flags=0):
    b = s.encode()
    return qint(len(b), prefix, flags) + b


def prefix(ric, base, max_cap=220):
    """§4.5.1: Required Insert Count and Base."""
    me = max_cap // 32
    enc = 0 if ric == 0 else ric % (2 * me) + 1
    if base >= ric:
        return qint(enc, 8) + qint(base - ric, 7)
    return qint(enc, 8) + qint(ric - base - 1, 7, 0x80)


def st(i):                      # §4.5.2 indexed, static
    return qint(i, 6, 0xC0)


def dyn(rel):                   # §4.5.2 indexed, dynamic, relative to Base
    return qint(rel, 6, 0x80)


def st_name(i, v):              # §4.5.4 literal with static name reference
    return qint(i, 4, 0x50) + qstr(v, 7)


def lit(n, v):                  # §4.5.6 literal with literal name
    return qstr(n, 3, 0x20) + qstr(v, 7)


def enc_cap(c):                 # §4.3.1
    return qint(c, 5, 0x20)


def enc_ins_static(i, v):       # §4.3.2 insert with static name reference
    return qint(i, 6, 0xC0) + qstr(v, 7)


def enc_ins(n, v):              # §4.3.3 insert with literal name
    return qstr(n, 5, 0x40) + qstr(v, 7)


def vi(n):                      # RFC 9000 §16 variable-length integer
    if n < 64:
        return bytes([n])
    return bytes([0x40 | (n >> 8), n & 0xFF])


def frame(ty, payload):
    return vi(ty) + vi(len(payload)) + payload


def HEADERS(sec):
    return frame(1, sec)


def DATA(d):
    return frame(0, d)


# Static indices (Appendix A): 0 :authority, 1 :path /, 17 :method GET,
# 20 :method POST, 23 :scheme https.
GET = st(17) + st(23) + st(1)
SEC_STATIC = prefix(0, 0) + GET + st_name(0, "example.com")
# :authority from the dynamic table, absolute index 0 (Required Insert
# Count 1, Base 1, relative index 0).
SEC_DYN = prefix(1, 1) + GET + dyn(0)
SEC_DYN_NOPATH = prefix(1, 1) + st(17) + st(23) + dyn(0)
# Declares Required Insert Count 1 but references no dynamic entry.
SEC_OVER = prefix(1, 1) + SEC_STATIC[2:]
TRAILER_DYN = prefix(1, 1) + dyn(0)

CAP = "ENC " + enc_cap(220).hex()
INS_AUTH = "ENC " + enc_ins_static(0, "example.com").hex()
# entry size 10 + 11 + 32 = 53: a table of capacity 53 holds one such entry
CAP53 = "ENC " + enc_cap(53).hex()
INS_OTHER = "ENC " + enc_ins_static(0, "other.test").hex()     # 52 bytes, evicts
INS_TR = "ENC " + enc_ins("x-trailer", "ok").hex()


def req(sid, ended, raw):
    return "REQ %d %d %s" % (sid, 1 if ended else 0, raw.hex() or "-")


def script(*steps, blocked=1):
    return "; ".join(["MAX 220", "BLOCKED %d" % blocked] + list(steps))


# (id, clause, qpack profile, script, expected output)
C = [
    ("static/accept", "RFC 9114 §4.1: static references only; decided once the stream ends",
     "impatient", script(req(0, True, HEADERS(SEC_STATIC)), "OUT 0"), "OUT:0:ACCEPT"),
    ("static/open", "RFC 9114 §4.1: the stream has not ended: waiting for its own bytes",
     "impatient", script(req(0, False, HEADERS(SEC_STATIC)), "OUT 0"), "OUT:0:WAIT"),
    ("dyn/open-blocked", "a blocked section on a stream that has not ended: WAIT comes first (request-stream bytes)",
     "impatient", script(CAP, req(0, False, HEADERS(SEC_DYN)), "OUT 0"), "OUT:0:WAIT"),
    ("dyn/blocked-then-accept", "RFC 9204 §2.1.2: blocked until the insert, then decided",
     "impatient", script(CAP, req(0, True, HEADERS(SEC_DYN)), "OUT 0", INS_AUTH, "OUT 0"),
     "OUT:0:BLOCKED OUT:0:ACCEPT"),
    ("dyn/decided-stays", "decode once (QpackH3.qc_dec_later): the entry is evicted after delivery, the outcome stays",
     "impatient", script(CAP53, req(0, True, HEADERS(SEC_DYN)), "OUT 0", INS_AUTH, "OUT 0", INS_OTHER, "OUT 0"),
     "OUT:0:BLOCKED OUT:0:ACCEPT OUT:0:ACCEPT"),
    ("dyn/redecode-differs", "RFC 9204 §2.2.3: the same bytes arriving after the eviction reference an evicted entry",
     "impatient", script(CAP53, req(0, True, HEADERS(SEC_DYN)), INS_AUTH, "OUT 0", INS_OTHER,
                         req(4, True, HEADERS(SEC_DYN)), "OUT 0", "OUT 4"),
     "OUT:0:ACCEPT OUT:0:ACCEPT OUT:4:DECODE_ERR"),
    ("dyn/limit-zero", "RFC 9204 §2.1.2: SETTINGS_QPACK_BLOCKED_STREAMS 0 and a section that blocks",
     "impatient", script(CAP, req(0, True, HEADERS(SEC_DYN)), "OUT 0", blocked=0),
     "ERR:CONNECTION_ERROR"),
    ("dyn/other-stream-proceeds", "RFC 9204 §2.1.2: a blocked stream does not hold up another stream",
     "impatient", script(CAP, req(0, True, HEADERS(SEC_DYN)), req(4, True, HEADERS(SEC_STATIC)),
                         "OUT 4", "OUT 0", INS_AUTH, "OUT 0"),
     "OUT:4:ACCEPT OUT:0:BLOCKED OUT:0:ACCEPT"),
    ("trailer/blocked", "RFC 9114 §4.1 trailer section: the request waits for its trailer's entry",
     "impatient", script(CAP, req(0, True, HEADERS(SEC_STATIC) + DATA(b"") + HEADERS(TRAILER_DYN)),
                         "OUT 0", INS_TR, "OUT 0"),
     "OUT:0:BLOCKED OUT:0:ACCEPT"),
    ("dyn/malformed-after-unblock", "RFC 9114 §4.3.1: no :path; known only once the section is decoded",
     "impatient", script(CAP, req(0, True, HEADERS(SEC_DYN_NOPATH)), "OUT 0", INS_AUTH, "OUT 0"),
     "OUT:0:BLOCKED OUT:0:MALFORMED"),
    ("ric/over-impatient", "RFC 9204 §2.2.1: Required Insert Count larger than needed, profile that takes the MAY",
     "impatient", script(CAP, req(0, True, HEADERS(SEC_OVER)), "OUT 0", INS_AUTH, "OUT 0"),
     "OUT:0:BLOCKED OUT:0:DECODE_ERR"),
    ("ric/over-tolerant", "RFC 9204 §2.2.1: the same section, profile that does not",
     "tolerant", script(CAP, req(0, True, HEADERS(SEC_OVER)), "OUT 0", INS_AUTH, "OUT 0"),
     "OUT:0:BLOCKED OUT:0:ACCEPT"),
    ("frame/incomplete", "RFC 9114 §4.1: ended before any HEADERS frame",
     "impatient", script(req(0, True, b""), "OUT 0"), "OUT:0:INCOMPLETE"),
    ("frame/data-first", "RFC 9114 §4.1: DATA before HEADERS",
     "impatient", script(req(0, True, DATA(b"x") + HEADERS(SEC_STATIC)), "OUT 0"),
     "OUT:0:H3_FRAME_UNEXPECTED"),
    ("frame/settings", "RFC 9114 §7.2.4: SETTINGS on a request stream",
     "impatient", script(req(0, True, frame(4, b"") + HEADERS(SEC_STATIC)), "OUT 0"),
     "OUT:0:H3_FRAME_UNEXPECTED"),
    ("frame/data-first-then-partial", "RFC 9114 §4.1: DATA before HEADERS stays H3_FRAME_UNEXPECTED when half of another frame follows, ended or not (Observe: final stability)",
     "impatient", script(req(0, False, DATA(b"x") + HEADERS(SEC_STATIC)[:1]), "OUT 0",
                         req(4, True, DATA(b"x") + HEADERS(SEC_STATIC)[:1]), "OUT 4"),
     "OUT:0:H3_FRAME_UNEXPECTED OUT:4:H3_FRAME_UNEXPECTED"),
    ("frame/truncated", "RFC 9114 §7.1: ended inside a frame",
     "impatient", script(req(0, True, HEADERS(SEC_STATIC)[:-1]), "OUT 0"),
     "OUT:0:H3_FRAME_ERROR"),
]


def main():
    exe = sys.argv[1]
    static = json.load(open(os.path.join(HERE, "data", "qpack-static.json")))
    stl = "QSTATIC " + ",".join("%s=%s" % (n.encode().hex(), v.encode().hex()) for n, v in static)
    lines = [stl] + ["H3Q %s strict %s" % (qp, sc) for _, _, qp, sc, _ in C]
    res = subprocess.run([exe], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True)
    outs = res.stdout.splitlines()
    assert outs[0] == "OK 99", outs[0]
    assert len(outs) == len(C) + 1, (len(outs), len(C) + 1)
    bad = 0
    for (cid, desc, qp, sc, exp), out in zip(C, outs[1:]):
        ok = out == exp
        bad += not ok
        print("%-28s %s  %s\n    model: %s" % (cid, "ok " if ok else "BAD", desc, out))
        if not ok:
            print("    expect: %s" % exp)
    assert len({c[0] for c in C}) == len(C)
    print("%d cases, %d as expected" % (len(C), len(C) - bad))


if __name__ == "__main__":
    main()
