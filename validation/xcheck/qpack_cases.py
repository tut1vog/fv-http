#!/usr/bin/env python3
"""RFC 9204 Appendix B, and variants of it, run against Qpack.v.

The five exchanges of Appendix B are replayed in order on one decoder:
encoder-stream bytes, encoded field sections, and the acknowledgements the
decoder sends (which tell the encoder what it may evict).  The variants
change one thing in an Appendix B exchange so that one MUST of RFC 9204
applies, and say which error it requires.

Qpack.v has no wire decoder and no static table (its header says so), so
xcheck.exe parses the instructions and representations of §4.3 and §4.5
itself and takes the static table from Appendix A (data/qpack-static.json,
extracted from the RFC's HTML).  Every verdict -- capacity, insertion and
eviction, Required Insert Count, Base, references -- is a Qpack.v function.

  python3 validation/xcheck/qpack_cases.py _build/default/validation/xcheck/xcheck.exe
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

B1 = "SEC 0 0000510b2f696e6465782e68746d6c"
B2_ENC = "ENC 3fbd01c00f7777772e6578616d706c652e636f6dc10c2f73616d706c652f70617468"
B2_SEC = "SEC 4 03811011"
B2_ACK = "ACKED 2"          # Section Acknowledgment (stream=4)
B3_ENC = "ENC 4a637573746f6d2d6b65790c637573746f6d2d76616c7565"
B3_ACK = "ACKED 3"          # Insert Count Increment (1)
B4_ENC = "ENC 02"
B4_SEC = "SEC 8 050080c181"  # then Stream Cancellation (8): nothing outstanding
B5_ENC = "ENC 810d637573746f6d2d76616c756532"

APPB = [B1, B2_ENC, B2_SEC, B2_ACK, B3_ENC, B3_ACK, B4_ENC, B4_SEC, B5_ENC]


def script(*steps, max_cap=220, blocked=0):
    return "; ".join(["MAX %d" % max_cap, "BLOCKED %d" % blocked] + list(steps))


# (id, description, profile, script, expected output (a suffix of the run, or ERR:...))
C = [
    ("B.1", "Literal Field Line with Name Reference", "blocking", script(B1),
     "SEC:0:ric=0,base=0::path=/index.html"),
    ("B.2", "Dynamic Table: capacity, two inserts, post-base references", "blocking", script(B1, B2_ENC, B2_SEC),
     "SEC:4:ric=2,base=0::authority=www.example.com,:path=/sample/path"),
    ("B.3", "Speculative Insert", "blocking", script(*APPB[:5]), "INS:custom-key=custom-value"),
    ("B.4", "Duplicate Instruction, Stream Cancellation", "blocking", script(*APPB[:8]),
     "SEC:8:ric=4,base=4::authority=www.example.com,:path=/,custom-key=custom-value"),
    ("B.5", "Dynamic Table Insert, Eviction", "blocking", script(*APPB), "INS:custom-key=custom-value2"),
    # variants
    ("B.2-cap", "§3.2.3: capacity above SETTINGS_QPACK_MAX_TABLE_CAPACITY", "blocking",
     script(B2_ENC, max_cap=100), "ERR:QPACK_ENCODER_STREAM_ERROR"),
    ("B.2-big", "§3.2.2: an entry larger than the capacity (capacity set to 40)", "blocking",
     script("ENC 3f09c00f7777772e6578616d706c652e636f6d"), "ERR:QPACK_ENCODER_STREAM_ERROR"),
    ("B.1-static99", "§3.1: static index 99 in a field line", "blocking",
     script("SEC 0 0000ff24"), "ERR:QPACK_DECOMPRESSION_FAILED"),
    ("B.2-beyond-ric", "§2.2.3: a reference at or above the Required Insert Count (post-base index 2 with RIC 2)",
     "blocking", script(B2_ENC, "SEC 4 03811012"), "ERR:QPACK_DECOMPRESSION_FAILED"),
    ("B.2-ric-small", "§2.2.1: Required Insert Count 1 for a section that references entry 1", "blocking",
     script(B2_ENC, "SEC 4 02801011"), "ERR:QPACK_DECOMPRESSION_FAILED"),
    ("B.2-ric-large-impatient", "§2.2.1 MAY: Required Insert Count 2 for a section that needs only entry 0",
     "impatient", script(B2_ENC, "SEC 4 038110"), "ERR:QPACK_DECOMPRESSION_FAILED"),
    ("B.2-ric-large-blocking", "§2.2.1: the same section under a decoder that does not take the MAY", "blocking",
     script(B2_ENC, "SEC 4 038110"), "SEC:4:ric=2,base=0::authority=www.example.com"),
    ("B.2-neg-base", "§4.5.1.2: Sign 1 with Delta Base equal to Required Insert Count", "blocking",
     script(B2_ENC, "SEC 4 038210"), "ERR:QPACK_DECOMPRESSION_FAILED"),
    ("B.2-bad-ric", "§4.5.1.1: an encoded insert count above 2*MaxEntries", "blocking",
     script(B2_ENC, "SEC 4 0d8110"), "ERR:QPACK_DECOMPRESSION_FAILED"),
    ("B.2-blocked", "§2.1.2: a section that would block, with SETTINGS_QPACK_BLOCKED_STREAMS 0", "blocking",
     script("SEC 4 03811011"), "ERR:QPACK_DECOMPRESSION_FAILED"),
    # Only the encoder stream is replayed, so the decoder has sent no
    # acknowledgment and entry 0 is not evictable.  §2.1.1 is the encoder's
    # MUST NOT; the model also checks it on the decoder side, against what
    # the decoder itself has acknowledged, which rejects only an encoder
    # that broke it (the same rule as evict-only-entry below).  Before the
    # Q4 fix the off-by-one in eviction_ok let this insert through.
    ("B.5-evict-unacked", "§2.1.1: B.5's insert when the decoder has acknowledged nothing (entry 0 not evictable)",
     "blocking", script(B1, B2_ENC, B3_ENC, B4_ENC, B5_ENC), "ERR:QPACK_ENCODER_STREAM_ERROR",),
    ("B.5-evicted-ref", "§2.2.3: after B.5, a section that references the evicted entry 0", "blocking",
     script(*(APPB + ["ACKED 5", "SEC 12 060084"])), "ERR:QPACK_DECOMPRESSION_FAILED"),
    # Qpack.insert_verdict checks §2.1.1 on the decoder side (stricter than
    # the RFC asks).  Its own rule says this insert may not happen: the only
    # entry is unacknowledged and the new one evicts it.
    ("evict-only-entry", "Qpack.eviction_ok's own rule: capacity 60, two inserts of 57 octets, nothing acknowledged",
     "blocking", script("ENC 3f1dc00f7777772e6578616d706c652e636f6dc00f7777772e6578616d706c652e636f6d"),
     "ERR:QPACK_ENCODER_STREAM_ERROR"),
    # Blocked streams on a connection (§2.1.2, third external review T05):
    # the waiting list and its count are Qpack.block_section/unblock's.
    # B.2's section arrives before the encoder stream; it waits (BLK) and
    # is decoded when the inserts arrive.
    ("blk/then-unblocked", "§2.1.2: a section blocks within SETTINGS_QPACK_BLOCKED_STREAMS 1, then the inserts arrive",
     "blocking", script(B2_SEC, B2_ENC, blocked=1),
     "BLK:4 CAP:220 INS::authority=www.example.com INS::path=/sample/path "
     "SEC:4:ric=2,base=0::authority=www.example.com,:path=/sample/path"),
    ("blk/two-streams-over-one", "§2.1.2: a second blocked stream beyond SETTINGS_QPACK_BLOCKED_STREAMS 1",
     "blocking", script(B2_SEC, "SEC 8 03811011", blocked=1), "BLK:4 ERR:QPACK_DECOMPRESSION_FAILED"),
    ("blk/same-stream-counts-once", "§2.1.2 counts streams: two blocked sections on stream 4 with a limit of 1",
     "blocking", script(B2_SEC, B2_SEC, B2_ENC, blocked=1),
     "SEC:4:ric=2,base=0::authority=www.example.com,:path=/sample/path "
     "SEC:4:ric=2,base=0::authority=www.example.com,:path=/sample/path"),
    ("blk/two-streams-within-two", "§2.1.2: two blocked streams with SETTINGS_QPACK_BLOCKED_STREAMS 2, both released",
     "blocking", script(B2_SEC, "SEC 8 03811011", B2_ENC, blocked=2),
     "SEC:4:ric=2,base=0::authority=www.example.com,:path=/sample/path "
     "SEC:8:ric=2,base=0::authority=www.example.com,:path=/sample/path"),
    ("blk/partial-insert", "§2.1.2: one of two needed inserts arrives; stream 4 is still blocked, so stream 8 is one too many",
     "blocking", script(B2_SEC, "ENC 3fbd01c00f7777772e6578616d706c652e636f6d", "SEC 8 03811011", blocked=1),
     "INS::authority=www.example.com ERR:QPACK_DECOMPRESSION_FAILED"),
    ("blk/stream-order", "§2.1.2 with stream order (U02): a later section of stream 4 needs no entry but waits behind its earlier, blocked one",
     "blocking", script(B2_SEC, "SEC 4 0000510b2f696e6465782e68746d6c", B2_ENC, blocked=1),
     "BLK:4 BLK:4 CAP:220 INS::authority=www.example.com INS::path=/sample/path "
     "SEC:4:ric=2,base=0::authority=www.example.com,:path=/sample/path SEC:4:ric=0,base=0::path=/index.html"),
]
# Earlier versions also ran six of these cases a second time under a "RIC
# reading" of Qpack.dynamic_ref_verdict (ids ending in /ric).  Since the
# QPACK revision both readings make the same call, so those runs were
# duplicates of the cases above and were removed (fourth external review,
# U04).  Each case here is one distinct scenario.


def main():
    exe = sys.argv[1]
    static = json.load(open(os.path.join(HERE, "data", "qpack-static.json")))
    st = "QSTATIC " + ",".join("%s=%s" % (n.encode().hex(), v.encode().hex()) for n, v in static)
    lines = [st] + ["QP %s %s" % (p, sc) for _, _, p, sc, _ in C]
    res = subprocess.run([exe], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True)
    outs = res.stdout.splitlines()
    assert outs[0] == "OK 99", outs[0]
    # zip stops at the shorter list: a missing result must fail here, not
    # shrink the count below (fifth external review, 5.3)
    assert len(outs) == len(C) + 1, (len(outs), len(C) + 1)
    bad = 0
    for (cid, desc, p, sc, exp), out in zip(C, outs[1:]):
        ok = out.endswith(exp)
        bad += not ok
        # the whole output is recorded, so check-xcheck.sh compares every
        # event, not only the suffix the expectation names (U03)
        print("%-26s %s  %s\n    model: %s" % (cid, "ok " if ok else "BAD", desc, out))
        if not ok:
            print("    expect (suffix): %s" % exp)
    assert len({c[0] for c in C}) == len(C)
    print("%d cases (each a distinct scenario, run once), %d as expected" % (len(C), len(C) - bad))


if __name__ == "__main__":
    main()
