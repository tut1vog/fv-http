#!/usr/bin/env python3
"""HS principle 1 (docs/hs-v1.md): the HS files import no Profile v1-v3, TD,
PC or implementation-model module directly.

A `From FvHttp Require ...` (or `Require Import`) sentence may span several
lines; it ends at the first `.` that is followed by whitespace or the end of
the file.  Every module named in every such sentence of theories/HS*.v is
checked against BANNED.  `--self-test` checks the parser on a sentence whose
banned module sits on its second line.

Exit status: 0 when no HS file names a banned module."""
import glob
import re
import sys

BANNED = re.compile(r"^(P3|ProfileV|Profile[A-Z]|TD|TS|PC|Ngx|Hap|Pingora|Curl|Envoy|Go[A-Z]|Apache|Tomcat|Llhttp|Node)")
SENTENCE = re.compile(r"\bFrom\s+FvHttp\s+Require\s+(?:Import\s+|Export\s+)?(.*?)\.(?=\s|$)", re.S)


def strip_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("*)", i):
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def imports(text):
    mods = []
    for m in SENTENCE.finditer(strip_comments(text)):
        mods += m.group(1).split()
    return mods


def banned(text):
    return [m for m in imports(text) if BANNED.match(m)]


def self_test():
    sample = "From FvHttp Require Import Bytes Spec\n  ReqFwd NgxReq SDCore.\nLemma x : True.\n"
    assert imports(sample) == ["Bytes", "Spec", "ReqFwd", "NgxReq", "SDCore"], imports(sample)
    assert banned(sample) == ["NgxReq"], banned(sample)
    assert banned("From FvHttp Require Import Bytes\n  (* NgxReq *) Spec.\n") == []
    assert banned("From FvHttp Require\n  P3Core.\n") == ["P3Core"]
    print("hs-imports: self-test ok")


def main():
    if "--self-test" in sys.argv:
        self_test()
        return 0
    bad = 0
    files = sorted(glob.glob("theories/HS*.v"))
    for f in files:
        with open(f, encoding="utf-8") as h:
            b = banned(h.read())
        if b:
            print(f"error: {f} imports {' '.join(b)}", file=sys.stderr)
            bad = 1
    if not bad:
        print(f"hs-imports: {len(files)} files, {sum(len(imports(open(f, encoding='utf-8').read())) for f in files)} direct imports, none banned")
    return bad


if __name__ == "__main__":
    sys.exit(main())
