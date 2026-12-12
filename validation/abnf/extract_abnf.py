#!/usr/bin/env python3
"""Extracts the "Collected ABNF" appendix of an xml2rfc source of the
httpwg/http-core editors' copies (RFC 9110, 9111, 9112) as plain ABNF.

Usage: extract_abnf.py <draft.xml> <out.abnf>
The appendix is the only <sourcecode type="abnf"> block of each document;
there, the #rule list extension has already been expanded (RFC 9110 §5.6.1).
"""
import html, re, sys

src = open(sys.argv[1], encoding="utf-8").read()
blocks = re.findall(r'<sourcecode type="abnf"[^>]*>(.*?)</sourcecode>', src, re.S)
assert len(blocks) == 1, f"expected one collected-ABNF block, found {len(blocks)}"
t = blocks[0]
# <xref target="X" x:sec="N"/> inside prose values -> "[X] Section N"
t = re.sub(r'<xref target="([^"]*)"[^>]*x:sec="([^"]*)"[^>]*/>', r'[\1] Section \2', t)
t = re.sub(r'<[^>]+>', '', t)
t = html.unescape(t)
with open(sys.argv[2], "w", encoding="utf-8") as f:
    f.write(f"; Collected ABNF extracted by extract_abnf.py from {sys.argv[1].split('/')[-1]}\n")
    f.write(t.strip() + "\n")
