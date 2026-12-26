"""Compare RFC 9110 body and Appendix A productions from pinned XML, offline.

Only the ABNF dialect of this edition is accepted. This is not a general
ABNF equivalence procedure or an assertion about every Rocq parser.
"""
import argparse
from contextlib import redirect_stdout
from collections import Counter
import hashlib
from pathlib import Path
import re
import runpy
import sys
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "evidence/hf"
CORE = {"alpha", "digit", "dquote", "htab", "sp", "vchar"}
RULE = re.compile(r"^[ \t]*([A-Za-z][A-Za-z0-9-]*)[ \t]*=(.*)$")
TOKEN = re.compile(
    r'\s+|;[^\n]*|(?:%s)?"[^"\n]*"|<[^>]+>|%x[0-9A-Fa-f]+(?:[.-][0-9A-Fa-f]+)*'
    r'|[A-Za-z][A-Za-z0-9-]*|1?#|\d*\*\d*|\d+|[][()/]'
)


def tokenize(rhs):
    pos = 0
    while pos < len(rhs):
        match = TOKEN.match(rhs, pos)
        if not match:
            raise ValueError(f"unsupported ABNF at {rhs[pos:pos+32]!r}")
        token = match.group()
        if not token.isspace() and not token.startswith(";"):
            yield token
        pos = match.end()


def sequence(items):
    # Flatten concatenations, including adjacent quoted character strings.
    flat = []
    for item in items:
        flat.extend(item[1:] if item[0] == "seq" else [item])
    if not flat:
        raise ValueError("empty concatenation")
    return flat[0] if len(flat) == 1 else ("seq", *flat)


def literal(text, exact):
    # Only ASCII letters in a default ABNF string are case-insensitive.
    return sequence([("ci", c.lower()) if not exact and c.isalpha()
                     else ("byte", ord(c)) for c in text])


class Parser:
    def __init__(self, rhs, appendix=False):
        self.tokens = list(tokenize(rhs))
        self.at = 0
        self.appendix = appendix
        self.lists = Counter()
        self.refs = set()

    def peek(self):
        return self.tokens[self.at] if self.at < len(self.tokens) else None

    def take(self):
        token = self.peek()
        if token is None:
            raise ValueError("incomplete production")
        self.at += 1
        return token

    def parse(self):
        result = self.choice()
        if self.peek() is not None:
            raise ValueError(f"unexpected token {self.peek()}")
        return result

    def choice(self):
        choices = [self.concat()]
        while self.peek() == "/":
            self.take()
            choices.append(self.concat())
        return choices[0] if len(choices) == 1 else ("alt", *choices)

    def concat(self):
        items = []
        while self.peek() not in (None, ")", "]", "/"):
            items.append(self.repetition())
        return sequence(items)

    def repetition(self):
        prefix = self.peek()
        if prefix in ("#", "1#"):
            if self.appendix:
                raise ValueError("unexpanded list in Appendix A")
            self.take()
            self.lists[prefix] += 1
            self.refs.add("ows")
            item = self.atom()
            ows = ("ref", "ows")
            tail = sequence([ows, ("byte", 44), ows, item])
            full = sequence([item, ("repeat", 0, None, tail)])
            return ("repeat", 0, 1, full) if prefix == "#" else full
        if re.fullmatch(r"\d*\*\d*|\d+", prefix):
            self.take()
            low, _, high = prefix.partition("*")
            lo = int(low or 0)
            hi = lo if "*" not in prefix else int(high) if high else None
            if hi is not None and hi < lo:
                raise ValueError("inverted repetition")
            item = self.atom()
            return item if lo == hi == 1 else ("repeat", lo, hi, item)
        return self.atom()

    def atom(self):
        t = self.take()
        if t in ("(", "["):
            expr = self.choice()
            if self.take() != {"(": ")", "[": "]"}[t]:
                raise ValueError("mismatched delimiters")
            return expr if t == "(" else ("repeat", 0, 1, expr)
        if t.startswith("<"):
            return ("import", " ".join(t.split()))
        if t.startswith('"'):
            return literal(t[1:-1], False)
        if t.startswith('%s"'):
            return literal(t[3:-1], True)
        if t.startswith("%x"):
            if "-" in t:
                a, b = t[2:].split("-")
                return ("range", int(a, 16), int(b, 16))
            return sequence([("byte", int(h, 16)) for h in t[2:].split(".")])
        if t[0].isalpha():
            self.refs.add(t.lower())
            return ("ref", t.lower())
        raise ValueError(f"unsupported element {t}")


def productions(root, appendix):
    found = {}
    counts = Counter()
    for block in root.iter("sourcecode"):
        pos = block.get("pn", "")
        if block.get("type") != ("abnf" if appendix else "abnf9110"):
            continue
        if pos.startswith("section-appendix.a-") != appendix:
            raise ValueError(f"unexpected source block {pos}")
        rules = []
        for line in block.text.splitlines():
            matched = RULE.match(line)
            if matched:
                rules.append((matched[1].lower(), [matched[2]]))
            elif line.strip():
                if not rules or not line[0].isspace():
                    raise ValueError(f"unexpected continuation in {pos}: {line}")
                rules[-1][1].append(line)
        for name, lines in rules:
            if name in found:
                raise ValueError(f"duplicate {name} in {pos}")
            parser = Parser("\n".join(lines), appendix)
            found[name] = (parser.parse(), pos, parser.refs)
            counts.update(parser.lists)
    if not found:
        raise ValueError("no productions")
    return found, counts


def compare(root):
    body, counts = productions(root, False)
    appendix, _ = productions(root, True)
    if body.keys() != appendix.keys():
        raise ValueError(f"production set differs: {sorted(body.keys() ^ appendix.keys())}")
    for name, (tree, pos, refs) in body.items():
        if tree != appendix[name][0]:
            raise ValueError(f"{name} differs at {pos}: {tree!r} vs {appendix[name][0]!r}")
        undefined = refs - body.keys() - CORE
        if undefined:
            raise ValueError(f"unknown dependencies of {name}: {sorted(undefined)}")
    return body, counts


def audit(xml):
    data = xml.read_bytes()
    pin = hashlib.sha256(data).hexdigest() + "  rfc9110.xml"
    if pin not in (BASE / "sources.sha256").read_text().splitlines():
        raise ValueError("RFC 9110 XML does not match sources.sha256")
    body, counts = compare(ET.fromstring(data))
    trace = runpy.run_path(str(Path(__file__).with_name("hf-trace.py")))
    with redirect_stdout(sys.stderr):
        trace["validate"](require=("section",))
    links = {}
    for row in trace["linked_rows"]():
        key, _, names = row.split("\t")
        if key.startswith("9110:section-"):
            links[key] = names.split(",")
    mapping = {}
    for name, (_, pos, _) in sorted(body.items()):
        key = "9110:" + pos.rsplit("-", 1)[0]
        if key not in links:
            raise ValueError(f"missing Rocq section link for {name} at {pos}")
        mapping[name] = (pos, links[key])
    return mapping, counts, sum(tree[0] == "import" for tree, _, _ in body.values())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("xml", type=Path)
    parser.add_argument("--map", action="store_true", help="print source-section links")
    args = parser.parse_args()
    mapping, counts, imports = audit(args.xml)
    if args.map:
        print("production\tparagraph\tsection_declarations")
        for name, (pos, names) in mapping.items():
            print(name, pos, ",".join(names), sep="\t")
    print(f"{len(mapping)} productions agree, {imports} imported references, "
          f"{counts['#']} optional and {counts['1#']} nonempty lists",
          file=sys.stderr if args.map else sys.stdout)
