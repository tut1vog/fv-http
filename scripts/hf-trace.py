"""Inventory RFC sources without treating keyword counting as semantic review."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "evidence/hf"
FAMILIES = {"7541": "HPACK", "9110": "Semantics", "9111": "Cache",
            "9112": "H1", "9113": "H2", "9114": "H3", "9204": "QPACK"}
WORD = re.compile(r"\b(?:MUST NOT|SHOULD NOT|SHALL NOT|NOT RECOMMENDED|"
                  r"MUST|SHOULD|SHALL|REQUIRED|RECOMMENDED|MAY|OPTIONAL)\b")
HEADING = re.compile(r"^(?:Appendix )?((?:\d+|[A-Z])(?:\.\d+)*)\.  ")


# These two quoted strings repeat an immediately surrounding obligation.
# Do not exempt the rest of either paragraph from the scan.
QUOTED = {("9111", "section-5.2.1.5-1"), ("9111", "section-5.2.2.5-2")}


def xml_items(data, number=None):
    root = ET.fromstring(data)
    count = 0
    for node in root.iter():
        # ElementTree keeps the words following inline markup in child.tail.
        # Check the prose separately from the tagged keywords.
        plain = ([] if node.tag == "bcp14" else [node.text]) + [child.tail for child in node]
        prose = " ".join(" ".join(part or "" for part in plain).split())
        pn = node.get("pn")
        if (number, pn) in QUOTED:
            prose = prose.replace('"MUST NOT store"', "", 1)
        unmarked = WORD.search(prose)
        if unmarked:
            raise ValueError(f"unmarked keyword {number}:{pn} {unmarked[0]}")
        if node.tag == "section":
            yield node.attrib["pn"], "section"
        for i, mark in enumerate(node.findall("bcp14"), 1):
            count += 1
            if not WORD.fullmatch(mark.text):
                raise ValueError(mark.text)
            kind = "term" if "The key words" in "".join(node.itertext()) else mark.text
            yield f'{node.attrib["pn"]}#{i}', kind
    if count != len(list(root.iter("bcp14"))):
        raise ValueError("unlocated XML keyword")


def text_items(data):
    section = None
    for n, line in enumerate(data.decode().split("\n"), 1):
        heading = HEADING.match(line)
        if heading:
            section = heading[1]
            yield "section-" + section, "section"
        for i, match in enumerate(WORD.finditer(line), 1):
            if not section:
                raise ValueError("unlocated text keyword")
            yield f"{section}-L{n}#{i}", "term" if section == "1.2" else match[0]


def static_tables(folder):
    """Compare local protocol constants with the supplied RFC snapshots."""
    tables = subprocess.check_output([sys.executable, "-I", ROOT / "scripts/gen-hpack.py",
                                      folder / "rfc7541.txt"])
    if tables != (ROOT / "theories/HpackTables.v").read_bytes():
        raise ValueError("HPACK static data differ from RFC 7541")

    xml = ET.parse(folder / "rfc9204.xml")
    rows = xml.findall('.//table[@pn="table-4"]/tbody/tr')
    expected = [[str(i), *["".join(c.itertext()).strip() for c in row.findall("td")[1:]]]
                for i, row in enumerate(rows)]
    if len(expected) != 99 or any(row.findtext("td").strip() != str(i)
                                  for i, row in enumerate(rows)):
        raise ValueError("QPACK missing or reordered RFC table")
    data = (ROOT / "theories/QpackStatic.v").read_text()
    data = re.sub(r"\(\*.*?\*\)", "", data, flags=re.S)
    found = []
    for left, right in re.findall(r"\(\[([^\]]*)\],\s*\[([^\]]*)\]\)", data):
        entry = [str(len(found))]
        for value in (left, right):
            octets = value.split(";") if value else []
            if not all(re.fullmatch(r"x[0-9a-f]{2}", b.strip()) for b in octets):
                raise ValueError("invalid QPACK literal")
            entry.append(bytes(int(b.strip()[1:], 16) for b in octets).decode("ascii"))
        found.append(entry)
    if found != expected:
        raise ValueError("QPACK static data differ from RFC 9204")


def inventory(folder):
    pins = []
    rows = []
    for number, family in FAMILIES.items():
        name = "rfc" + number + (".txt" if number == "7541" else ".xml")
        data = (folder / name).read_bytes()
        pins.append(hashlib.sha256(data).hexdigest() + "  " + name)
        items = text_items(data) if number == "7541" else xml_items(data, number)
        for key, kind in items:
            rows.append((number + ":" + key, family, kind))
    for e in sorted(json.loads((folder / "errata.json").read_bytes()),
                    key=lambda e: int(e["errata_id"])):
        n = e["doc-id"].removeprefix("RFC")
        if n not in FAMILIES:
            continue
        key = n + ":EID" + e["errata_id"]
        digest = hashlib.sha256(json.dumps(e, sort_keys=True).encode()).hexdigest()
        pins.append(digest + "  " + key)
        kind = " ".join(("erratum", e["errata_status_code"], e["errata_type_code"],
                         " ".join((e["section"] or "-").split()) or "-"))
        rows.append((key, FAMILIES[n], kind))
    index = "source\tfamily\tkind\n" + "".join("\t".join(row) + "\n" for row in rows)
    pins.append(hashlib.sha256(index.encode()).hexdigest() + "  inventory.tsv")
    return {"sources.sha256": "\n".join(pins) + "\n",
            "inventory.tsv": index}


def linked_rows():
    for path in [BASE / "links.tsv", *sorted(BASE.glob("*-links.tsv"))]:
        lines = path.read_text().splitlines()
        if not lines or lines[0] != "source\tkind\tdeclarations":
            raise ValueError(f"bad header: {path}")
        yield from lines[1:]


# Only editorial locations known not to define protocol behavior.
# Never use this classification for keyword positions or errata.
BACK_MATTER = {"9110": "cde", "9111": "cde", "9112": "def",
               "9113": "cde", "9114": "bcd", "9204": "de"}


def editorial(key):
    number, anchor = key.split(":")
    if number == "9114" and anchor == "section-2.1":
        return True  # Document organization
    if number == "9110" and anchor in ("section-1.1", "section-1.2", "section-1.4"):
        return True  # Purpose, history and list of superseded documents
    if number == "7541":
        return anchor in ("section-1.2", "section-8", "section-8.1", "section-8.2")
    if anchor in ("section-boilerplate.1", "section-boilerplate.2", "section-toc.1"):
        return True
    if number in ("9111", "9112") and anchor == "section-1.1":
        return True
    return anchor in {"section-appendix." + c for c in BACK_MATTER[number]}


def validate(*, report=False, pending=False, require=()):
    checksum = hashlib.sha256((BASE / "inventory.tsv").read_bytes()).hexdigest()
    if (BASE / "sources.sha256").read_text().splitlines()[-1] != checksum + "  inventory.tsv":
        raise ValueError("inventory differs from source extraction")
    ids = {}
    totals = collections.Counter()
    for line in (BASE / "inventory.tsv").read_text().splitlines()[1:]:
        key, family, kind = line.split("\t")
        n, anchor = key.split(":")
        if not anchor or family != FAMILIES[n] or key in ids:
            raise ValueError(key)
        ids[key] = kind
        category = kind.split()[0] if not WORD.fullmatch(kind) else "keyword"
        if category not in ("keyword", "term", "section", "erratum"):
            raise ValueError(kind)
        totals[category] += 1
    reviewed = set()
    declarations = set()
    sources = {}
    for line in linked_rows():
        key, expected, names = line.split("\t")
        if key in reviewed or ids.get(key) != expected or expected == "term":
            raise ValueError(key)
        reviewed.add(key)
        for name in names.split(","):
            module, ident = name.split(".")
            if not re.fullmatch(r"HF\w+", module) or not re.fullmatch(r"\w+", ident):
                raise ValueError(name)
            if module not in sources:
                sources[module] = (ROOT / "theories" / (module + ".v")).read_text()
            src = sources[module]
            declarations.add(name)
            if not re.search(r"^(?:Definition|Theorem|Lemma|Record|Inductive|Example|Fixpoint|Corollary) "
                             + ident + r"\b", src, re.M):
                raise ValueError("missing declaration " + name)
    counts = collections.defaultdict(collections.Counter)
    gaps = []
    for key, kind in ids.items():
        if kind == "term":
            continue
        family = key.split(":")[0]
        category = kind.split()[0] if not WORD.fullmatch(kind) else "keyword"
        if category == "section" and editorial(key):
            if key in reviewed:
                raise ValueError("editorial section linked to protocol: " + key)
            counts[family]["editorial"] += 1
            continue
        counts[family][category] += 1
        if key in reviewed:
            counts[family][category + "_linked"] += 1
        else:
            gaps.append((key, kind, category))
    if report:
        print("RFC\tkeywords\terrata\tsections\teditorial")
        for n in sorted(counts):
            row = counts[n]
            print(n, *(f"{row[k + '_linked']}/{row[k]}" for k in
                       ("keyword", "erratum", "section")), row["editorial"], sep="\t")
    if pending:
        for key, kind, _ in gaps:
            print(key, kind, sep="\t")
    missed = [key for key, _, category in gaps if category in require]
    if missed:
        raise ValueError(f"{len(missed)} required mappings missing, first: {missed[0]}")
    print(dict(totals), "linked:", len(reviewed),
          "editorial:", sum(c["editorial"] for c in counts.values()),
          "pending:", len(gaps))
    return declarations


def rocq_file(declarations):
    modules = sorted({n.split(".")[0] for n in declarations})
    return ("From FvHttp Require " + " ".join(modules) + ".\n" +
            "".join(f"Check {name}.\n" for name in sorted(declarations)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, help="verify against downloaded originals")
    parser.add_argument("--write", action="store_true", help="refresh after source review")
    parser.add_argument("--report", action="store_true", help="break down by RFC and source kind")
    parser.add_argument("--pending", action="store_true", help="list locations needing review")
    parser.add_argument("--require", action="append", default=[],
                        choices=["keyword", "erratum", "section"],
                        help="fail on unlinked non-editorial locations of this kind")
    parser.add_argument("--rocq", type=Path, help="write type checks for referenced declarations")
    args = parser.parse_args()
    if args.write and not args.sources:
        parser.error("--write requires --sources")
    if args.sources:
        static_tables(args.sources)
        for filename, data in inventory(args.sources).items():
            path = BASE / filename
            if args.write:
                path.write_text(data)
            elif path.read_text() != data:
                parser.error("source drift: " + filename)
    declarations = validate(report=args.report, pending=args.pending, require=args.require)
    if args.rocq:
        with args.rocq.open("x") as output:
            output.write(rocq_file(declarations))


if __name__ == "__main__":
    main()
