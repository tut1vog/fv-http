"""Check role-level reviews against the HF trace. Never infer compliance."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import re
import runpy

TRACE = runpy.run_path(str(Path(__file__).with_name("hf-trace.py")))
COLUMNS = "source\trole\twhen\trule\tstatus\tdeclaration\tnote"
STATUSES = ("checked", "partial", "gap", "context")


def read_reviews(folder, links):
    rows = defaultdict(list)
    seen = {}
    for path in sorted(folder.glob("*.tsv")):
        lines = path.read_text().splitlines()
        if not lines or lines[0] != COLUMNS or len(lines) == 1:
            raise ValueError(f"{path}: missing header or data")
        for n, line in enumerate(lines[1:], 2):
            pos = f"{path}:{n}"
            parts = line.split("\t")
            if len(parts) != 7 or any(not x or x != x.strip() for x in parts):
                raise ValueError(f"{pos}: expected seven nonempty trimmed columns")
            key, role, when, rule, status, name, note = parts
            if key not in links or not path.name.startswith(key.split(":")[0] + "-"):
                raise ValueError(f"{pos}: source {key}")
            if not re.fullmatch(r"[a-z][a-z0-9-]*", role) or status not in STATUSES:
                raise ValueError(f"{pos}: role or status")
            kind, names = links[key]
            if name not in names:
                raise ValueError(f"{pos}: {name} not linked to {key}")
            if status == "context" and kind != "section":
                raise ValueError(f"{pos}: requirement classified as context")
            identity = key, role, when, rule
            if identity in seen:
                raise ValueError(f"{pos}: duplicate rule from {seen[identity]}")
            seen[identity] = pos
            rows[key].append((role, when, rule, status, name, note))
    return rows


def check(links, rows, required, show_open=False, strict=False, no_gaps=False):
    failures = []
    for number in sorted({key.split(":")[0] for key in links}):
        keys = sorted(k for k in links if k.startswith(number + ":"))
        missing = [k for k in keys if not rows.get(k)]
        counts = Counter()
        for key in keys:
            for row in rows.get(key, ()):
                counts[row[3]] += 1
                if show_open and row[3] in ("partial", "gap"):
                    print(key, *row, sep="\t")
        print(number, f"positions {len(keys) - len(missing)}/{len(keys)}",
              "rows", *(f"{s}={counts[s]}" for s in STATUSES))
        if missing and (number in required or strict):
            failures.append(f"{number}: {len(missing)} unreviewed including {missing[0]}")
        if no_gaps and not strict and counts["gap"]:
            failures.append(f"{number}: {counts['gap']} rules missing corresponding behavior")
        if strict and (counts["partial"] or counts["gap"]):
            failures.append(f"{number}: open rules")
    return failures


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require", action="append", choices=TRACE["FAMILIES"], default=[])
    parser.add_argument("--open", action="store_true")
    parser.add_argument("--no-gaps", action="store_true", help="fail on gaps, report partial rows")
    parser.add_argument("--strict", action="store_true", help="require all RFCs and no open rows")
    args = parser.parse_args()
    TRACE["validate"](require=("keyword", "section", "erratum"))
    links = {key: (kind, names.split(",")) for key, kind, names in
             (line.split("\t") for line in TRACE["linked_rows"]())}
    reviews = read_reviews(TRACE["BASE"] / "review", links)
    errors = check(links, reviews, args.require, args.open, args.strict, args.no_gaps)
    if errors:
        raise SystemExit("\n".join(errors))
