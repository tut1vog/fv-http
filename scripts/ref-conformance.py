#!/usr/bin/env python3
"""The answer of the reference implementation to HF's role entry list.

ref/CONFORMANCE.md must give a verdict on every name of
docs/hf-role-entry.md, in a table row or in the lists of names that do not
apply, and nothing else may be called an entry there.  With --rocq the REF
declarations that it and ref/TRUST.md cite, and the statement of the main
theorem, become `Check` commands (scripts/check-ref.sh).
"""
import argparse
import importlib.util
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIST = ROOT / "docs/hf-role-entry.md"
ANSWER = ROOT / "ref/CONFORMANCE.md"
CITING = (ANSWER, ROOT / "ref/TRUST.md")
VERDICTS = ("已证", "部分", "未证", "不适用", "环境")
STATEMENT = """From FvHttp Require RefHFConforms.
Check (@RefHFConforms.ref_conforms :
  forall Addr Cert (W : HFAuthority.world Addr Cert) ch o e,
    RefHFConforms.RefExec e -> RefHFConforms.Supported e ->
    RefHFConforms.EnvOK W ch o e -> RefHFConforms.HFConforms W ch o e)."""

spec = importlib.util.spec_from_file_location("hf_entries", ROOT / "scripts/hf-entries.py")
entries = importlib.util.module_from_spec(spec)
spec.loader.exec_module(entries)


def judged(text):
    """Names in the first cell of a table row -> its verdict; names in the
    paragraphs of the sections without a table -> None."""
    out = {}
    for line in text.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if line.startswith("|") and len(cells) == 3:
            for kind in entries.names(cells[0]):
                out.update({n: cells[1] for n in kind})
    for title, body in re.findall(r"^#{2,3} ([^\n]*)\n(.*?)(?=^#{2,3} |\Z)", text, flags=re.M | re.S):
        if re.match(r"(1\.4|5\.|6\.) ", title):
            for kind in entries.names(body):
                for n in kind:
                    out.setdefault(n, None)
    return out


def problems(listed, answer):
    wanted = {n for kind in entries.names(listed) for n in kind}
    given = judged(answer)
    found = [f"no verdict on {n}" for n in sorted(wanted - set(given))]
    found += [f"unknown verdict {v} on {n}" for n, v in sorted(given.items()) if v not in (None, *VERDICTS)]
    return found


def cited(text):
    return sorted({s for s in entries.spans(text) if re.fullmatch(r"Ref[A-Z]\w*\.[a-z_][\w']*", s)})


def self_test():
    listed = "`HFA.x` `HFA.y` `HFB`"
    good = "## 2. a\n| `HFA.x` | 已证 | `RefA.t` |\n## 5. b\n`HFA.y`、`HFB`\n"
    assert problems(listed, good) == []
    assert problems(listed, good.replace("`HFB`", "")) == ["no verdict on HFB"]
    assert problems(listed, good.replace("## 5. b", "## 3. b")) == ["no verdict on HFA.y", "no verdict on HFB"]
    assert problems(listed, good.replace("已证", "也许")) == ["unknown verdict 也许 on HFA.x"]
    # a name that only the explanation mentions has no verdict
    assert problems(listed + " `HFC.z`", good.replace("`RefA.t`", "`HFC.z`")) == ["no verdict on HFC.z"]
    assert cited(good) == ["RefA.t"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--rocq", help="write the Check commands to this file")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0
    answer = ANSWER.read_text(encoding="utf-8")
    names = sorted({n for f in CITING for n in cited(f.read_text(encoding="utf-8"))})
    found = problems(LIST.read_text(encoding="utf-8"), answer)
    for n in names:
        module, name = n.split(".")
        source = ROOT / f"theories/{module}.v"
        if not source.is_file() or not re.search(rf"\b(Theorem|Lemma|Corollary|Definition) {re.escape(name)}(?![\w'])", source.read_text(encoding="utf-8")):
            found.append(f"no declaration {n}")
    for line in found:
        print(f"error: ref/CONFORMANCE.md: {line}", file=sys.stderr)
    if found:
        return 1
    if args.rocq:
        modules = sorted({n.split(".")[0] for n in names})
        lines = [f"From FvHttp Require HFAuthority {' '.join(modules)}.", *(f"Check {n}." for n in names), STATEMENT]
        pathlib.Path(args.rocq).write_text("\n".join(lines) + "\n", encoding="utf-8")
    tally = list(judged(answer).values())
    print(f"ref-conformance: {len(tally)} names judged, " + ", ".join(f"{tally.count(v)} {v}" for v in VERDICTS) + f"; {len(names)} REF declarations cited")
    return 0


if __name__ == "__main__":
    sys.exit(main())
