#!/usr/bin/env python3
"""The declarations named by the role entry list (docs/hf-role-entry.md).

Every `HFModule.name` in the list becomes a `Check` in a Rocq file, so a
renamed or removed entry fails scripts/check-hf.sh.  A bare `HFModule` must
be a file.  The four roles and the four questions of each must be there.
"""
import argparse
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIST = ROOT / "docs/hf-role-entry.md"
ROLES = ("客户端", "服务器", "代理", "网关")
QUESTIONS = ("必须组合的入口", "仅局部或回归使用", "合法的实现选择", "外部环境提供")


def spans(text):
    return re.findall(r"`([^`\n]+)`", text)


def names(text):
    """The qualified declarations and the bare modules, sorted."""
    qualified, modules = set(), set()
    for span in spans(text):
        if re.fullmatch(r"(?:HF\w+|Spec)\.[A-Za-z_][\w']*", span):
            qualified.add(span)
        elif re.fullmatch(r"HF\w+", span):
            modules.add(span)
    return sorted(qualified), sorted(modules)


def problems(text, exists):
    qualified, modules = names(text)
    found = [f"no module {m}" for m in
             sorted({q.split(".")[0] for q in qualified} | set(modules)) if not exists(m)]
    sections = {}
    for part in re.split(r"^## ", text, flags=re.M)[1:]:
        title, _, body = part.partition("\n")
        sections[title] = body
    for role in ROLES:
        body = [b for t, b in sections.items() if re.match(rf"\d+\. {role}", t)]
        if len(body) != 1:
            found.append(f"one section expected for {role}")
            continue
        for number, question in enumerate(QUESTIONS, 1):
            if f"**{number}. {question}**" not in body[0]:
                found.append(f"{role}: no answer to {question}")
    return found


def self_test():
    good = "".join(f"## {i}. {r}\n" + "".join(f"**{n}. {q}** `HFA.x`\n" for n, q in enumerate(QUESTIONS, 1))
                   for i, r in enumerate(ROLES, 2))
    assert problems(good, lambda m: True) == []
    assert problems(good, lambda m: False) == ["no module HFA"]
    assert len(problems(good.replace("**3. ", "**"), lambda m: True)) == 4
    assert problems(good.replace("## 5. 网关", "## 5. x"), lambda m: True) == ["one section expected for 网关"]
    assert names("`HFA.b'` `HFB` `Must` `HFA.b' c`") == (["HFA.b'"], ["HFB"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--rocq", help="write the Check commands to this file")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0
    text = LIST.read_text(encoding="utf-8")
    found = problems(text, lambda m: (ROOT / f"theories/{m}.v").is_file())
    for line in found:
        print(f"error: {LIST.relative_to(ROOT)}: {line}", file=sys.stderr)
    if found:
        return 1
    qualified, modules = names(text)
    if args.rocq:
        used = sorted({q.split(".")[0] for q in qualified} | set(modules))
        lines = [f"From FvHttp Require {' '.join(used)}."] + [f"Check {q}." for q in qualified]
        pathlib.Path(args.rocq).write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"hf-entries: {len(qualified)} entries in {LIST.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
