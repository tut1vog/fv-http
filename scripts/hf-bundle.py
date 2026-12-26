"""Create a fresh, reproducible HF-only source tree for independent implementers."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = runpy.run_path(str(ROOT / "scripts/hf-imports.py"))


def without_notes(text):
    """Preserve Rocq strings (including doubled quotes) and token boundaries."""
    out = []
    depth = i = 0
    quoted = False
    while i < len(text):
        if text[i] == '"':
            if quoted and text.startswith('""', i):
                if not depth:
                    out.append('""')
                i += 2
                continue
            quoted = not quoted
        if not quoted and text.startswith("(*", i):
            depth += 1
            out.append(" ")
            i += 2
        elif not quoted and depth and text.startswith("*)", i):
            depth -= 1
            i += 2
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    if depth or quoted:
        raise ValueError("unterminated comment or string")
    return "\n".join(line.rstrip() for line in "".join(out).split("\n"))


def sources():
    files = {name: (ROOT / name).read_bytes() for name in ("dune-project", "theories/dune")}
    todo = {p.stem for p in (ROOT / "theories").glob("HF*.v")}
    permitted = todo | IMPORTS["ALLOWED"]
    while todo:
        module = todo.pop()
        if not re.fullmatch(r"\w+", module) or module not in permitted:
            raise ValueError("outside HF layer: " + module)
        name = "theories/" + module + ".v"
        if name in files:
            continue
        body = without_notes((ROOT / name).read_text())
        files[name] = body.encode()
        for match in IMPORTS["hs"].SENTENCE.finditer(body):
            todo.update(match[1].split())
    files["SHA256SUMS"] = "".join(
        f"{sha256(files[name]).hexdigest()}  {name}\n" for name in sorted(files)
    ).encode()
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    dest = args.directory
    files = sources()
    if args.verify:
        found = set()
        for f in dest.rglob("*"):
            if f.is_symlink():
                parser.error("symlink: " + str(f))
            if f.is_file():
                found.add(f.relative_to(dest).as_posix())
        if found != set(files):
            parser.error("different file list: " + str(sorted(found ^ set(files))))
        for name, data in files.items():
            if (dest / name).read_bytes() != data:
                parser.error("different content: " + name)
    else:
        dest.mkdir()
        (dest / "theories").mkdir()
        for name, data in files.items():
            (dest / name).write_bytes(data)
    print(len(files) - 3, "modules", sha256(files["SHA256SUMS"]).hexdigest())


if __name__ == "__main__":
    main()
