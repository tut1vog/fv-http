"""Frozen Rocq inputs of the HF-VIII experiments, independent of Git history.

inputs.tar.xz holds one manifest for each snapshot (path and SHA-256) and
each distinct file once. The scripts that rebuild an experiment input take
their files from here, never from an old commit or from the working tree.

  extract NAME DIR   write a snapshot to a new or empty directory
  list               names, file counts
  verify             check every digest in the archive
  compare            compare with the commits themselves, where Git has them
  build              write the archive from the commits (done once)
"""
import argparse
from hashlib import sha256
import io
import lzma
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "inputs.tar.xz"
DIGEST = HERE / "inputs.sha256"
# The commit from which each input was taken. "accepted" is the version
# reviewed for HF-M2. It supplies the supplements handed out later.
COMMITS = {
    "streams": "feb81e37eaf56f122e22861ea7c2299a0d629e7c",
    "handoff": "ea894ffb335a6dd3e26082645cb96d9f06afb633",
    "cache": "92f3bfc41a7a9ece99509a9e2b04e54a3f44716d",
    "duplex": "8e79c6c80f643adfd0927eecb3b0424c551a5006",
    "flow": "a3ca129d41a8edb0f4dfda7c98ef3d75ed6a6e69",
    "authority": "bd9fca9c289faf70532e5d7c96759a89d86f41a7",
    "early": "093c76c12512d3c74effc30a9bebfbbfdf6b6e5d",
    "store": "d0946f416a82a275fd3e89874d7cc686ee64c049",
    "civil": "552d2b60b6933f34dd9830b8dc62408917809e42",
    "accepted": "99dac0b6f946cbaf7f8c4e0920f0e74f518e7177",
}
TOOLS = ("dune-project", "theories/dune", "scripts/hf-bundle.py",
         "scripts/hf-imports.py", "scripts/hs-imports.py")


def git(*args, data=None):
    return subprocess.run(("git", "-C", str(HERE), *args), input=data,
                          check=True, capture_output=True).stdout


def from_commit(commit):
    """The HF layer of one commit: path -> content."""
    listed = {}
    for line in git("ls-tree", "-r", "--full-tree", commit, "--", "theories", "scripts",
                    "dune-project").decode().splitlines():
        head, path = line.split("\t")
        listed[path] = head.split()[2]
    source = git("cat-file", "blob", listed["scripts/hf-imports.py"]).decode()
    allowed = set(re.search(r'ALLOWED = set\("""(.*?)"""', source, re.S)[1].split())
    wanted = [p for p in listed if p in TOOLS or p.startswith("theories/") and p.endswith(".v")
              and (Path(p).stem.startswith("HF") or Path(p).stem in allowed)]
    raw = git("cat-file", "--batch", data="".join(listed[p] + "\n" for p in wanted).encode())
    files, at = {}, 0
    for path in wanted:
        end = raw.index(b"\n", at)
        size = int(raw[at:end].split()[2])
        files[path] = raw[end + 1:end + 1 + size]
        at = end + size + 2
    return files


def build():
    manifests, blobs = {}, {}
    for name, commit in COMMITS.items():
        rows = []
        for path, data in sorted(from_commit(commit).items()):
            digest = sha256(data).hexdigest()
            # Versions of one file lie side by side, which compresses well.
            blobs.setdefault(digest, (path, data))
            rows.append(f"{digest}  {path}\n")
        manifests[name] = "".join(rows).encode()
    members = [("manifests/" + n, d) for n, d in manifests.items()]
    members += [("files/" + digest, data) for digest, (path, data) in
                sorted(blobs.items(), key=lambda item: (item[1][0], item[0]))]
    out = io.BytesIO()
    with tarfile.open(fileobj=out, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name, data in members:
            info = tarfile.TarInfo(name)
            info.size = len(data)
            tar.addfile(info, io.BytesIO(data))
    ARCHIVE.write_bytes(lzma.compress(out.getvalue(), preset=9 | lzma.PRESET_EXTREME))
    DIGEST.write_text(sha256(ARCHIVE.read_bytes()).hexdigest() + "  inputs.tar.xz\n")


def load():
    """All snapshots, after checking the archive and every file in it."""
    raw = ARCHIVE.read_bytes()
    if sha256(raw).hexdigest() != DIGEST.read_text().split()[0]:
        raise SystemExit("frozen archive differs from inputs.sha256")
    members = {}
    with tarfile.open(fileobj=io.BytesIO(lzma.decompress(raw))) as tar:
        for info in tar:
            members[info.name] = tar.extractfile(info).read()
    snapshots = {}
    for name in COMMITS:
        files = {}
        for line in members["manifests/" + name].decode().splitlines():
            digest, path = line.split("  ")
            data = members["files/" + digest]
            if sha256(data).hexdigest() != digest:
                raise SystemExit("damaged file " + digest)
            if PurePosixPath(path).is_absolute() or ".." in PurePosixPath(path).parts:
                raise SystemExit("unexpected path " + path)
            files[path] = data
        snapshots[name] = files
    return snapshots


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("list", "verify", "compare", "build"):
        sub.add_parser(name)
    one = sub.add_parser("extract")
    one.add_argument("name", choices=COMMITS)
    one.add_argument("directory", type=Path)
    args = parser.parse_args()
    if args.command == "build":
        build()
    snapshots = load()
    if args.command == "extract":
        args.directory.mkdir(parents=True, exist_ok=True)
        if any(args.directory.iterdir()):
            parser.error("directory is not empty")
        for path, data in snapshots[args.name].items():
            target = args.directory / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    elif args.command == "compare":
        for name, commit in COMMITS.items():
            if from_commit(commit) != snapshots[name]:
                raise SystemExit(f"{name} differs from {commit}")
        print("the archive equals the commits")
    else:
        for name, files in snapshots.items():
            print(name, len(files), COMMITS[name])


if __name__ == "__main__":
    main()
