#!/usr/bin/env python3
"""Differential run: send every payload to every target, compare the request
streams they report, and check each against the spec.

For a payload, a target's *stream* is the list of requests it echoed back
(method, target, version, body) before it stopped (closed, rejected or went
quiet).  `fvh_explain` gives, for each of the 512 profiles, the stream the
spec produces; a target's stream is *explained* by the profiles that produce
exactly it.  A stream no profile produces is a spec bug, an implementation
bug, or one of the documented approximations: each such case is triaged by
hand.

Usage: run.py [--targets name=port,...] [--out DIR]
"""
import argparse, base64, json, os, socket, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from payloads import PAYLOADS  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXPLAIN = os.path.join(ROOT, "_build/default/garden/fvh_explain.exe")
FLAGS = ["bare_lf_start", "bare_lf_fields", "bare_lf_trailer", "skip_leading_empty",
         "lenient_request_line", "consume_ws_lines", "unfold_obs_fold_fields",
         "unfold_obs_fold_trailer", "te_with_cl", "cl_duplicates", "te_in_http10",
         "other_codings"]
DEFAULT_TARGETS = "fvh-strict=8001,fvh-lenient=8002,nginx=8010,node=8011,go=8012,hyper=8013,gunicorn=8014"


def exchange(port: int, payload: bytes, quiet=0.6, total=4.0) -> bytes:
    s = socket.create_connection(("127.0.0.1", port), timeout=total)
    s.sendall(payload)
    s.settimeout(quiet)
    out, start = b"", time.time()
    while time.time() - start < total:
        try:
            d = s.recv(65536)
        except (socket.timeout, ConnectionResetError):
            break
        if not d:
            break
        out += d
    s.close()
    return out


def parse_responses(raw: bytes):
    """Split a byte stream into (status, body) responses."""
    res = []
    while raw:
        head, sep, rest = raw.partition(b"\r\n\r\n")
        if not sep:
            break
        lines = head.split(b"\r\n")
        try:
            status = int(lines[0].split()[1])
        except (IndexError, ValueError):
            break
        hdrs = {}
        for ln in lines[1:]:
            k, _, v = ln.partition(b":")
            hdrs[k.strip().lower()] = v.strip()
        if hdrs.get(b"transfer-encoding", b"").lower() == b"chunked":
            body = b""
            while True:
                size_line, _, rest = rest.partition(b"\r\n")
                n = int(size_line.split(b";")[0] or b"0", 16)
                if n == 0:
                    _, _, rest = rest.partition(b"\r\n")
                    break
                body, rest = body + rest[:n], rest[n + 2:]
        elif b"content-length" in hdrs:
            n = int(hdrs[b"content-length"])
            body, rest = rest[:n], rest[n:]
        else:
            body, rest = rest, b""
        res.append((status, body))
        raw = rest
    return res


def stream_of(raw: bytes):
    reqs = []
    for status, body in parse_responses(raw):
        if status != 200:
            break
        try:
            j = json.loads(body)
        except ValueError:
            break
        ver = base64.b64decode(j["version"]).strip()  # nginx/PHP pads it
        if ver.startswith(b"HTTP/"):
            ver = ver[5:]
        reqs.append([j["method"], j["uri"], base64.b64encode(ver).decode(), j["body"]])
    return reqs


def classify(stream, outcomes):
    """match: some profile produces exactly this stream.
    early-stop: the stream is a proper prefix of some profile's stream (the
      target stopped sooner, e.g. a semantic reject; it framed nothing the
      spec would frame differently).
    divergent: neither; the target framed a request no profile frames.
    error: the target could not be reached."""
    if stream is None:
        return "error", []
    exact = next((o["profiles"] for o in outcomes if o["requests"] == stream), None)
    if exact is not None:
        return "match", exact
    pre = sorted({p for o in outcomes if len(o["requests"]) > len(stream)
                  and o["requests"][:len(stream)] == stream for p in o["profiles"]})
    if pre:
        return "early-stop", pre
    return "divergent", []


MARK = {"match": "✓", "early-stop": "◐", "divergent": "✗", "error": "?"}


def explain(payload: bytes):
    out = subprocess.run([EXPLAIN], input=payload, capture_output=True, check=True).stdout
    return [json.loads(l) for l in out.splitlines()]


def show(stream):
    def d(x):
        return base64.b64decode(x).decode("latin1")
    return " | ".join(f"{d(m)} {d(u)} {d(v)} body={d(b)!r}" for m, u, v, b in stream) or "(none)"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--targets", default=DEFAULT_TARGETS)
    ap.add_argument("--out", default=os.path.join(ROOT, "diff/results"))
    ap.add_argument("--lean-pc", metavar="HTTPHEAD",
                    help="also compare the Proven-Commons/http Lean parser (path to its httphead binary)")
    args = ap.parse_args()
    targets = [(n, int(p)) for n, p in (t.split("=") for t in args.targets.split(","))]
    os.makedirs(args.out, exist_ok=True)
    offline = {}
    if args.lean_pc:
        from lean_pc import LeanPC
        offline["lean-pc"] = LeanPC(args.lean_pc)

    results = []
    for name, payload in PAYLOADS:
        outcomes = explain(payload)
        row = {"payload": name, "raw": payload.decode("latin1"), "spec": outcomes, "targets": {}}
        for tname, port in targets:
            try:
                st = stream_of(exchange(port, payload))
            except OSError as e:
                st = None
                print(f"{tname} {name}: {e}", file=sys.stderr)
            cls, ps = classify(st, outcomes)
            row["targets"][tname] = {"stream": st, "class": cls,
                                     "profiles": ps if cls == "match" else []}
        for tname, tgt in offline.items():
            st = tgt.stream(payload)
            cls, ps = classify(st, outcomes)
            row["targets"][tname] = {"stream": st, "class": cls,
                                     "profiles": ps if cls == "match" else []}
        results.append(row)
        print(name, " ".join(f"{t}:{r['class']}" for t, r in row["targets"].items()))

    with open(os.path.join(args.out, "results.json"), "w") as f:
        json.dump(results, f, indent=1)
    write_report(results, [t for t, _ in targets] + list(offline), os.path.join(args.out, "report.md"))


def write_report(results, tnames, path):
    lines = ["# Differential results", "",
             "Each cell: number of requests the target framed, then ✓ (some profile of the spec produces exactly that stream), ◐ (early stop: a proper prefix of some profile's stream), ✗ (divergent: no profile frames it this way) or ? (unreachable).", ""]
    lines.append("| payload | " + " | ".join(tnames) + " |")
    lines.append("| --- | " + " | ".join("---" for _ in tnames) + " |")
    for r in results:
        cells = []
        for t in tnames:
            tr = r["targets"][t]
            n = "?" if tr["stream"] is None else str(len(tr["stream"]))
            cells.append(f"{n} {MARK[tr['class']]}")
        lines.append(f"| {r['payload']} | " + " | ".join(cells) + " |")

    lines += ["", "## Inferred profiles", "",
              "For each target: how its streams classify, and the fixed profile that explains the most payloads exactly.", ""]
    for t in tnames:
        # Best fixed profile: the one that explains the most payloads exactly.
        score = [sum(p in r["targets"][t]["profiles"] for r in results) for p in range(512)]
        best = max(score)
        bests = [p for p in range(512) if score[p] == best]
        bflags = []
        for i, f in enumerate(FLAGS):
            vals = {bool(p >> i & 1) for p in bests}
            bflags.append(f"{f}={'any' if len(vals) == 2 else ('on' if True in vals else 'off')}")
        missed = [r["payload"] for r in results
                  if r["targets"][t]["class"] == "match" and bests[0] not in r["targets"][t]["profiles"]]
        counts = {c: sum(r["targets"][t]["class"] == c for r in results) for c in MARK}
        lines.append(f"- **{t}**: {counts['match']} match, {counts['early-stop']} early stop, "
                     f"{counts['divergent']} divergent")
        lines.append(f"  - best fixed profile explains {best}/{len(results)} payloads "
                     f"({len(bests)} such profiles): " + ", ".join(bflags))
        if missed:
            lines.append(f"  - matched by some profile, but not the best one: {', '.join(missed)}")
        for c in ("divergent", "early-stop"):
            names = [r["payload"] for r in results if r["targets"][t]["class"] == c]
            if names:
                lines.append(f"  - {c}: {', '.join(names)}")

    lines += ["", "## Streams no profile produces exactly", ""]
    for r in results:
        bad = [t for t in tnames if r["targets"][t]["class"] != "match"]
        if not bad:
            continue
        lines.append(f"### {r['payload']}")
        lines.append("```")
        lines.append(repr(r["raw"].encode("latin1")))
        lines.append("```")
        for o in r["spec"]:
            lines.append(f"- spec ({len(o['profiles'])} profiles): {show(o['requests'])}")
        for t in bad:
            lines.append(f"- **{t}** ({r['targets'][t]['class']}): {show(r['targets'][t]['stream'] or [])}")
        lines.append("")
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
