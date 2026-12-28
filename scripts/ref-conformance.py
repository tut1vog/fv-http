#!/usr/bin/env python3
"""The answer of the reference implementation to HF's role entry list.

ref/CONFORMANCE.md must give a verdict on every name of
docs/hf-role-entry.md, in a table row or in the lists of names that do not
apply, and nothing else may be called an entry there.  The main theorem is
about the proved entries only; section 7 lists the others that apply, and
must have exactly the names judged 部分 or 未证, and section 8 those
judged 条件.  With --rocq the REF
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
CITING = (ANSWER, ROOT / "ref/TRUST.md", ROOT / "ref/ACCEPTANCE.md")
VERDICTS = ("已证", "条件", "部分", "未证", "不适用", "环境")
OPEN = ("部分", "未证")
STATEMENT = """From Stdlib Require List.
From FvHttp Require RefHFConforms RefH2Pair RefH2Closed RefH2Support RefH2Ex RefH3Run RefH3Safe RefH3Speak RefH3Pair RefH3Closed RefH3Wide RefH3Life RefH3Through RefH3Acts RefFinal.
Check (@RefHFConforms.ref_conforms :
  forall Addr Cert (W : HFAuthority.world Addr Cert) ch o h2c e,
    RefHFConforms.RefExec e -> ~ RefHFConforms.Aborted e ->
    RefHFConforms.EnvOK W ch o h2c e -> RefHFConforms.ProvedConformance W ch o h2c e).
Check (RefHFConforms.ref_aborts :
  forall e, RefHFConforms.RefExec e -> RefHFConforms.Aborted e ->
    RefHFConforms.PermittedAbort e).
Check (@RefHFConforms.http2_conforms :
  forall Addr Cert (W : HFAuthority.world Addr Cert) ch o h2c m0 t m,
    let e := RefHFConforms.Mux2 m0 t m in
    RefHFConforms.RefExec e -> RefHFConforms.EnvOK W ch o h2c e ->
    RefHFConforms.ProvedConformance W ch o h2c e /\\
    (RefHFConforms.Aborted e -> RefHFConforms.PermittedAbort e)).
Check (@RefHFConforms.http2_closed :
  forall Addr Cert (W : HFAuthority.world Addr Cert) ch o h2c jobs c0 s0,
    RefH2Run.mux_client jobs = Some c0 -> RefH2Run.mux_server = Some s0 ->
    (forall cuts z c s, RefH2Pair.closed cuts c0 s0 z c s ->
      let mine := RefHFConforms.Mux2 c0 (RefH2Pair.by_side HFH2Control.Client z) c in
      let theirs := RefHFConforms.Mux2 s0 (RefH2Pair.by_side HFH2Control.Server z) s in
      (RefHFConforms.EnvOK W ch o h2c mine -> RefHFConforms.ProvedConformance W ch o h2c mine) /\\
      RefHFConforms.ProvedConformance W ch o h2c theirs /\\
      ~ RefHFConforms.Aborted mine /\\ ~ RefHFConforms.Aborted theirs /\\ RefH2Closed.Closed2 jobs z c s) /\\
    (forall z c s, RefH2Pair.closed false c0 s0 z c s ->
      Acc (fun y x => RefH2Closed.onward false x y) (z,c,s) /\\
      ((exists y, RefH2Closed.onward false (z,c,s) y) \\/ RefH2Closed.finished jobs z c s))).
Check (RefH2Support.support : RefH2Ex.support_duty).
Check (@RefHFConforms.http3_conforms :
  forall Addr Cert (W : HFAuthority.world Addr Cert) ch o h2c c0 t c,
    let e := RefHFConforms.Quic3 c0 t c in
    RefHFConforms.RefExec e -> RefHFConforms.EnvOK W ch o h2c e ->
    RefHFConforms.ProvedConformance W ch o h2c e /\\
    (RefHFConforms.Aborted e -> RefHFConforms.PermittedAbort e)).
Check (@RefHFConforms.http3_closed :
  forall Addr Cert (W : HFAuthority.world Addr Cert) ch o h2c here there jobs c0,
    let s0 := RefH3Run.conn3_server here in RefH3Run.conn3_client there jobs = Some c0 ->
    (forall cuts z c s, RefH3Pair.closed3 cuts c0 s0 z c s ->
      let mine := RefHFConforms.Quic3 c0 (RefH3Pair.of3 false z) c in
      let theirs := RefHFConforms.Quic3 s0 (RefH3Pair.of3 true z) s in
      (RefHFConforms.EnvOK W ch o h2c mine -> RefHFConforms.ProvedConformance W ch o h2c mine) /\\
      (RefHFConforms.EnvOK W ch o h2c theirs -> RefHFConforms.ProvedConformance W ch o h2c theirs) /\\
      ~ RefHFConforms.Aborted mine /\\ ~ RefHFConforms.Aborted theirs /\\
      RefH3Closed.Closed3 here there jobs c0 s0 z c s /\\ Acc (fun y x => RefH3Closed.onward3 cuts x y) (z,c,s)) /\\
    (forall z c s, RefH3Pair.closed3 false c0 s0 z c s ->
      (exists y, RefH3Closed.onward3 false (z,c,s) y) \\/ RefH3Closed.finished3 here there jobs z c s) /\\
    forall f, RefH3Closed.fair_schedule here c0 f -> exists n, let '(z,c,s) := f n in
      RefH3Pair.closed3 false c0 s0 z c s /\\ RefH3Closed.finished3 here there jobs z c s).
Check (@RefHFConforms.http3_wide :
  forall Addr Cert (W : HFAuthority.world Addr Cert) ch o h2c here there jobs c0,
    let s0 := RefH3Run.conn3_server here in RefH3Run.conn3_client there jobs = Some c0 ->
    (forall cuts z c s, RefH3Wide.wide3 cuts c0 s0 z c s ->
      let mine := RefHFConforms.Quic3 c0 (RefH3Pair.of3 false z) c in
      let theirs := RefHFConforms.Quic3 s0 (RefH3Pair.of3 true z) s in
      (RefHFConforms.EnvOK W ch o h2c mine -> RefHFConforms.ProvedConformance W ch o h2c mine) /\\
      (RefHFConforms.EnvOK W ch o h2c theirs -> RefHFConforms.ProvedConformance W ch o h2c theirs) /\\
      ~ RefHFConforms.Aborted mine /\\ ~ RefHFConforms.Aborted theirs /\\
      RefH3Life.Wide3 here there jobs c0 s0 z c s /\\ RefH3Through.all_moves z <= RefH3Through.wide_limit here there jobs) /\\
    (forall z c s, RefH3Wide.wide3 false c0 s0 z c s ->
      (exists y, RefH3Through.moved3 false (z,c,s) y) \\/ RefH3Through.finished_well here there jobs z c s) /\\
    (forall f, RefH3Through.wide_schedule here c0 f -> exists n, let '(z,c,s) := f n in
      RefH3Wide.wide3 false c0 s0 z c s /\\ RefH3Through.finished_well here there jobs z c s) /\\
    forall z c s k j, RefH3Wide.wide3 false c0 s0 z c s -> RefH3Run.c_life c = RefH3Run.Finished3 ->
      List.nth_error jobs k = Some j -> ~ RefH3Wide.cause z s (RefH3Safe.stream_of k) ->
      List.nth_error (RefH3Run.outcomes c) k = Some (RefH3Safe.stream_of k,RefH3Speak.right3 here there j)).
Check (@RefHFConforms.http3_dynamic :
  forall here there jobs c0 room wait,
    let s0 := RefH3Run.conn3_server here in RefH3Run.conn3_client there jobs = Some c0 ->
    (forall w, room w < RefH3Wire.vlimit /\\ wait w < RefH3Wire.vlimit) ->
    let cd := RefH3Dynamic.dyn3_open c0 (room false) (wait false) in
    let sd := RefH3Dynamic.dyn3_open s0 (room true) (wait true) in
    (forall cuts z c s, RefH3Twin.deep3 cuts cd sd z c s ->
      (forall w, RefH3Run.c_life (RefH3Dynamic.y_base c) <> RefH3Run.Failed3 w /\\ RefH3Run.c_life (RefH3Dynamic.y_base s) <> RefH3Run.Failed3 w) /\\
      (exists t, RefH3Finish.Deep3 here there jobs c0 room wait cuts z c s t /\\
        RefH3Life.Wide3 here there jobs c0 s0 t (RefH3Dynamic.y_base c) (RefH3Dynamic.y_base s)) /\\
      Acc (fun y x => RefH3Finish.brought3 cuts x y) (z,c,s)) /\\
    (forall z c s, RefH3Twin.deep3 false cd sd z c s ->
      (exists y, RefH3Finish.brought3 false (z,c,s) y) \\/ RefH3Finish.deep_well here there jobs c0 room wait z c s) /\\
    (forall z c s, RefH3Twin.deep3 false cd sd z c s -> exists z' c' s',
      RefH3Twin.deep3 false cd sd (app z z') c' s' /\\ RefH3Finish.deep_well here there jobs c0 room wait (app z z') c' s') /\\
    forall z c s k j, RefH3Twin.deep3 false cd sd z c s -> RefH3Run.c_life (RefH3Dynamic.y_base c) = RefH3Run.Finished3 ->
      List.nth_error jobs k = Some j -> ~ RefH3Finish.given_up z s (RefH3Safe.stream_of k) ->
      List.nth_error (RefH3Run.outcomes (RefH3Dynamic.y_base c)) k = Some (RefH3Safe.stream_of k,RefH3Speak.right3 here there j)).
Check (@RefHFConforms.http3_dynamic_fair :
  forall here there jobs c0 room wait f, RefH3Run.conn3_client there jobs = Some c0 ->
    (forall w, room w < RefH3Wire.vlimit /\\ wait w < RefH3Wire.vlimit) ->
    RefH3Fair.deep_schedule here c0 room wait f -> exists n, let '(z,c,s) := f n in
      RefH3Twin.deep3 false (RefH3Dynamic.dyn3_open c0 (room false) (wait false))
        (RefH3Dynamic.dyn3_open (RefH3Run.conn3_server here) (room true) (wait true)) z c s /\\
      RefH3Finish.deep_well here there jobs c0 room wait z c s /\\
      forall k j, List.nth_error jobs k = Some j -> ~ RefH3Finish.given_up z s (RefH3Safe.stream_of k) ->
        List.nth_error (RefH3Run.outcomes (RefH3Dynamic.y_base c)) k = Some (RefH3Safe.stream_of k,RefH3Speak.right3 here there j)).
Check (@RefHFConforms.http3_dynamic_conforms :
  forall Addr Cert (W : HFAuthority.world Addr Cert) ch o h2c c0 room wait T y,
    RefH3Run.opened3 c0 -> RefH3Lone.lone (RefH3Dynamic.dyn3_open c0 room wait) T y ->
    exists t c, let e := RefHFConforms.Quic3 c0 t c in
      RefH3Any.Dynamic3 c0 room wait T y t c /\\ RefHFConforms.RefExec e /\\
      (RefHFConforms.EnvOK W ch o h2c e -> RefHFConforms.ProvedConformance W ch o h2c e) /\\
      (RefHFConforms.Aborted e -> RefHFConforms.PermittedAbort e) /\\
      (RefHFConforms.EnvOK W ch o h2c e -> RefH3Run.c_server c0 = false ->
        forall id, HFH3Transport.identifiers HFH3Control.AtClient HFH3Transport.Bidi id ->
        RefH3Safe.sent (RefH3Safe.acts3 T) id <> nil ->
        exists k j cap l, id = RefH3Safe.stream_of k /\\ List.nth_error (RefH3Run.c_jobs c0) k = Some j /\\
          RefH3Conform.asked3 (RefH3Safe.acts3 t) (RefH3Run.c_name c0) k j /\\
          RefAim.request_origin (RefH3App.ask3 (RefH3Run.c_name c0) j) = Some o /\\
          RefH3Writes.restates cap l id (RefH3Safe.sent (RefH3Safe.acts3 t) id) (RefH3Safe.sent (RefH3Safe.acts3 T) id)) /\\
      forall w, RefH3Run.c_life (RefH3Dynamic.y_base y) = RefH3Run.Failed3 w ->
        RefH3Fault.blame3 w <> RefH3Fault.OfThisSide /\\
        (RefH3Tried.modest (RefH3Dynamic.y_in y) -> RefH3Any.Given_up c0 room wait T y w)).
Check (@RefFinal.reference_conforms :
  forall Addr Cert (W : HFAuthority.world Addr Cert) ch o h2c,
    (forall e, RefHFConforms.RefExec e ->
      (RefHFConforms.EnvOK W ch o h2c e -> RefHFConforms.ProvedConformance W ch o h2c e) /\\
      (RefHFConforms.Aborted e -> RefHFConforms.PermittedAbort e)) /\\
    (forall c0 room wait T y, RefH3Run.opened3 c0 -> RefH3Lone.lone (RefH3Dynamic.dyn3_open c0 room wait) T y ->
      exists t c, RefH3Any.Dynamic3 c0 room wait T y t c /\\ RefHFConforms.RefExec (RefHFConforms.Quic3 c0 t c) /\\
        forall w, RefH3Run.c_life (RefH3Dynamic.y_base y) = RefH3Run.Failed3 w ->
          RefH3Fault.blame3 w <> RefH3Fault.OfThisSide /\\
          (RefH3Tried.modest (RefH3Dynamic.y_in y) -> RefH3Any.Given_up c0 room wait T y w)) /\\
    forall a, RefFinal.Assembled a -> List.Forall (fun e => RefHFConforms.RefExec e /\\ ~ RefHFConforms.Aborted e /\\
      (RefHFConforms.EnvOK W ch o h2c e -> RefHFConforms.ProvedConformance W ch o h2c e)) (RefFinal.parties a)).
Check (RefFinal.flows_kept : forall a, RefFinal.Assembled a ->
  match a with RefFinal.Pair3 _ _ _ _ _ z _ _ | RefFinal.Tables3 _ _ _ _ _ _ _ z _ _ _ => RefFinal.follows z | _ => True end).
Check (RefFinal.tables_meet : forall cuts here there jobs c0 room wait T c s t w,
  RefFinal.Assembled (RefFinal.Tables3 cuts here there jobs c0 room wait T c s t) ->
  exists e x fb due, RefH3Joint.joined (room (negb w)) (wait (negb w)) e x fb
      (RefH3Mind.m_dec (RefH3Dynamic.y_in (if w then c else s))) due /\\
    RefH3Link.stands (room (negb w)) (wait (negb w)) (RefH3Dynamic.y_enc (if w then s else c)) e).
Check (RefH3Acts.connects_refused : forall c0 t c id, RefH3Run.opened3 c0 -> RefH3Run.runs3 c0 t c -> RefH3Run.c_server c = true ->
  (exists l h, RefH3Mind.lane_of (RefH3Mind.m_lanes (RefH3Run.c_in c)) id = Some l /\\ RefH3Mind.whole l = true /\\
    RefH3Run.head_of l = Some h /\\ RefH2App.is_connect h = true /\\
    ~ HFH3Message.initial_request HFH3Fields.unextended RefH3Message.nohop RefH3Message.noweb Grammar.s_CONNECT h) ->
  List.In (RefH3Run.H3Drop id RefH3Run.malformed_code) (RefH3Safe.acts3 t) /\\ RefH3Run.replied c id = false).
Check (eq_refl : RefH3Run.malformed_code = 270).
Check (RefHFConforms.ref_lives : forall e, RefHFConforms.RefExec e ->
  RefHFConforms.SupportedInput e -> ~ RefHFConforms.Aborted e)."""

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
    section = re.search(r"^## 7\. [^\n]*\n(.*?)(?=^## |\Z)", answer, flags=re.M | re.S)
    still = [n for kind in entries.names(section[1] if section else "") for n in kind if n != "ProvedConformance"]
    due = {n for n, v in given.items() if v in OPEN}
    found += [f"{n} applies and is not proved, but section 7 does not list it" for n in sorted(due - set(still))]
    found += [f"section 7 lists {n}, whose verdict is {given.get(n)}" for n in sorted(set(still) - due)]
    section = re.search(r"^## 8\. [^\n]*\n(.*?)(?=^## |\Z)", answer, flags=re.M | re.S)
    under = {n for kind in entries.names(section[1] if section else "") for n in kind} & set(given)
    due = {n for n, v in given.items() if v == "条件"}
    found += [f"{n} holds on a condition, but section 8 does not give it" for n in sorted(due - under)]
    found += [f"section 8 gives a condition for {n}, whose verdict is {given[n]}" for n in sorted(under - due)]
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
    # what applies and is not proved is listed, and nothing else
    open_ = good.replace("已证", "部分")
    assert problems(listed, open_) == ["HFA.x applies and is not proved, but section 7 does not list it"]
    assert problems(listed, open_ + "## 7. c\n`HFA.x`\n") == []
    assert problems(listed, good + "## 7. c\n`HFA.x`\n") == ["section 7 lists HFA.x, whose verdict is 已证"]
    # so is what holds on a condition only
    on = good.replace("已证", "条件")
    assert problems(listed, on) == ["HFA.x holds on a condition, but section 8 does not give it"]
    assert problems(listed, on + "## 8. d\n`HFA.x` needs `HFD.z`\n") == []
    assert problems(listed, good + "## 8. d\n`HFA.x`\n") == ["section 8 gives a condition for HFA.x, whose verdict is 已证"]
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
        if not source.is_file() or not re.search(rf"\b(Theorem|Lemma|Corollary|Definition|Inductive) {re.escape(name)}(?![\w'])", source.read_text(encoding="utf-8")):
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
