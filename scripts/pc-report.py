#!/usr/bin/env python3
"""PC118, PC120: generate the implementation conformance report.

Reads the implementation descriptors (implementations/*/pc-source/
impl.json), the composition list (docs/pc-compositions.json), the
evidence list (docs/pc-evidence.tsv) and the source audit tables, and
writes docs/pc-report.md:

- per implementation: the pinned source (repository, tag, commit), the
  build, configuration, input domain and run environment with the rows
  that carry them; the claim and its computed status; the rows it rests
  on by kind; the conditions it holds under (assumption rows), the open
  obligations, the manual trust boundary (review and difftest rows), the
  machine theorems; the source audit's size;
- per composition: the parts, the theorem and witness, the rows a
  composed row discharges, and the composed claim's rows by kind;
- PC120 cost: Rocq lines and theorems of the files the descriptor
  counts, tasks, source audit rows, evidence rows by kind;
- PC-F24: the rows each claim rests on are pcimpl.claim_closure's (deps,
  trust and premises, a discharged premise not followed): the same as
  docs/pc-evidence-graph.json; witnesses and auxiliary rows are listed
  apart and never counted as rested on;
- PC128: the observation (label, projection, projection rows,
  observation choices);
- PC129: per claim, the trusted base and the remaining premises, with
  the conclusions sorted by level: function-model consistency (machine
  rows about no versioned source), implementation-model conformance (the
  rows of the descriptor's or composition's theorems), source-level
  machine proofs (machine rows about a versioned source), and what is
  not machine (review, difftest, assumption, open).

Every line names a row id, a theorem, a file or a commit: nothing in the
report is not traceable to one of them.  The report only reads evidence
levels; it never sets one.

--check fails when docs/pc-report.md is not what the files give now.

--src is where the Rocq sources are (default --root; PC125).

usage: pc-report.py [--root DIR] [--src DIR] [--check]
"""
import argparse, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pcimpl  # noqa: E402

KIND_ORDER = ['machine', 'review', 'difftest', 'assumption', 'open']
KIND_ZH = {'machine': '机器证明', 'review': '人工审查', 'difftest': '经验检查', 'assumption': '前提', 'open': 'open'}


def cell(s):
    return s.replace('|', '\\|').replace('\n', ' ')


def rows_by_kind(ev, ids):
    out = {}
    for x in sorted(ids):
        if x in ev:
            out.setdefault(ev[x]['kind'], []).append(x)
    return out


def kind_table(ev, ids):
    bk = rows_by_kind(ev, ids)
    out = ['| 类别 | 行数 | 行 |', '| --- | --- | --- |']
    for k in KIND_ORDER:
        if k in bk:
            out.append(f'| {KIND_ZH[k]} | {len(bk[k])} | {" ".join(bk[k])} |')
    out.append(f'| 合计 | {sum(len(v) for k, v in bk.items() if k in KIND_ORDER)} | |')
    return out


def row_list(ev, ids, with_ref=False):
    out = []
    for x in ids:
        d = ev[x]
        ref = f'（{d["ref"]}）' if with_ref and d['ref'] != '-' else ''
        out.append(f'- `{x}`（{d["impl"]}，{d["edge"]}）{ref}：{cell(d["obligation"])}')
    return out or ['- 无']


def claim_sections(ev, bk):
    L = ['', '**适用条件（前提）：**', ''] + row_list(ev, bk.get('assumption', []), True)
    L += ['', '**开放义务：**', ''] + row_list(ev, bk.get('open', []))
    L += ['', '**人工信任边界（人工审查与经验检查）：**', ''] + \
        row_list(ev, bk.get('review', []) + bk.get('difftest', []), True)
    L += ['', '**机器证明：**', '']
    for x in bk.get('machine', []):
        L.append(f'- `{x}`（{ev[x]["audit"]}）：{" ".join("`" + r + "`" for r in pcimpl.lst(ev[x]["ref"]))}')
    return L


def audit_label(auds, a):
    """The audit of a machine row, from scripts/pcimpl.py audits (PC-F26)."""
    if a == 'closed':
        return '无公理（Print Assumptions：Closed under the global context）'
    au = auds.get(a) or auds.get(a.split(':', 1)[0] + ':*', {})
    where = au.get('file') or au.get('baseline') or '?'
    unit = f'，单元 {a.split(":", 1)[1]}' if au.get('id', '').endswith(':*') else ''
    return f'{au.get("text", a)}（{where}{unit}）'


def levels(ev, below, model_mods):
    """PC129: the machine rows a claim rests on, by level.  Source level:
    the audit is a VST or Clight one (the object is the Clight of the
    pinned source).  Implementation-model level: a closed theorem of the
    implementation model's module (descriptor evidence.impl_model) or of
    the composition theorem's module.  Otherwise function-model level
    (a theorem about handwritten models)."""
    lv = {'fm': [], 'im': [], 'src': []}
    for x in sorted(below):
        d = ev[x]
        if d['kind'] != 'machine':
            continue
        if d['audit'] != 'closed':
            lv['src'].append(x)
        elif {r.split('.')[0] for r in pcimpl.lst(d['ref'])} <= model_mods:
            lv['im'].append(x)
        else:
            lv['fm'].append(x)
    return lv


def tcb_sections(ev, below, model_mods, auds):
    bk = rows_by_kind(ev, below)
    lv = levels(ev, below, model_mods)
    L = ['', '**可信基与剩余假设（PC129）：**', '',
         '| 层次 | 行 |', '| --- | --- |',
         f'| 模型层（机器证明，对象是通用理论或手写模型） | {" ".join(lv["fm"]) or "无"} |',
         f'| 实现模型符合性（机器证明，对象是实现侧模型） | {" ".join(lv["im"]) or "无"} |',
         f'| 源码层机器证明（对象是固定版本的源码或其 Clight） | {" ".join(lv["src"]) or "无"} |',
         f'| 源码对应（人工审查） | {" ".join(bk.get("review", [])) or "无"} |',
         f'| 经验检查（difftest，只作源码可信性） | {" ".join(bk.get("difftest", [])) or "无"} |',
         f'| 显式前提 | {" ".join(bk.get("assumption", [])) or "无"} |',
         f'| 开放义务 | {" ".join(bk.get("open", [])) or "无"} |', '',
         '机器证明依赖的公理：']
    audits = {}
    for x in bk.get('machine', []):
        audits.setdefault(ev[x]['audit'], []).append(x)
    for a in sorted(audits):
        L.append(f'- {audit_label(auds, a)}：{" ".join(audits[a])}')
    L += ['', '源码层结论只在上表的人工审查、经验检查与显式前提成立时才是源码的结论；'
          '否则它是实现侧模型的结论。']
    return L


def support_sections(ev, cl):
    d = ev[cl]
    L = ['', '**非空性证据（不计入依赖）：**', '']
    L += row_list(ev, pcimpl.lst(d['witnesses']), True)
    L += ['', '**辅助证据（不计入依赖）：**', '']
    L += row_list(ev, pcimpl.lst(d['aux']), True)
    return L


def report(root, src=None):
    src = src or root
    method = os.path.relpath(os.path.join(src, 'docs', 'pc-method.md'), os.path.join(root, 'docs'))
    impls = pcimpl.load_impls(root)
    comps = pcimpl.load_compositions(root)
    ev = pcimpl.load_evidence(root)
    L = ['# PC 实现符合性报告（自动生成）', '',
         '<!-- 由 scripts/pc-report.py 从 implementations/*/pc-source/impl.json、docs/pc-compositions.json、'
         'docs/pc-evidence.tsv 与源码对应表生成；不要手改，改源文件后重新生成。 -->', '',
         '本报告只读取证据等级，不设定证据等级。每条结论都可以追溯到证据表的行号、定理名、源码版本或显式前提。'
         f'方法见 [`pc-method.md`]({method}#pc-iv-b)。', '']
    cost = []
    auds = pcimpl.audits(impls)
    for i in sorted(impls):
        d = impls[i]
        e, up, sa = d['evidence'], d['upstream'], d['source_audit']
        cl = e['claim']
        below = pcimpl.claim_closure(ev, cl)['full']
        bk = rows_by_kind(ev, below)
        ob = d.get('observation', {})
        L += [f'## {d["name"]} {d["version"]}', '',
              f'- 角色：{d["role"]}；语言：{d["language"]}；描述文件：`{d["_path"]}`',
              f'- 源码：{up["repo"]}，`{up["ref"]}`，提交 `{up["commit"]}`；获取：`{up["fetch"]}`；源码树变量 `{up["src_env"]}`',
              f'- 构建：{d["build"]["text"]}',
              f'- 配置：{d["config"]["text"]}（{" ".join(d["config"]["rows"]) or "无行"}）',
              f'- 输入域：{d["input_domain"]["text"]}（{" ".join(d["input_domain"]["rows"]) or "无行"}）',
              f'- 运行环境：{d["runtime"]["text"]}（{" ".join(d["runtime"]["rows"]) or "无行"}）',
              f'- 源码可信性：{d["trust"]["text"]}（{" ".join(d["trust"]["rows"]) or "无行"}）',
              f'- 模型链：实现侧 `{e["impl_model"]}` → 连接模型 `{e["conn_model"]}` → Profile `{e["profile"]}`；'
              f'证据 `{e["evidence_theorem"]}`，Profile 符合性 `{e["profile_theorem"]}`，非空见证 `{e["witness"]}`',
              '', f'### 结论 `{cl}`：{ev[cl]["status"]}', '',
              f'{cell(ev[cl]["obligation"])}（{ev[cl]["edge"]}）。依赖的 {len(below)} 行：', '']
        L += kind_table(ev, below) + claim_sections(ev, bk) + support_sections(ev, cl)
        L += tcb_sections(ev, below, {e['impl_model'].split('.')[0]}, auds)
        L += ['', f'**观察投影（PC128）：** 标签 `{ob.get("label")}`，投影 `{ob.get("projection")}`；'
              f'投影行 {" ".join(ob.get("projection_rows", [])) or "无"}，观察选择 {" ".join(ob.get("choice_rows", [])) or "无"}。'
              f'{ob.get("text", "")}']
        sm = pcimpl.source_rows(root, d)
        n_open = sum(1 for r in sm if r['corr'] == 'open')
        L += ['', f'**源码对应：** `{sa["dir"]}`，{len(sm)} 行源码（{n_open} 行 open），对到 `{sa["step"]}` 的构造子与 `{sa["init"]}`；'
              f'审计文档 [`{os.path.basename(sa["doc"])}`]({os.path.basename(sa["doc"])})；连接层行 {" ".join(sa["conn_rows"])} 不是机器证明。', '']
        lines, thms = pcimpl.rocq_size(src, e['rocq_files'])
        cost.append((d, lines, thms, len(e['rocq_files']), e['tasks'], len(sm), bk))
    for c in comps:
        cl = c['claim']
        cc = pcimpl.claim_closure(ev, cl)
        below = cc['full']
        dis = sorted(cc['discharged'])
        L += [f'## 组合 {c["id"]}', '',
              f'- 组成：{"、".join(impls[p]["name"] + " " + impls[p]["version"] for p in c["parts"])}',
              f'- Profile `{c["profile"]}`；组合定理 `{c["theorem"]}`（行 '
              f'{" ".join(r for r in pcimpl.row_of_theorem(ev, c["theorem"]))}）；非空见证 `{c["witness"]}`（行 '
              f'{" ".join(r for r in pcimpl.row_of_theorem(ev, c["witness"]))}）',
              f'- 组合中消去的单独运行前提：{" ".join(dis) or "无"}（由 {" ".join(c["discharging_rows"])} 的 discharges 列给出；'
              f'这些行在 `{cl}` 的逻辑依赖路径上，被消去的行不在 `{cl}` 依赖的行中）',
              '', f'### 结论 `{cl}`：{ev[cl]["status"]}', '', f'依赖的 {len(below)} 行：', '']
        L += kind_table(ev, below) + claim_sections(ev, rows_by_kind(ev, below)) + support_sections(ev, cl)
        L += tcb_sections(ev, below, {c['theorem'].split('.')[0]} | {impls[p]['evidence']['impl_model'].split('.')[0]
                                                                   for p in c['parts'] if p in impls}, auds) + ['']
    L += ['## 成本（PC120）', '',
          '| 实现 | Rocq 文件 | 行数 | 定理 | 任务 | 源码对应行 | 机器 | 审查 | 经验 | 前提 | open |',
          '| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |']
    for d, lines, thms, nf, tasks, nsm, bk in cost:
        L.append(f'| {d["name"]} {d["version"]} | {nf} | {lines} | {thms} | {tasks} | {nsm} | '
                 + ' | '.join(str(len(bk.get(k, []))) for k in KIND_ORDER) + ' |')
    L += ['', '行数与定理数按描述文件 `evidence.rocq_files` 列出的文件计（定理为 Theorem、Lemma、Corollary）；'
          '任务数取描述文件的 `evidence.tasks`；证据行按结论依赖的行计。度量方法见 '
          f'[`pc-method.md`]({method}) 的 PC120 一节。', '']
    return '\n'.join(L)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--src')
    a = ap.parse_args()
    txt = report(a.root, a.src)
    path = os.path.join(a.root, 'docs', 'pc-report.md')
    if a.check:
        if not os.path.exists(path) or open(path).read() != txt:
            print('error: docs/pc-report.md is out of date (run scripts/pc-report.py)', file=sys.stderr)
            return 1
        print('pc-report: docs/pc-report.md up to date')
        return 0
    open(path, 'w').write(txt)
    print('pc-report: wrote docs/pc-report.md')
    return 0


if __name__ == '__main__':
    sys.exit(main())
