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

- PC-F28: the reproduction levels R1, R2, R3 and what each is checked by.

It also writes docs/pc-statements.md (PC133-PC136): one final
conditional statement per claim, its conditions sorted into
configuration, input domain, run condition, source trust, manual
assumptions, observation-semantics limits and open obligations, the rows
a composition discharged, and the auxiliary machine readings; then one
table of every open obligation, manual assumption and observation limit
of all claims.  Like the report, it is generated and only reads levels.

--check fails when docs/pc-report.md or docs/pc-statements.md is not
what the files give now.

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


def read_table(root, name):
    """An optional table of the component under --root (none: no rows)."""
    path = os.path.join(root, name)
    if not os.path.exists(path):
        return []
    ls = [l.rstrip('\n').split('\t') for l in open(path, encoding='utf-8') if l.strip() and not l.startswith('#')]
    if any(len(r) != len(ls[0]) for r in ls):
        sys.exit(f'{path}: a row does not have {len(ls[0])} columns')
    return [dict(zip(ls[0], r)) for r in ls[1:]]


def layer_level(ev, rows):
    """IV-F04: the level of a layer, from the kinds of its rows only."""
    m = [x for x in rows if ev[x]['kind'] == 'machine']
    return '机器证明（只限本层）' if len(m) == len(rows) else '部分机器证明' if m else '没有机器证明'


def layer_sections(ev, layers, cross):
    """IV-F04: docs/pc-layers.tsv, one table per topic; IV-F03: docs/pc-cross-build.tsv.
    A layer's level is computed, and what its machine rows rest on by hand
    (their trust and premises) is printed next to it."""
    if not layers and not cross:
        return []
    L = ['## 分层结论（IV-F04）', '',
         '每一层的等级由证据表算出，不能手工设定。一层的机器证明只说明这一层，不能当作下面各层的结论。'
         '“另依赖”是这一层的机器证明行直接登记的人工审查与前提。', '']
    topics = []
    for r in layers:
        if (r['claim'], r['topic']) not in topics:
            topics.append((r['claim'], r['topic']))
    for cl, t in topics:
        rs = [r for r in layers if (r['claim'], r['topic']) == (cl, t)]
        if [r['order'] for r in rs] != [str(i + 1) for i in range(len(rs))]:
            sys.exit(f'docs/pc-layers.tsv: {cl} {t}: the layers are not numbered 1..{len(rs)} in order')
        L += [f'### {t}（`{cl}`）', '', '| 层 | 等级 | 依据 | 说明了什么 | 没有说明什么 |', '| --- | --- | --- | --- | --- |']
        for r in rs:
            rows = pcimpl.lst(r['rows'])
            bad = [x for x in rows if x not in ev]
            if bad or not rows:
                sys.exit(f'docs/pc-layers.tsv: {cl} {t} {r["order"]}: unknown rows {bad}')
            by = '；'.join(f'{KIND_ZH[k]} {" ".join(x for x in rows if ev[x]["kind"] == k)}'
                          for k in KIND_ORDER if any(ev[x]['kind'] == k for x in rows))
            extra = []
            for x in rows:
                if ev[x]['kind'] == 'machine':
                    extra += [y for y in pcimpl.lst(ev[x]['trust']) + pcimpl.lst(ev[x]['premises']) if y not in rows + extra]
            if extra:
                by += f'；另依赖 {" ".join(extra)}'
            L.append(f'| {r["order"]}. {cell(r["layer"])} | {layer_level(ev, rows)} | {by} | {cell(r["says"])} | {cell(r["not"])} |')
        L.append('')
    L += ['## 跨构建边界（IV-F03）', '',
          '下面的结论需要两次构建各提供一个定理：一体化构建（Rocq 9.1.1，含 VST）给出接口的实例，dune 构建的定理以这个接口为前提。'
          '两边编译同一份接口源码（`scripts/check-cross-build.py`），但没有同一个内核检查最后的代入。', '',
          '| 编号 | 接口 | 一体化构建中的定理 | dune 构建中的定理 | 没有被同一内核检查的结论 |', '| --- | --- | --- | --- | --- |']
    for r in cross:
        L.append(f'| {r["id"]} | `{r["interface"]}` | `{r["supplier"]}` | `{r["consumer"]}` | {cell(r["missing"])} |')
    return L + ['']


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
    L += layer_sections(ev, read_table(root, 'docs/pc-layers.tsv'), read_table(root, 'docs/pc-cross-build.tsv'))
    L += ['## 成本（PC120）', '',
          '| 实现 | Rocq 文件 | 行数 | 定理 | 任务 | 源码对应行 | 机器 | 审查 | 经验 | 前提 | open |',
          '| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |']
    for d, lines, thms, nf, tasks, nsm, bk in cost:
        L.append(f'| {d["name"]} {d["version"]} | {nf} | {lines} | {thms} | {tasks} | {nsm} | '
                 + ' | '.join(str(len(bk.get(k, []))) for k in KIND_ORDER) + ' |')
    L += ['', '## 复现等级（PC-F28）', '',
          '| 等级 | 含义 | 检查入口 | 状态 |', '| --- | --- | --- | --- |',
          '| R1 | 数据、证据图、报告与最终声明可以逐字节重新生成 | `scripts/pc-repro.py --check`（在 `scripts/pc-accept.sh` 中） | 检查 |',
          '| R2 | 在固定的证明环境（`flake.lock`）中，Rocq 定理与公理审计可以重新通过 | `scripts/pc-accept.sh --with-proofs`（CI 的构建与 `check-assumptions.sh`） | 检查（由证明构建完成，复现清单只记录工具链与 Rocq 文件的哈希） |',
          '| R3 | 固定的上游源码、抽取过程、工具链与完整证明从头复现 | 设置各描述文件的 `src_env` 后运行 `scripts/check-pc-source-map.py`（只核对哈希与行号） | 只登记（提交与指纹），源码树与抽取过程不由本方法提供 |',
          '', '三个等级不能互相替代：R1 通过不说明证明可以重新检查，R2 通过不说明源码与抽取可以复现。']
    L += ['', '行数与定理数按描述文件 `evidence.rocq_files` 列出的文件计（定理为 Theorem、Lemma、Corollary）；'
          '任务数取描述文件的 `evidence.tasks`；证据行按结论依赖的行计。度量方法见 '
          f'[`pc-method.md`]({method}) 的 PC120 一节。', '']
    return '\n'.join(L)


CAT = [('配置', lambda d: 'config' in pcimpl.lst(d['tags']) and d['kind'] == 'assumption'),
       ('输入域', lambda d: set(pcimpl.lst(d['tags'])) & {'domain', 'writes'} and d['kind'] == 'assumption'),
       ('运行条件', lambda d: 'runcond' in pcimpl.lst(d['tags']) and d['kind'] == 'assumption'),
       ('观察语义限制', lambda d: 'obs' in pcimpl.lst(d['tags']) and d['kind'] == 'assumption'),
       ('人工前提（函数模型与调用）', lambda d: d['kind'] == 'assumption'),
       ('源码可信性（经验检查）', lambda d: d['kind'] == 'difftest'),
       ('人工审查', lambda d: d['kind'] == 'review'),
       ('开放义务', lambda d: d['kind'] == 'open')]


def sort_conditions(ev, below):
    out, used = [], set()
    for name, f in CAT:
        rows = [x for x in sorted(below) if x not in used and ev[x]['kind'] != 'machine' and f(ev[x])]
        used |= set(rows)
        out.append((name, rows))
    return out


def statements(root, src=None):
    src = src or root
    impls = pcimpl.load_impls(root)
    comps = pcimpl.load_compositions(root)
    ev = pcimpl.load_evidence(root)
    claims = [(d['evidence']['claim'], f'{d["name"]} {d["version"]}', d['evidence']['profile'])
              for _, d in sorted(impls.items())]
    claims += [(c['claim'], ' 与 '.join(impls[p]['name'] + ' ' + impls[p]['version'] for p in c['parts']), c['profile'])
               for c in comps]
    L = ['# PC 最终条件性声明（自动生成，PC133–PC136）', '',
         '<!-- 由 scripts/pc-report.py 从 docs/pc-evidence.tsv、描述文件与组合清单生成；不要手改。 -->', '',
         '每条声明都是有条件的：只有下面列出的条件全部成立时，它才是关于源码的结论；'
         '否则它只是实现侧模型的结论（机器证明部分）。符合性指有限观察迹包含（`PCCore.ConformsOn`），'
         '不是等价，也不包括终止、活性或性能。', '']
    layers = read_table(root, 'docs/pc-layers.tsv')
    allc = {}
    for cl, who, prof in claims:
        cc = pcimpl.claim_closure(ev, cl)
        below = cc['full']
        bk = rows_by_kind(ev, below)
        L += [f'## `{cl}`：{who}', '',
              f'**声明。** 在下列条件下，{who} {cell(ev[cl]["obligation"])}（{ev[cl]["edge"]}，Profile `{prof}`）。'
              f'状态：{ev[cl]["status"]}。', '',
              f'依赖 {len(below)} 行：机器证明 {len(bk.get("machine", []))}，人工审查 {len(bk.get("review", []))}，'
              f'经验检查 {len(bk.get("difftest", []))}，显式前提 {len(bk.get("assumption", []))}，开放义务 {len(bk.get("open", []))}。', '',
              '| 条件类别 | 行 |', '| --- | --- |']
        for name, rows in sort_conditions(ev, below):
            L.append(f'| {name} | {" ".join(rows) or "无"} |')
            for x in rows:
                allc.setdefault(name, {}).setdefault(x, []).append(cl)
        if cc['discharged']:
            L += ['', f'组合中消去、不再是条件的单独运行前提：{" ".join(sorted(cc["discharged"]))}'
                  f'（由 {" ".join(sorted(pcimpl.dischargers(ev, cc["logic"])))} 消去）。']
        wit = pcimpl.lst(ev[cl]['witnesses'])
        L += ['', f'非空见证：{" ".join(wit) or "无"}（'
              + '；'.join(f'`{r}`' for w in wit for r in pcimpl.lst(ev[w]['ref'])) + '）。']
        if any(r['claim'] == cl for r in layers):
            L += ['', '分层：' + '；'.join(f'{t}（' + '，'.join(
                f'{r["layer"]}：{layer_level(ev, pcimpl.lst(r["rows"]))}' for r in layers if (r['claim'], r['topic']) == (cl, t)) + '）'
                for t in dict.fromkeys(r['topic'] for r in layers if r['claim'] == cl))
                + '。局部机器证明不等于连接级结论，见 [`pc-report.md`](pc-report.md) 的“分层结论”。']
        reads = [x for x in pcimpl.lst(ev[cl]['aux']) if 'Profile 3.0' in ev[x]['edge']]
        if reads:
            L += ['', 'Profile 3.0 读法（单向，辅助证据）：' + '；'.join(
                f'{x}（' + ' '.join(f'`{r}`' for r in pcimpl.lst(ev[x]['ref'])) + '）' for x in reads) + '。']
        L.append('')
    L += ['## PC136：全部条件汇总', '', '每一行列出它是哪些声明的条件。', '']
    for name, _ in CAT:
        rows = allc.get(name, {})
        if not rows:
            continue
        L += [f'### {name}', '', '| 行 | 内容 | 声明 |', '| --- | --- | --- |']
        for x in sorted(rows):
            L.append(f'| `{x}` | {cell(ev[x]["obligation"])} | {" ".join(rows[x])} |')
        L.append('')
    return '\n'.join(L)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--src')
    a = ap.parse_args()
    outs = {'docs/pc-report.md': report(a.root, a.src), 'docs/pc-statements.md': statements(a.root, a.src)}
    if a.check:
        bad = [f for f, txt in outs.items()
               if not os.path.exists(os.path.join(a.root, f)) or open(os.path.join(a.root, f)).read() != txt]
        for f in bad:
            print(f'error: {f} is out of date (run scripts/pc-report.py)', file=sys.stderr)
        if bad:
            return 1
        print('pc-report: docs/pc-report.md and docs/pc-statements.md up to date')
        return 0
    for f, txt in outs.items():
        open(os.path.join(a.root, f), 'w').write(txt)
    print('pc-report: wrote docs/pc-report.md and docs/pc-statements.md')
    return 0


if __name__ == '__main__':
    sys.exit(main())
