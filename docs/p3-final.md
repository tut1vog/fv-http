# Profile 3.0 正式冻结（P3-FINAL：P3-F11、P3-156–P3-160）

**状态：Profile 3.0 — FROZEN。**

本轮冻结 Profile 3.0 的数学接口，并闭合 P3 研究分支。它不扩展核心理论，不新增公理，也不冻结 nginx、HAProxy 的桥接实例。冻结后，P3 只做冻结维护；只有 PC 或 MT 指出表达能力缺口、定理错误或无法满足的必要接口时，才重新打开（见 P3-159）。

报告文件名说明：评审建议的 `docs/p3-v3.md` 已经是 P3-II-B 的阶段报告，所以正式版本文档取名 `docs/p3-final.md`。冻结清单仍按建议取名 `docs/p3-v3-frozen.txt`，脚本是 `scripts/check-p3-freeze.py`，统一入口是 `theories/P3Final.v`。

| 交付物 | 作用 |
| --- | --- |
| `theories/P3Final.v` | 统一入口 `P3Final.p3_final`；兼容性结论 `P3Final.p3_compat` |
| `docs/p3-v3-frozen.txt` | 冻结清单：490 段由 Rocq 打印的文本及其散列 |
| `scripts/check-p3-freeze.py` | 生成与检查冻结清单，由 `scripts/check-p3.sh` 调用 |
| `scripts/test_check_p3_freeze.py` | 检查器的回归测试，在 CI 中运行 |
| 本文 | P3-F11、P3-156–P3-160 与冻结记录 |

P3-IV-C 的候选清单（`docs/p3-v3-candidate.txt`、`scripts/check-p3-candidate.py`）由本轮的冻结清单取代，已删除。

## P3-F11：冻结清单的三个问题

| 问题 | P3-IV-C 的候选检查 | 本轮 |
| --- | --- | --- |
| 语义依赖 | 只散列列出的定义的源文本。例如 `P3Contract.SImplContract` 的文本不变时，`ObsLeBy`、`TLe`、`PFStable` 的修改看不到 | 由 Rocq 打印（`Print`，`Set Printing All`）每个冻结文本，取出文本中提到的每个 P3 名字，传递地继续打印，直到闭合。依赖的修改作为依赖自己的条目被检测到 |
| 严格性 | 散列变化只报告，`--strict` 才失败 | 没有非严格模式：任何差异都失败 |
| 重复键 | 清单读入字典，重复的键被后一条覆盖 | 清单中键重复、`CORE` 或 `STATEMENTS` 中名字重复、一个名字同时是核心定义与陈述，都失败 |

**实测。** 把 `P3Stable.PFStable` 中的一个约束变量改名（文件照常编译），检查给出：

```
error: Profile 3.0 frozen text changed: P3Stable.PFStable [closure]
```

`P3Contract.SImplContract` 本身的文本没有变，报告的正是被它引用的依赖。改动已撤回。`scripts/test_check_p3_freeze.py` 覆盖其余情形：文本变化、种类变化、增加、删除、清单内重复、表头变化、只改文本不改散列、列表中重复名字。

改名只改变打印文本，不改变数学含义，检查也会报告。冻结检查的含义是「文本不变」，它比「含义不变」更严格。

## P3-156：传递语义依赖的分类

`scripts/check-p3-freeze.py` 从两组根出发：

- **核心定义**（83 项，P3-146 的表，`CORE`）；
- **陈述**（26 项，`STATEMENTS`）：二十一个阶段基线命题，`P3PreFreeze` 的三项，`P3Final` 的两项。这些都是 `Definition … : Prop`，打印的是陈述本身，不含证明。

从根出发找到的名字分三类：

| 类别 | 数量 | 处理 |
| --- | --- | --- |
| 内部冻结定义：核心与陈述 | 109 | 打印、散列、冻结 |
| 内部冻结定义：闭包（根中没有列出、但被传递引用的 P3 定义） | 267 | 打印、散列、冻结；包括合成见证（`late3`、`early3`、`idle`、`mute`、`scr` 等），因为矩阵陈述引用它们 |
| 外部依赖：P3 以外、被冻结文本直接引用的定义 | 114 | 打印一层并散列，不继续追踪；记录归属与是否已被其他冻结清单覆盖 |

Rocq 标准库不列入：版本由 nix flake 固定。

**外部依赖的版本管理。** 外部定义的变化会让冻结检查失败，因为它们的打印文本被散列。这时由修改者判断 P3 的哪些陈述受影响，在本文「冻结记录」中写明，再运行 `--write`。外部定义自身的依赖不由 P3 追踪，而由它所属的冻结清单负责（如果有）。

| 归属 | 已被其他冻结清单覆盖 | 未被覆盖 | 未被覆盖时的含义 |
| --- | --- | --- | --- |
| ES | 17（`es-v1-freeze.txt`） | 2（`ESStreamH2.Tf`、`ESStreamH2.Tp`） | 一层由 P3 检测，更深的变化不检测 |
| INV | 4（`inv-v1-freeze.txt` 2 项，`es-v1-freeze.txt` 2 项） | 1（`INVEvent.ObsFwdSim`） | 同上 |
| Profile v1/v2 | 7（Profile v2 清单） | 5（`ParserSpace.Progress`、`ParserSpace.Stable`、`ImplContract.Contract`、`ImplContract.all_inputs`、`PrefixSufficient.WellFormedPlus`） | 同上 |
| PC | 0 | 33（`PCCore.ConformsOn`、`PCEvid.Evidence`、`PCChain.JStepL`、`PCComp.ParChain` 等） | PC 没有冻结；一层由 P3 检测。`P3PC`、`P3Chain` 的陈述的含义随 PC 的定义而定 |
| 主线其他文件 | 13（Profile v1 整文件冻结：`Bytes`、`Spec`、`Exec`、`H1Infer`） | 32（`Downgrade`、`H2Trans`、`H2Msg`、`Hpack`、`Response`、`ChainTrace` 等） | 同 PC |

各项的确切清单在 `docs/p3-v3-frozen.txt`，每一段的标签写明归属与覆盖情况，例如 `[external: PC; not frozen]`。

**可变实例。** `implementations/nginx/bridge/` 中的 `P3LifeBridge.v`、`P3PCNgx.v`、`P3NgxChain.v`、`P3NgxRfc.v` 不进入清单，也不会被追踪到（`theories/P3*.v` 不依赖它们）。它们是 P3 对 PC、nginx 模型的实例，随这些模型更新。

## P3-157：正式冻结清单

| 项 | 值 |
| --- | --- |
| 清单 | `docs/p3-v3-frozen.txt` |
| 条目 | 490：83 核心、26 陈述、267 闭包、114 外部 |
| 生成基线 | `origin/main` 1461b37 之上的本 PR；冻结提交 73285fd（PR #473 的合并提交） |
| 检查 | `scripts/check-p3.sh` 末尾运行 `python3 scripts/check-p3-freeze.py`，CI 的 P3 任务执行它 |

**版本变更规则。**

1. 冻结清单中的任何文本变化都使 CI 失败，包括外部依赖。
2. 修改冻结定义需要一个说明原因的 PR：在「冻结记录」中写明改了什么、为什么、影响哪些结论，然后运行 `scripts/check-p3-freeze.py --write`。
3. 若修改改变了已冻结结论的含义（而不只是文本），版本号升为 Profile 3.1，并在入口文档中写明。
4. 新增文件、辅助引理、证明与注释的修改不影响清单。
5. 桥接实例的修改不需要记录。

## P3-158：统一入口与公理审计

`P3Final.p3_final : P3Final.P3Final`，其中 `P3Final.P3Final := P3Final.P3Compat /\ P3PreFreeze.P3PreFreeze`：

- `P3PreFreeze.P3PreFreeze`：全部阶段基线（`P3PreFreeze.p3_stages`）与关系矩阵的十二项（`P3PreFreeze.p3_matrix`），见 [`p3-v17.md`](p3-v17.md) P3-148；
- `P3Final.P3Compat`：与 Profile v1、v2 的兼容性，即 `P3Baseline.P3Conservative ∧ P3RefineH.P3RefineEmbed`，单独列出以便引用。前提照原文保留：嵌入保持单次读取、接受语言与连接观察（无条件）；读取器上嵌入单射需要 `Progress`；v2 扩展契约提升到连接观察的 `TLe` 需要 `WellFormedPlus`、`Compatible` 与 `ExtContract`；v2 精化保持在 `ObsLeBy TLe` 层，不在 `ObsLe` 层（`P3RefineH.contract_not_obsLe`）。

**公理审计。** `scripts/check-p3.sh` 对 `theories/P3*.v` 与四个桥接文件中的每个 `Theorem`、`Lemma`、`Corollary` 运行 `Print Assumptions`，要求在全局上下文下封闭，并禁止 `Admitted`、`Axiom`、`Parameter` 与经典逻辑、函数外延、证明无关等库。本轮新增的定理都在这个范围内。

## P3-159：P3-O1–P3-O45 的重新核对

依据：PC #468、#470 的 HAProxy 阶段实现与双实现组合，MT #471 的 H1 研究域，PES #472 的依赖审计。相对 [`p3-v17.md`](p3-v17.md) P3-152 的变化只有 P3-O44、P3-O45，并按 PES-F14 拆成四层，与 PES-O50 的写法一致：

| 层 | 内容 | 状态 | 归属 |
| --- | --- | --- | --- |
| 1. PC 的实现模型证据 | `PCHapImpl.hap_stage_evidence`、`hap_stage_evidence_gave`（HAProxy 阶段实现 `IStepH` 对 `PCHap.HBStep` 的 `Evidence`）；`PCNgxHapStage.nh_stage_profile`、`nh_stage_profile_dis`（nginx `IStep` ‖ HAProxy `IStepH` 对 `JStepL … hap_full_mr` 的 `ConformsOn`） | 已提供（模型层）。C 阶段函数到 `scall` 是人工审计（H8a–H8g）；`hfull` 条件（H14b）未证；`IGave` 仍是限制，不是已消去的前提 | PC |
| 2. P3 的实例化 | 把 `hap_stage_evidence_gave` 代入 `P3NgxChain.conn_hap_p3` 的 `Evidence` 前提 | P3-O45：前提现在可以满足，代入尚未完成。组件层的 P3 读法已由 MT 给出（`MTHttpHap.hap_p3`：HAProxy 组件在 `IEnv` 上对 `BStep hap_full_mr` 的顺序观察包含） | PC 集成（P3 冻结后） |
| 3. 双实现模型的非空联合执行见证 | `IStep` ‖ `IStepH` 的一条可达联合执行 | P3-O44：开放（与 RFC 参考后端的见证已由 `P3NgxRfc.joint_witness` 给出） | PC |
| 4. PES 的性质传递 | `pes140_impl` 在双实现组合上的实例 | PES-O50：开放 | PC 集成、PES |

第 2–4 层都需要各自的证明才能关闭，都不阻塞本轮冻结。

**冻结后的归属。** P3 进入冻结维护，其余开放或部分完成的义务按评审第五节重新归属。表中「P3（重开）」指只有在 PC 或 MT 提出明确需要时才重新打开 P3。

| 归属 | 义务 |
| --- | --- |
| PC | P3-O3（写出方等的 HTTP 实例中与实现有关的部分）、P3-O38、P3-O39、P3-O41、P3-O42、P3-O43、P3-O44、P3-O45 |
| MT | P3-O4（构造性的读取函数）、P3-O9（非确定抽象对象的模拟完备性）、P3-O11、P3-O12、P3-O13（观察与稳定性的表达能力问题）、P3-O17、P3-O26、P3-O15 剩余部分（一般拓扑与共享状态下的组合），以及 MT 的 O-D1（P3 profile 的有效表示） |
| PES | P3-O6 剩余部分（一般有状态读取器合同下的 PES 迁移）、P3-O30（与 PES87 配合的限长） |
| P3（重开） | P3-O5、P3-O8、P3-O10、P3-O14、P3-O18、P3-O19、P3-O20、P3-O21、P3-O23、P3-O24、P3-O28、P3-O29、P3-O31、P3-O32、P3-O33、P3-O34、P3-O35、P3-O36、P3-O37 |

已解决的八项（O1、O2、O7、O16、O22、O25、O27、O40）不变。

## P3-160：文档、入口与 CI

- 入口文档（经 [`docs/entry/p3.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/entry/p3.md)）：results、roadmap、coverage、limitations、architecture、theory-guide、theorems（第 58 节；P3-IV-C 改为第 54 节，避免与 MT-II-B 的第 53 节重号）写明 Profile 3.0 已冻结、冻结范围与不冻结的部分。
- [`profile-v3-coverage.md`](profile-v3-coverage.md) 改为冻结版本的覆盖表。
- CI：`scripts/check-p3.sh` 运行冻结检查；`scripts/test_check_p3_freeze.py` 加入 CI。
- `docs/structure.md` 登记新文件，删除候选清单的登记。

## 验收要求的对应

| 要求 | 落实 |
| --- | --- |
| 修改冻结定义使 CI 失败 | 任何文本差异都使 `check-p3-freeze.py` 返回 1（P3-F11 实测） |
| 删除、增加、重复条目被检测 | `compare` 与 `names`；回归测试覆盖 |
| 修改内部语义依赖被检测 | 传递闭包（267 个闭包条目）；`PFStable` 实测 |
| 外部依赖的版本管理 | 一层散列加上归属与覆盖标签（P3-156） |
| 保留 Profile v2 兼容性结论及前提 | `P3Final.P3Compat`（P3-158） |
| 不冻结 nginx、HAProxy 桥接实例 | 桥接文件不在清单中，也不会被追踪到 |
| 不新增未经说明的公理 | `scripts/check-p3.sh` 的公理审计 |
| 不宣称 P3 已证明 MT 的一般表达充分性 | 见下节 |

## 冻结不主张的内容

- `P3Core.SP` 可以容纳任意状态类型，这只是语法上的上界，不等于解决了 MT 的可表达性命题；MT 使用的是有有效表示的受限子空间（例如 `MTHttp.P3B`）。
- 冻结的是定义与陈述的文本，不是任何产品的行为。实现层的结论都经过 PC，等级见 [`p3-v17.md`](p3-v17.md) P3-151。
- P3 没有一般的安全上下文等价（[`p3-v17.md`](p3-v17.md) P3-153 第五层）。
- 所有结论只覆盖安全方向；活性与可完成性不在冻结范围内。

## 冻结记录

| 日期 | 提交 | 变化 | 受影响的结论 |
| --- | --- | --- | --- |
| 2026-12-22 | 73285fd（PR #473） | 初次冻结：490 段文本（83 核心、26 陈述、267 闭包、114 外部） | — |

## 冻结后的义务状态更新（PES-F15）

本节记录冻结之后其他分支关闭的义务，只更新义务状态，不改动上面的冻结历史与冻结文本（冻结清单不变）。

| 义务 | 冻结时（P3-159） | 现在 | 依据 |
| --- | --- | --- | --- |
| P3-O45：HAProxy `Evidence` 代入 `conn_hap_p3` | 前提可满足，代入尚未完成 | 已关闭 | `PCFinal.pcf_p3o45`（PC-FINAL，PR #478）：nginx `IStep` ‖ HAProxy `IStepH` 在 `Env ∧ IGave` 上对 `P3Chain.JProf … hap_full_mr` 的顺序观察包含 |
| P3-O44：双实现模型的非空联合执行见证 | 开放 | 已关闭 | `PCNgxHapStageRun.nh_stage_witness`（PC-F23）：一条可达联合运行，终态满足 `Env` 与 `IGave`，nginx 请求数 2，HAProxy 写入数与请求数 2，`nsync h = 2`、`hsil h = 4`；是具体配置上的非空见证，不是普遍结论 |
| 第 4 层：PES 的性质传递（PES-O50-4） | 开放 | 开放 | 尚未实例化 `PESChain.pes140_impl`；归属未来的 PES 实例集成，复用 PC 已冻结的结果 |

第 4 层的后续（IV-F01）：PES-O50-4 已在实现模型层关闭（`IVNgxHap.nh_pes`），C 程序层仍开放；统一的状态表见 [`pes-final.md`](pes-final.md) 末节。

