# P3-R01–R07：F001 专项审查（Profile 3.0 部分）

反馈基线 `6a12ac2`；当前版本 `b18ca27`（main，含 P3-III-A，PR #424），加上本审查新增的 `theories/P3Audit.v`。本文只从 Profile 与 P3 的角度评价。ES、SD 与 PES 部分由 PES 线程独立评价，本文不引用、也不调整它的结论。组合理论的详细审计见 [`p3-composition-audit.md`](p3-composition-audit.md)（P3-F04）。

**材料说明。** 仓库和项目文件中都没有 F001 的原文。本文只按任务给出的四个标题评价：

- G1：既有解析行为抽象的表达范围
- G2：ES 保守执行策略与外部观察的关系
- G3：协议转换模型与具体实现版本的对应
- G4：组件模型与完整代理实现之间的关系

F001 中具体的实验事实、版本与行为，本文一律不补全；涉及它们的判断标为 `UNKNOWN`。

**本审查的结论。** 没有发现与研究目标相矛盾的定义错误（`DEFINITION_ERROR`）。冻结理论不需要修改。入口文档中有三处 P3 声明缺少前提，已在本次修改中补上（R07 之后的「入口文档声明审计」一节）。

## P3-R01：v1、v2、P3 的对象比较

| 维度 | Profile v1 | Profile v2 | P3 |
| --- | --- | --- | --- |
| 抽象对象 | 参考读取器 `spec b`（`Profile` 的参数化解析函数）；实现契约 `ImplContract.Contract D I b` | 扩展模型 `ExtContract.ext_model b G Mr`：v1 读取器加残差类 `G` 上的读取器 `Mr`；`ExtContract.ExtContract`；结构序 `StructOrder.SLe` | 状态机 `P3Core.SP`（状态类型、初始状态集合、迁移关系） |
| 输入与输出类型 | `bytes -> outcome`；`outcome = OAccept r rest close \| OReject k \| ONeedMore` | 同 v1 | 任意 `In`、`Out`；HTTP 实例 `HP3 = SP bytes outcome`（`P3Embed`） |
| 状态空间 | 无（函数） | 无（函数；残差类只是输入的划分） | 任意类型；嵌入的 v1、v2 对象是单状态 |
| 观察范围 | 单次读取的结果；接受语言 | 单次读取；连接观察 `P3Embed.Conn` 是 v2 本身的推论（读完不关闭则在剩余字节上接着读） | `cont` 驱动的完整观察 `Obs` 与前缀观察 `PObs`；外部输入轨迹 `SObs`；增量观察 `IObs`、`IPObs`（分段到达） |
| 方向 | 请求接收 | 请求接收 | 接口不限方向；HTTP 实例只有请求接收方，写出方与编解码器只在接口层（P3-O3） |
| 生命周期 | 无 | 无（nginx 桥接层的 `ImplLifecycle.lstep` 是外部的） | 增量语义带打开、关闭、失败、结束四种状态（`P3Inc.ist`），与 `lstep` 的对应见 `P3LifeBridge` |

**表达能力的已证关系。**

| 命题 | 关系 | 依据 |
| --- | --- | --- |
| v1、v2 嵌入 P3 后保持单次读取、接受语言与连接观察 | 保守（等价） | `P3Embed.of_parser_obs`、`P3Embed.iota2_first`、`P3Embed.iota1_accept` |
| 有进展的读取器之间，P3 的 `ObsLe` 就是读取器逐点相等 | 等价，前提是两个读取器都有进展（`Progress`） | `P3RefineH.obsLe_reader` |
| 存在一个 P3 对象，不与任何读取函数、任何 v1、v2 嵌入观察相等 | 严格，**只在连接观察域上**；单次读取域上它等于 `iota1 lenient` | `P3Embed.p3_strict`、`P3Core.first_obs_collapse` |
| v2 的 `SLe` 与 P3 的 `ObsLeBy TLe` | 两个读取器都有进展时等价 | `P3Contract.sle_tle` |

`p3_strict` 的准确陈述：`exists P : HP3, ~ Stateless hcont P /\ (forall M, ~ ObsEq hcont P (of_parser M)) /\ (forall b D S Mr, ~ ObsEq hcont P (iota2 b D S Mr)) /\ (forall b, ~ ObsEq hcont P (iota1 b)) /\ (forall x o, Obs1 P x o <-> Obs1 (iota1 lenient) x o)`。见证 `keep1 lenient` 是合成模型（E1）。它说明 P3 的表达能力严格更强，不说明任何具体实现有状态。

## P3-R02：覆盖层次

| 层次 | 含义 | 定义 |
| --- | --- | --- |
| 接受语言覆盖 | 实现接受的输入，参考也接受 | `StructOrder.sle_lang`（由 `SLe` 推出）；`H1Infer.acc` |
| 读取输出覆盖 | 单次读取：实现的请求在 `req_sim` 下与参考的相似，参考至少同样关闭 | `ExtContract.SRefinesSim`、`StructOrder.SLe` |
| 剩余字节保持 | 实现读完的剩余字节与参考的相同 | `SRefinesSim` 中的 `rest` 相同；`TLe` 的 `TLClose`、`TLCont` |
| 完整轨迹覆盖 | 连接上完整运行的输出序列按 `TLe` 覆盖 | `P3RefineH.ObsLeBy TLe` |
| 前缀轨迹覆盖 | 可在任何地方停止的运行按前缀序覆盖 | `P3Refine.PObsLe`（相等）；`P3PContract.PObsLeBy`（`PTLe`） |
| 增量轨迹覆盖 | 分段到达时的观察（视图，不含剩余字节） | `P3Contract.scontract_inc`（`VTLe`）；`P3PContract.spcontract_inc`（`PVTLe`） |

**已证的蕴含。**

| 蕴含 | 状态 | 依据 |
| --- | --- | --- |
| 读取输出覆盖 ⇒ 接受语言覆盖 | 已证 | `StructOrder.sle_lang` |
| 读取输出覆盖（含剩余字节）⟺ 完整轨迹覆盖（`TLe`） | 两个读取器都有进展时已证 | `P3Contract.sle_tle` |
| 完整轨迹覆盖 ⇒ 前缀轨迹覆盖 | 不成立；实现可延伸时成立 | `P3PContract.scontract_not_prefix`、`P3PContract.scontract_spcontract` |
| 前缀轨迹覆盖 ⇒ 完整轨迹覆盖 | 不成立 | `P3PContract.spcontract_not_scontract` |
| 完整轨迹覆盖 ⇒ 增量轨迹覆盖 | 实现活状态 `FStable` 时成立 | `P3Contract.tle_inc_lift` |
| 前缀轨迹覆盖 ⇒ 增量前缀覆盖 | 实现活状态 `PFStable` 时成立 | `P3PContract.spcontract_inc` |
| 接受语言覆盖 ⇒ 读取输出覆盖 | 不成立（同一语言可以有不同边界）；本仓库的 Profile 分支已有说明，P3 没有新增 | — |

## P3-R03：稳定性与可延伸性的准确前提

| 定理 | 准确陈述 | 前提 | 方向 |
| --- | --- | --- | --- |
| `P3Inc.inc_complete` | `VObs P (concat xs) vs -> IObs P xs vs` | 无 | 单向，无条件 |
| `P3Inc.inc_iff` | `IStable P -> (IObs P xs vs <-> VObs P (concat xs) vs)` | `IStable`：**所有**状态上接受与拒绝在追加后保持，后继相同 | 等价 |
| `P3Stable.fstable_inc_iff` | `(forall s, Live hcont P s -> FStable P s) -> (IObs P xs vs <-> VObs P (concat xs) vs)` | 只在活状态上；后继可以不同，但其完整未来观察须包含原后继的；关闭与拒绝只要求迁移存在 | 等价 |
| `P3Stable.pfstable_inc_psound` | `(forall s, Live hcont P s -> PFStable P s) -> IPObs P xs vs -> VPObs P (concat xs) vs` | 同上，前缀未来 | 单向（反方向由 `inc_pcomplete` 无条件给出） |
| `P3Refine.obsLe_pobsLe` | `Extendable P -> ObsLe P Q -> PObsLe P Q` | 实现的每个前缀观察都能延伸成完整观察 | 单向 |
| `P3RefineH.of_parser_extendable` | `Progress M -> Extendable hcont (of_parser M)` | 读取器有进展 | — |

**范围。**

- `IStable` 推出所有活状态 `FStable` 与 `PFStable`（`P3Stable.istable_live_fstable`），反之不成立（`P3Stable.fstable_not_sstable`）。
- 对嵌入读取器，`FStable` ⟺ `ParserSpace.Stable`（`P3Contract.fstable_embedded`）。
- 必要性：对读取器，所有分段的前缀包含推出视图稳定（`P3Inc.istable_necessary`）。对一般有状态对象，`FStable` 的必要性未证（P3-O11），不应称为最弱条件。
- 增量观察比较的是视图（不含剩余字节）；输入结束只在对象等待时（`P3Inc.IStep` 的 `I_end` 步骤）。`lstep` 允许任意时刻结束，两者在结束状态上只在读取器等待时一致（`P3LifeBridge.life_ended_iff`、`life_eof_early`）。

## P3-R04：三种契约的语义差异

| 契约 | 定义 | 保证的行为 | 生命周期范围 | 不保证 |
| --- | --- | --- | --- | --- |
| `P3Contract.SImplContract P Q` | `ObsLeBy TLe P Q /\ forall s, Live hcont P s -> FStable P s /\ PFStable P s` | 完整输入上的 `TLe` 覆盖；每种分段上完整增量观察的 `VTLe` 覆盖（`scontract_inc`） | 完整运行（到关闭、拒绝或等待中结束） | 增量**前缀**覆盖（`scontract_not_prefix`）；需要可延伸性（`scontract_prefix`） |
| `P3PContract.SImplPContract P Q` | `PObsLeBy P Q /\ forall s, Live hcont P s -> PFStable P s` | 前缀观察与增量前缀观察的覆盖（`spcontract_inc`） | 任意有限前缀，包括仍在等待的执行 | 完整运行的覆盖（`spcontract_not_scontract`） |
| `PESState.SContract P prof b` | 存在不变式 `J`：初始状态满足、继续步骤保持、`J` 上每个状态的迁移服从一个满足 Profile v1 契约的读取函数，参考 Profile 不超过界 `b` | 每个活状态的读取输出由一个 v1 契约读取器给出（逐状态、逐次读取）；SD 单跳安全由 PES 侧证明 | 逐次读取；与执行的对应由 PES 侧给出，本文不评价 | 后继状态的约束；追加后迁移存在；增量观察与分段无关（`P3Stable.ostable_not_sound` 给出抽象反例，HTTP 实例由 PES 侧给出） |

三者的关系：`SContract` 约束每次读取的输出（经 `GraphOf`，活状态 `OutputDet`），P3 的两种契约约束整条运行的观察。它们回答的问题不同，没有一个推出另一个的已证结论，本审查也没有发现需要证明它们之间关系的定义缺陷。

## P3-R05：责任边界

| 层次 | P3 中的对象 | 需要证明的 | 由谁证明 |
| --- | --- | --- | --- |
| 单组件 Profile | 一个 `SP`（HTTP 中一个 `HP3`）与参考对象 | `SImplContract` 或 `SImplPContract`；稳定性；可延伸性 | 组件的实现证据（A3），P3 只给出推出关系 |
| 串行组合 Profile | `P3Compose.seq` | 每个组件的精化；状态封装；接口一致（`Resp`）；接口可读（`Ready`）；同步步调 | 组合定理只推出「组件精化 ⇒ 组合精化」，见 [`p3-composition-audit.md`](p3-composition-audit.md) F04c |
| 完整系统 Profile | P3 中没有 | 前后端联合执行、连接池、多路复用、反馈与异步 | 不属于 P3 现有声明；ES、PES 有各自的执行层结论，本文不评价 |

**边界上的规则。**

- 组件精化不推出完整系统精化（`shared_breaks`、`fwdsim_product`，以及组合定理只覆盖 `seq`）。
- 组合定理的结论是模型层的（A1、A2），不说明某个代理实现的组件划分与 `seq` 一致。
- 两个 HTTP 读取器 `HP3` 之间的串联在现有定义下无法表述（类型不匹配），所以 P3 目前没有「两跳 HTTP 读取器组合」的结论。

## P3-R06：版本、配置、构建与实现证据

P3 沿用 [`profile-research-summary.md`](profile-research-summary.md) 第 7 节的证据等级：E1 合成模型、E2 源码转写、E3 源码对应（机器证明）、E4 真实部署。

| P3 结论 | 对象 | 证据等级 | 是否涉及版本、配置 |
| --- | --- | --- | --- |
| `p3_strict`、`hi_witness`、`seg_dep`、`ostable_not_sound`、`scontract_not_prefix`、`shared_breaks` 等反例 | 合成模型 | E1 | 否 |
| 嵌入、精化、稳定性、组合的一般定理 | 任意对象 | 定理本身不依赖证据；应用到实现时需要实现满足前提 | 否 |
| `P3LifeBridge`（增量语义 ↔ `ImplLifecycle.lstep`） | 桥接层的生命周期模型 | `lstep` 是对 nginx 连接生命周期的抽象（BL07），与 C 代码之间没有机器证明；按 P3 的口径不高于 E2 | 不绑定版本与配置 |

**规则。**

- P3 的精化声明（A3）是「若实现满足某契约，则……」的条件句。P3 没有任何实现满足某个 P3 契约的证据。
- 版本、配置、构建条件只能通过实现证据（E2、E3）进入。P3 的定义里没有版本或配置参数，也不应该加：它们属于证据的适用范围，不属于行为对象。
- 一个实现「满足 `FStable`」或「满足 `SImplContract`」本身就是 A3 声明，需要 E3 级的证据。P3 目前对任何产品都没有这种证据。

## P3-R07：F001-G1 至 G4

`claim_level` 的含义：A1 抽象对象的可表达性；A2 Profile 契约成立；A3 实现与 Profile 的精化；A4 Profile 与执行语义的对应；A5 执行语义上的安全性质；A6 具体版本、配置及部署证据。

```yaml
id: F001-G1
claim: Profile 的解析行为抽象能够表达需要研究的解析行为，包括随连接历史变化的行为
claim_level: A1
baseline_commit: 6a12ac2
current_commit: b18ca27
definitions:
  - Coverage.parser, ExtContract.ext_model, StructOrder.SLe（v1、v2）
  - P3Core.SP, P3Embed.HP3, P3Embed.of_parser, P3Embed.iota1, P3Embed.iota2
  - P3Inc.IStep, P3Inc.IObs（增量输入）
theorems:
  - P3Embed.of_parser_obs, P3Embed.iota2_first, P3Embed.iota1_accept（保守）
  - P3Embed.p3_strict, P3Core.first_obs_collapse（严格，依赖观察域）
  - P3RefineH.obsLe_reader, P3Contract.sle_tle
  - P3Inc.inc_complete, P3Stable.fstable_inc_iff
proved_conclusions:
  - v1、v2 是无状态的：连接观察由剩余字节决定（P301 审计，P3Embed.iota_stateless）
  - P3 保守扩展 v1、v2，并在连接观察域上严格更强；在单次读取域上不更强
  - P3 能表达分段到达，并刻画增量观察与完整观察相等的充分条件
required_assumptions:
  - 观察域固定为 HTTP/1.1 请求接收方的连接观察（或增量观察）
  - 严格性只在连接观察域上；obsLe_reader 与 sle_tle 需要两个读取器都有进展
undischarged_obligations:
  - P3-O3（写出方、编解码器、增量验证、响应方向的 HTTP 实例）
  - P3-O11（一般有状态对象分段一致性的必要条件）
  - F001 所指具体解析行为是否落在上述范围内
evidence_source: Rocq 定理（本仓库），见证为合成模型
evidence_level: E1
baseline_verdict: CONDITIONAL
current_verdict: CONDITIONAL
affects_frozen_theory: false
recommended_action: >
  保持 v1、v2 冻结；凡是需要连接历史的解析行为，用 P3 对象表述，不回改 v1、v2。
  F001 所指的具体行为是否属于「请求接收方、HTTP/1.1、连接观察」这一范围，
  材料不足，记为 UNKNOWN，待 F001 原文给出后逐项归类。
```

```yaml
id: F001-G2
claim: Profile 层的观察与 ES 保守执行策略下的外部观察一致
claim_level: A4
baseline_commit: 6a12ac2
current_commit: b18ca27
definitions:
  - P3Inc.IStep, P3Inc.IPObs, P3LifeBridge.stmap
  - ImplLifecycle.lstep（桥接层）
theorems:
  - P3LifeBridge.inc_to_life, P3LifeBridge.life_to_inc
  - P3LifeBridge.life_ended_iff, P3LifeBridge.life_eof_early
proved_conclusions:
  - 增量语义与 lstep 的未结束可达状态双向一致
  - 结束状态只在读取器等待时一致；lstep 可以在读取器会拒绝的地方结束
required_assumptions:
  - 嵌入的读取器（单状态）；比较视图，不比较剩余字节
undischarged_obligations:
  - P3 不建模 ES 的执行策略（扣留、部分写入后关闭、连接代）；P3 与 ES 执行的对应由 PES 线程负责
evidence_source: Rocq 定理（本仓库）
evidence_level: E1（桥接层 lstep 不高于 E2）
baseline_verdict: OUT_OF_SCOPE
current_verdict: OUT_OF_SCOPE
affects_frozen_theory: false
recommended_action: >
  P3 只对单个读取器的增量观察与连接生命周期作出声明；ES 策略与外部观察的关系
  不在 P3 的声明范围内，由 PES 线程的审查（PES-R01–R07）评价。
  P3 侧应保留 life_eof_early 所示的结束语义差异，不宣称与 lstep 完全等价。
```

```yaml
id: F001-G3
claim: 协议转换模型与具体实现版本相对应
claim_level: A6
baseline_commit: 6a12ac2
current_commit: b18ca27
definitions:
  - P3Core.SP（接口层可表达转换器）；P3Core.table（一项动态表的抽象编码器）
theorems:
  - P3Core.table_strict（外部输入观察域上动态表编码器不是无状态的）
proved_conclusions:
  - P3 接口能表达有状态的转换器；没有协议转换的 HTTP 实例
required_assumptions: []
undischarged_obligations:
  - P3-O3（编解码器、翻译器的 HTTP 实例；计划 P3-III-B）
  - 任何具体版本的对应证据
evidence_source: 无实现证据
evidence_level: E1
baseline_verdict: OUT_OF_SCOPE
current_verdict: OUT_OF_SCOPE
affects_frozen_theory: false
recommended_action: >
  P3 没有作出协议转换模型与实现版本对应的声明，也没有版本参数。
  若后续 P3-III-B 引入转换器实例，应把版本与配置写成证据的适用范围（E2/E3），
  而不是写进行为对象；在此之前，任何借 P3 作出的版本级声明都属于 EVIDENCE_GAP。
```

```yaml
id: F001-G4
claim: 组件级模型的结论可以推到完整代理实现
claim_level: A3
baseline_commit: 6a12ac2
current_commit: b18ca27
definitions:
  - P3Contract.SImplContract, P3PContract.SImplPContract
  - P3Compose.seq, P3Compose.Resp, P3Compose.Ready
theorems:
  - P3Compose.seq_sobs, P3Compose.seq_mono, P3Compose.seq_mono_by, P3Compose.stepsim_seq
  - P3Compose.shared_breaks, P3Compose.resp_needed, P3Compose.fwdsim_product, P3Compose.hide_loses
  - P3Audit.seq_mono_by_eq, P3Audit.sobsle_not_stepsim
proved_conclusions:
  - 基线：P3 只有单组件结论，没有组合定理
  - 当前：步调一致、状态封装的串行组合中，组件精化推出组合精化（模型层）；
    放宽的精化需要接口条件 Resp；共享状态与停顿模拟下不能直接组合
required_assumptions:
  - 状态封装；同步步调；接口一致（Resp）；组件精化已证
undischarged_obligations:
  - 实现的组件划分、接口与状态封装与 seq 一致的证据
  - 共享状态、异步缓冲、反馈、多路复用、连接池下的组合（P3-O5 剩余、P3-O14、P3-O15）
  - 两个 HTTP 读取器之间的串联（类型不匹配，需要中间表示）
evidence_source: Rocq 定理（本仓库），反例为合成模型
evidence_level: E1
baseline_verdict: OUT_OF_SCOPE
current_verdict: EVIDENCE_GAP
affects_frozen_theory: false
recommended_action: >
  模型层的组合在列出的前提下已证（CONDITIONAL）；把它推到完整代理实现，
  缺的是实现侧的组件划分与状态封装证据，因此当前评价为 EVIDENCE_GAP。
  入口文档不得把组合定理表述为完整代理实现满足某 Profile。
```

**有没有定义错误。** 对 G1–G4 都没有发现 `DEFINITION_ERROR`：

- v1、v2 是无状态的。这是它们的定义所声明的范围（P301），不与研究目标矛盾；需要状态的行为由 P3 表达，P3 对 v1、v2 是保守扩展。
- P3 的契约、稳定性与组合定理的前提都已写在定义与定理中。本审查只补充说明了范围（矩阵、前提清单），没有发现某个定义与其声明的用途相矛盾。
- `P3LifeBridge` 与 `lstep` 在结束语义上的差异是两个模型的范围差别，已由 `life_eof_early` 记录，不是定义错误。

## 入口文档声明审计

检查范围：README、`docs/architecture.md`、`docs/results.md`、`docs/limitations.md`、`docs/assurance.md` 中与 P3 有关的声明。

| 文档 | 发现 | 处理 |
| --- | --- | --- |
| README | 没有 P3 的结果声明 | 不改 |
| `docs/assurance.md` | 没有 P3 的结论 | 不改 |
| `docs/architecture.md` 关系图 | 「保守嵌入、严格更强」没有限定观察域；严格性只在连接观察域上成立 | 片段改为「连接观察域上严格更强」 |
| `docs/results.md` P3-II-C 段 | 「`FStable` 就足以让增量观察等于完整输入观察」没有写出「所有活状态」 | 片段补上「所有活状态满足」 |
| `docs/results.md` P3-II-C 段 | 「嵌入上新契约与 v1/v2 契约一致」漏了「稳定读取器」前提 | 片段补上前提 |
| `docs/limitations.md` P3 行 | 范围说明与证明一致 | 增加本审查的结论：无定义错误，模型层组合不推出实现层组合 |

生成区域只通过 [`docs/entry/p3.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/entry/p3.md) 修改。
