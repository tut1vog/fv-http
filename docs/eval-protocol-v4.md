# EVAL 评价协议 v4（EVAL-F05–F08 与 EVAL-III：独立表达能力评价）

协议版本 v4，2026-12-22。本文、`evidence/eval/rubric-4.json` 与 `evidence/eval/schema-4.json` 在任何按 v4 写出的评价数据**之前**单独提交并合并，按散列冻结在 `evidence/eval/freeze.json`。v1–v3 保持冻结，原样保留；按 v3 写出的 `round-2` 不改动。

**本文只写 v4 新增或改动的部分。** 没有提到的规则沿用 v3、v2、v1。几份协议不一致时以本文为准。

## 0. 两项任务

研究负责人对 EVAL-II 的交叉评审给出两项任务：

1. **EVAL-F05–F08**：修正 EVAL-II 的四个问题。对应关系细化到主张（F05）；等级之外另设独立维度（F06）；区分未达到的证据强度（F07）；严格蕴含的规则由脚本完整检查（F08）。修正后的评分形成新轮次 `round-2b`，与 `round-2` 并列公布。
2. **EVAL-III（EVAL21–EVAL30）**：回答下面的问题。

> 给定独立于 fv-http 建立的历史现象描述，Profile 3.0 现有的语义是否足以表示参与组件的局部行为及其组合关系？

EVAL-III 与 EVAL-II 登记的定理数量脱钩：表达能力按语义空间判断，不按已有定理判断。评价数据是轮次 `round-3`。

约束沿用 EVAL-II，另加两条：

| 约束 | 落实 |
| --- | --- |
| 不修改 Profile 3.0 与 SD v1.0 | 语义空间由冻结清单 `docs/p3-v3-frozen.txt` 界定（第 5.1 节）；评价对象记录 P3 冻结清单的散列 |
| 不为提高评价成绩扩充 Profile、SD 或新增针对性定义 | 表示只能用已有的 Rocq 项；评价者临时写出的、专为某个现象的函数不算表示（第 5.2 节） |
| 理论评价与实现研究分离 | 实现模型与桥接实例（`implementations/`、PC 的实现证据）不作为表示的依据 |

## 1. 主张级对应（EVAL-F05）

### 1.1 评价单位

`correspondence.json` 改用 `eval-correspondence/2`。每一行是一个「现象 × 主张 × 定理」三元组：对 EVAL-I 索引中的每个「现象—定理」对，该现象的**每一条**主张都有一行（`claims.json` 中 `phenomenon` 等于该现象的主张）。同一现象的不同主张可以得到不同的关系。

### 1.2 主张的分解

关系为 `strict`、`conditional` 或 `partial` 的行，须把主张分解为合取项，逐项登记：

| 字段 | 内容 |
| --- | --- |
| `parts` | 主张的合取项，每项一句；`text` 写合取项，`by` 写定理结论中建立它的部分，没有建立时省略 `by` |

规则：

- `strict` 与 `conditional`：每个合取项都有 `by`。
- `partial`：至少一项有 `by`，至少一项没有。没有 `by` 的项就是定理没有建立的部分。
- `related`：不分解。

若历史主张是 $C = A \land B$，定理只给出 $T \Rightarrow A$，则这一行最多是 `partial`：$B$ 是没有 `by` 的合取项。

### 1.3 对、现象两层的汇总

「现象—定理」对的关系由该对的主张行**推出**，不另行登记：

| 对的关系 | 条件 |
| --- | --- |
| `strict` | 该现象的每条主张都是 `strict` |
| `conditional` | 每条主张都是 `strict` 或 `conditional`，且至少一条是 `conditional` |
| `partial` | 至少一条主张是 `partial` 或更强，但不满足上两行 |
| `related` | 每条主张都是 `related` |

报告中「某现象被严格蕴含」只能指对的关系为 `strict`。只有部分主张严格蕴含时，报告写「主张级严格蕴含」，并列出主张编号。

## 2. 严格蕴含与条件蕴含的检查（EVAL-F08）

以下规则都由 `scripts/check-eval.py` 检查，并有违反规则的合成数据作为回归测试。

| 编号 | 规则 |
| --- | --- |
| S1 | `classification` 的定理不能是 `strict` 或 `conditional` |
| S2 | `fixed_instance` 的定理只能对量词为 `exists` 的主张是 `strict` |
| S3 | `strict` 的定理，每条不是 `case` 的前提都是 `discharged`，或是 `external_basis` 且依据类为 I（第 2.1 节） |
| S4 | `strict` 与 `conditional` 的行，每个合取项都写明 `by`；`partial` 至少一项有、一项没有 |
| S5 | 定理侧与现象侧的独立性一致：定理的 `leak` 不是 `none` 时，该定理的每一行 `ic2` 都是 `fail`；前提有 `outcome` 种类时，`ic1` 都是 `fail` |
| S6 | `ic1` 或 `ic2` 为 `fail` 的行最多是 `partial` |
| S7 | `ic1`、`ic2` 为 `n/a`，当且仅当定理没有前提且 `leak` 为 `none` |
| S8 | `conditional` 的定理，每条不是 `case` 的前提都有登记的状态；`unfounded` 的前提须在该行的 `accepted` 中列出，并写明接受的是来源中哪条事实（S 类） |

S5 改变了 v3 的一处做法：v3 中没有前提的分类计算记 `ic2` 为 `n/a`，即使它的配置直接写出了两方的结束位置。v4 中这类定理的 `ic2` 是 `fail`。

### 2.1 外部依据的类别

`audit.json` 改用 `eval-audit/2`。前提状态为 `external_basis` 时，须写 `basis`：`I`（标准明文、现象来源之外的独立来源、有实现对应证据的源码模型）或 `S`（来源对单个组件的陈述），含义同 v1 第 6.1 节。只有 I 类依据能满足 S3。

## 3. 双轨指标（EVAL-F06）

v1 的等级是连续的：一个等级未达到，更高的等级记 `NOT_REACHED`。L5 ⇒ L4 ⇒ L3 ⇒ L2 ⇒ L1 这个次序是评分约定，没有经过证明。它使较高等级的能力无法单独评价。例如 PH-11 没有对应的类别定义，L1 未达到，L2 就不再评价，尽管它有一条条件蕴含的固定实例。

v4 起同时公布两套结果：

| 轨道 | 含义 |
| --- | --- |
| 连续等级（`levels`） | v1–v3 的规则不变，作为综合成熟度指标 |
| 独立维度（`independent`） | 每项能力对全部主分母现象单独判定，不因别的维度未达到而跳过 |

独立维度：

| 维度 | 判据 | 对应的连续等级 |
| --- | --- | --- |
| `category` | 同 L1 的必要证据 | L1 |
| `description` | 同 L2 的必要证据，不要求 L1 | L2 |
| `component` | 第 5.3 节：每个参与组件的局部行为可由 Profile 3.0 表示 | L3 的一部分 |
| `composition` | 第 5.3 节：组件之间的组合关系可由 Profile 3.0 表示 | L3 的一部分 |
| `observation` | 第 5.3 节：来源报告的结果可表述为 Profile 3.0 的观察 | 新增 |
| `representable` | `component`、`composition`、`observation` 三项都为 `MET` | L3（加观察维） |

`representable` 由脚本按上表推出，不单独登记。独立维度的判定取 `MET`、`NOT_MET`、`UNKNOWN` 或 `NOT_ASSESSED`，不使用 `NOT_REACHED`。轮次声明自己评价了哪些维度（`independent_scope`），范围外的维度为 `NOT_ASSESSED`。

连续等级的 L3 仍按 v1 第 5 节，并且要求 L2 已达到。EVAL-III 同时公布连续的 L3 与独立的 `representable`，两者之差就是连续规则造成的差距。

## 4. 证据强度（EVAL-F07）

「未达到」的证明强度差别很大。v4 要求每个 `NOT_MET` 与 `UNKNOWN`（两条轨道都适用）写明 `strength`：

| 强度 | 含义 | 允许的判定与原因 |
| --- | --- | --- |
| `no_category` | 源码中没有满足条件的类别定义 | `NOT_MET`，`T-NO-CATEGORY` |
| `no_indexed_theorem` | 本轮定理清单中没有满足条件的定理 | `NOT_MET`，`T-UNPROVED` |
| `no_known_theorem` | 按 `search` 中写明的范围检索整个仓库后仍未找到 | `NOT_MET`，`T-UNPROVED` |
| `no_known_representation` | 尚未找到表示，也没有证据说明不能表示 | `UNKNOWN`，`T-NO-REPRESENTATION` |
| `declared_out_of_scope` | 冻结的语义空间或建模缺口文档明文声明不覆盖 | `NOT_MET`，`M-SCOPE`；须在 `ref` 中写明声明所在 |
| `proven_inexpressible` | 已证明在指定语义域内不能表示 | `NOT_MET`，`T-INEXPRESSIBLE`；须写明 `domain`（语义域）、`observation`（观察关系）与 `proof`（源码中存在的定理） |
| `evidence` | 来源没有给出判定所需的事实 | `UNKNOWN`，`E-*` |

由此：

- `T-INEXPRESSIBLE` 只用于已证明的不可表达。v3 中「没有类别定义」记为 `T-INEXPRESSIBLE` 的四个现象，在 `round-2b` 改为 `T-NO-CATEGORY`。
- L1 缺少类别，不解释为 Profile 不可表达。$\neg\mathrm{KnownRepresentation}(P,h)$ 推不出 $\neg\exists p\in P.\ \mathrm{Represents}(p,h)$。
- `T-UNPROVED` 必须写明强度。`no_indexed_theorem` 只说明本轮清单之内没有；`no_known_theorem` 须写明检索范围。
- 表示维度（第 5 节）找不到表示时记 `UNKNOWN`，不记 `NOT_MET`，除非有声明或证明。

## 5. EVAL-III：独立表达能力（EVAL21–EVAL24）

### 5.1 语义空间（EVAL22）

$P$ 是冻结的 Profile 3.0，由 `docs/p3-v3-frozen.txt` 界定。评价对象 `object.json` 记录该文件的散列，脚本核对它等于当前文件。$P$ 包括以下几类，表示只能引用其中的名字（或下面列出的实例族）：

| 类 | 范围 | 说明 |
| --- | --- | --- |
| 对象 | 冻结清单中的核心、闭包与外部定义：`P3Core.SP` 及其构造（`of_rel`）、`P3Embed.of_parser`、`P3Embed.iota1`、`P3Embed.iota2`；H2 到 H1 的翻译器（`H2Trans.tprofile`、`Downgrade.BodyFraming`、`Downgrade.TrailerMode`）；HPACK 解码器（`Hpack.hprofile`）；H2 消息 profile（`H2Msg.mprofile`）；请求写出方 `ReqFwd.qwrite`；响应读取与写出（`ESBytesRFC.rd_rfc`、`ESBytesRFC.ser_rfc`、`Response.response`）；PC 迁移系统接口（`P3PC.lsp`）与链级组合 `P3Chain.JProf` | 冻结清单是唯一依据；不在清单中的定义不属于 $P$ |
| 读取器实例族 | 仓库中**已有**的读取器定义：`Coverage.parser`（即 `bytes -> outcome`）类型的函数经 `P3Embed.of_parser` 嵌入；其他类型的已有读取函数或读取关系（例如 `BodyDev.be_xspec`、`BodyDev.XReq`）经 `P3Core.of_rel` 嵌入 | 嵌入只允许类型适配（`glue`）：适配不得检查输入内容，不得依赖现象；嵌入定理与前提见第 5.4 节 |
| 组合 | `P3Compose.seq`、`P3System.SDecomp`、`P3Async.aseq`、`P3ADec.ADecomp`、`P3Chain.JProf`、PC 并行组合 | 只覆盖安全方向；没有反馈与一般拓扑（`profile-v3-coverage.md` 第三节） |
| 观察 | `Obs1`、`Obs`、`IObs`、`SObs`、`OObs`、`VObs`、`OObsOn` | 见 `profile-v3-coverage.md` 第二节 |

$P$ 不包括：

- 实现模型与桥接实例（`implementations/`、PC 的 `Evidence` 与实现侧定义）；
- HTTP/2、HTTP/3 的连接级 profile（覆盖表明文声明没有）；
- 活性、可完成性与时间（覆盖表第四节）；
- 不在冻结清单中的主线定义，例如 `BodyDev`、`Deviation`、`Downgrade.NameDev` 等偏差词汇。它们可以作为**已有的读取器定义**经 `of_parser` 嵌入（上表第二行），但词汇本身不属于 $P$。

### 5.2 什么算表示

`P3Core.SP` 可以容纳任意状态类型，所以任何字节读取器在语法上都是一个 SP（`p3-final.md`「冻结不主张的内容」）。这个上界不能当作表达能力的证据。v4 规定：

1. 组件的表示必须由**已有的 Rocq 项**给出：第 5.1 节对象类中的名字，或仓库中已有的读取器定义经 `of_parser`、`of_rel` 嵌入。登记 `term`（项的全名，脚本核对它存在于源码中）、`setting`（决策点或参数的取值）、`glue`（类型适配，没有时省略）与 `facts`（它表示的事实）。
2. 评价者为某个现象临时写出的函数（「令 $p(x) = \ldots$」）记为 `ad_hoc`，不算 `MET`。
3. 已有定义若是为表达该来源而加入的（v1 IC3 `introduced_for_source`），照常可用，但在 `introduced_for_source` 中登记，并分层报告。
4. 观察不得是专为该现象写出的谓词，也不得把结果写进组件的表示（v1 IC1）。

### 5.3 三个维度的判据（EVAL23）

对每个主分母现象 $h$，分别判定：

| 维度 | `MET` 的必要证据 | 明确不够 |
| --- | --- | --- |
| `component` | 来源事实中每个参与组件（`readings` 与 `trigger` 中的组件）都有表示：`components` 中逐个登记 `role`、`term`、`setting`、`facts`、`via`（经过的嵌入定理，直接属于 $P$ 时为空） | 只表示了一个组件；只给出组件的名字而不说明决策点取值；`ad_hoc` |
| `composition` | 来源事实中的拓扑（`topology` 与 `connection` 槽）是 $P$ 中一个组合：登记 `term` 与组合所需的前提 | 只说明「前端转发给后端」而不指出组合与前提；需要反馈、一般拓扑或多于覆盖范围的组件数 |
| `observation` | 来源报告的结果可表述为 $P$ 的一个观察：登记 `term`、覆盖的维度 `dimensions`，并说明观察怎样从组件表示与组合得到，而不引用结果。`dimensions` 必须包含边界、数目、归属、连接四维中基准已确定（值为 `yes` 或 `no`）的每一维；四维都未确定时为空表，`why` 说明观察区分了哪两种读写结果 | 观察是专为该现象写出的谓词；漏掉已确定的维 |

`representable` = 三项都为 `MET`（第 3 节）。

两条补充：

- **单组件拓扑。** 来源只涉及一个组件（基准 `legs` 为 `single`）时，组合退化为该组件自身：`term` 记该组件在 $P$ 中的项（例如 `P3Embed.of_parser`），`why` 写明是退化情形。报告单列这类现象的数目。
- **组件的角色。** `components` 登记读取、写出、翻译等每个角色；一个角色只在某个组合项的固定部分中出现（例如 `P3Chain.JProf` 的前端固定为 nginx 读取器模型）时，组合只对该角色由这一固定部分体现的现象成立，`why` 写明体现它的已有定理。

**后果维单独报告。** $P$ 的观察域（`Obs1`、`Obs`、`IObs`、`SObs`、`OObs`、`VObs`、`OObsOn`）都是对读写序列的观察，没有缓存内容、权限、凭据一类的应用层后果。后果维不计入 `observation` 的判定，`dimensions` 也不得包含它。报告单独公布后果维已确定的现象数：这些现象的后果超出了 $P$ 的观察，即使 `representable` 达到也是如此。

每个维度的 `MET` 还要登记 `strength`：

| 强度 | 含义 |
| --- | --- |
| `existing_term` | 表示所用的项全部已有；所需的嵌入或组合前提都有证明 |
| `conditional` | 表示所用的项全部已有，但用到的嵌入或组合定理有尚未消去的前提；前提逐条登记 |

### 5.4 嵌入定理审查（EVAL25）

`round-3/embeddings.json` 对表示中用到的每条嵌入或组合定理登记一行：名字、陈述散列、量词、前提（种类与状态同 v3 第 2.3 节）、它保持的观察，以及**不保持**的观察。脚本核对：表示的 `via` 只能引用这里登记的定理；定理存在于源码中，陈述散列一致。

### 5.5 轮次与评分

- `round-2b`（EVAL-F05–F08）：沿用 `round-2` 的评价对象与定理清单。`audit.json` 补 `basis`；`correspondence.json` 改为主张级；`ratings.json` 用 `eval-ratings/4`，连续等级 L1、L2 按 v4 的原因与强度重新登记，独立维度评价 `category` 与 `description`。
- 两个轮次都不评条件推导与 SD 判定：v4 中范围不含 L4 时，`conditional.verdict` 为 `NOT_ASSESSED`，`sd_verdict` 为 `not_assessed`（v3 的界线是 L3）。
- `round-3`（EVAL-III）：评价对象另加 P3 冻结清单的散列；新增 `embeddings.json`；`ratings.json` 的连续等级范围是 L1–L3（L1、L2 与 `round-2b` 相同，脚本核对），独立维度评价全部六项（`representable` 推出）。

## 6. 统计（EVAL29）

每轮公布：

- 连续等级的覆盖率（下界只数 `MET`；上界加上证据原因未达到的现象），与 v3 相同；
- 独立维度的覆盖率，同样给出上下界，上界加上 `strength` 为 `evidence` 的现象；表示维度另报 `no_known_representation` 的数目，它们不进上界，因为它们不是证据不足；
- 两条轨道并列的成绩单；
- `NOT_MET` 与 `UNKNOWN` 按 `strength` 的分布；
- `MET` 按 `strength`（`existing_term`、`conditional`）的分布，以及用到 `introduced_for_source` 定义的数目；
- 主张级对应关系的分布，以及由此推出的对、现象两层分布；
- 全部指标按来源家族、先验接触、证据可靠性与来源侧充分性分层。

## 7. 冻结

与 v3 第 6 节相同。`round-2` 保持原样；`round-2b` 与 `round-3` 是新的轮次，各自登记协议版本 4 与合并提交。轮次冻结后的更正形成再下一个轮次。

## 8. 评价者的独立性

与 v3 第 7 节相同。EVAL-F05–F08 与 EVAL-III 由执行 EVAL-I、EVAL-II 的同一个 Agent 完成，报告不得称为独立验证。
