# TD-L2-R1：TD-L2 的评价方法修订（TDL2-R01–TDL2-R06）

按用户 2026-12-23 的方法调整，TD-L2 不再用一个解释等级概括候选理论的全部能力，改为四个互相独立的维度。本轮只修订方法、来源分类与登记结构，并按新方法重新登记 TD-Σ v0.6（[`td-sigma-v0.6.md`](td-sigma-v0.6.md)）；v0.6 的原登记、冻结的 EVAL 材料、JDC 1.2 契约与原有统计都不改。

登记在 [`evidence/td-sigma/l2-r1.json`](../evidence/td-sigma/l2-r1.json)，由 `make check-td-sigma` 检查。与 SD 1.0 的对应用到的两条新定理在 [`theories/TSL2R.v`](../theories/TSL2R.v)，不含公理。按新方法对 TD-L2-II 三项主张的登记见 [`td-sigma-l2-ii-a.md`](td-sigma-l2-ii-a.md) 第 10 节。

**v0.6 的新登记：** D `PASS`，M `M3`（`FIXED_INSTANCE`），E `INSUFFICIENT`，G `NOT_TESTED`；与 SD 1.0 的对应 `SAME_INSTANCE`。TD-Σ v0.6 是第一项有实质数学解释价值的条件性机制解释。

## 任务

| 编号 | 工作 | 状态 | 登记 |
|---|---|---|---|
| TDL2-R01 | 正式定义 D、M、E、G 四个评价维度 | DONE | dimensions |
| TDL2-R02 | M0–M3 的准入条件与证据要求 | DONE | m_levels、requirements、dependence_kinds、scopes |
| TDL2-R03 | 区分直接观察、报告陈述、结果反推、外部假设 | DONE | origins |
| TDL2-R04 | 机制解释与 SD 安全性质的对应登记 | DONE | sd_status、assessments[].sd；新定理 TSL2R.skip_sd、TSL2R.sd_contrast |
| TDL2-R05 | 按新方法重新登记 v0.6 | DONE | assessments（L2-1） |
| TDL2-R06 | 检查器与报告模板；JDC 1.2 原有统计保留 | DONE | template、jdc；scripts/check-td-sigma.py 的 l2-r1 部分 |

## 1. 目标

机制解释的基本目标是 S ∧ P ∧ C ⊨ Q，且 Sat(S ∧ P ∧ C)。更强的形式是 S ∧ P∖D ∧ C ⊨ (Q ⇔ D)：在限定范围内，组件属性 D 对现象 Q 必要且充分。其中 P 为组件 Profile，S 为形式化协议语义，C 为输入、环境与执行条件，Q 为待解释的历史现象。

历史报告可以作为 Profile 实例化的依据；具体实现的独立验证不是机制解释的准入条件，归 E 维度单独评价。

## 2. 四个维度（TDL2-R01）

| 维度 | 问题 | 地位 | 取值 | 规则 |
|---|---|---|---|---|
| D（Description） | 能否准确表达历史现象 | 基础要求 | `PASS`、`PARTIAL`、`FAIL` | 主张的每一部分都能在模型中写出为 PASS；有部分写不出（NOT_COVERED）为 PARTIAL；现象本身写不出为 FAIL |
| M（Mechanistic Explanation） | 能否从组件行为推导现象 | 主要目标 | `M0`、`M1`、`M2`、`M3` | 见 m_levels |
| E（Evidence Independence） | 组件行为是否有独立证据 | 单独评价 | `INDEPENDENT`、`PARTIAL`、`INSUFFICIENT` | 前提里有结果反推或外部假设，或机制只出自与结果同源的材料，不能是 INDEPENDENT；机制前提有与报告无关的依据（实现源码、其他来源、IV 的证明）而仍有缺口为 PARTIAL |
| G（Generalization） | 冻结模型后能否解释未参与设计的案例 | 后续主要目标 | `NOT_TESTED`、`PASS`、`PARTIAL`、`FAIL` | 只在 TD-L2-III 冻结定义与参数规则、由独立流程评价时给出；此前一律 NOT_TESTED |

## 3. 机制解释的等级与准入条件（TDL2-R02）

| 等级 | 定义 | 需要 |
|---|---|---|
| M0 | 只能描述或重述现象 | — |
| M1 | 存在与历史现象一致的模型见证 | `WITNESS` |
| M2 | 从明确的组件行为及附加条件推导历史后果 | `WITNESS`、`DERIVATION`、`REQUIREMENTS` |
| M3 | 在明确限定的模型范围内，建立关键组件行为与后果的必要性、充分性或其他有区分力的依赖关系 | `WITNESS`、`DERIVATION`、`REQUIREMENTS`、`DEPENDENCE` |

- `WITNESS`：至少一个已证结论，在模型中给出与现象一致的执行（登记为 witness）。
- `DERIVATION`：至少一个已证结论，以组件行为与登记的条件为前提推出现象（登记为 derivation），并给出它的范围。
- `REQUIREMENTS`：五项不可放松的要求都通过（requirements）。
- `DEPENDENCE`：至少一条依赖关系（dependence），指向必要、充分、等价、当且仅当或不可能的已证结论，写明是哪一个组件行为、在什么范围内。

依赖关系的种类：`NECESSARY`（必要性）、`SUFFICIENT`（充分性）、`IFF`（当且仅当）、`EQUIVALENCE`（等价）、`IMPOSSIBLE`（不可能性）。依赖关系逐条登记种类，不合并成等级：M3 不要求覆盖所有实现，也不要求充要条件；同为 M3 的两项解释，数学结论可以很不同。见证本身只能登记充分性（它说明这一行为足以产生后果）。

范围：`FIXED_INSTANCE`（固定输入或固定实例）、`MODEL_FAMILY`（一个参数化的模型族（例如任意偏差、任意配置））、`GENERAL`（一般性定理）、`IMPLEMENTATION`（真实实现的保证）。

五项不可放松的要求，M2 与 M3 都要逐项通过，并写明理由：

- `LOCALITY`：组件局部性：Profile 只表达组件自身的行为，不直接编码整个系统的待解释结果。
- `PROPERTY_INDEPENDENCE`：性质独立性：SD 与评价目标独立定义，不针对具体案例修改。
- `NON_CIRCULAR`：非循环性：历史结果不作为自身的前提；由结果反推的行为标记为假设。
- `JOINT_SAT`：联合可满足性：所有必要条件能在声明的模型层面同时成立。
- `SCOPE`：适用范围透明：固定实例、模型族、一般定理与实现保证明确区分。

## 4. 事实的来源（TDL2-R03）

| 类 | 含义 | 作前提时标为假设 |
|---|---|---|
| `OBSERVED` | 直接观察：来源把它写成自己测得的行为或结果 | 可以 |
| `REPORTED` | 报告陈述：来源陈述的组件行为，没有说明是观察到的 | 可以 |
| `INFERRED_FROM_OUTCOME` | 结果反推：来源从观察到的结果推断的组件行为 | 必须 |
| `EXTERNAL_ASSUMPTION` | 外部假设：TD 为推导加入的前提，来源没有写 | 必须 |

旧登记里 inferred_from_outcome 为 LIKELY 的事实归入结果反推；POSSIBLE、UNKNOWN 归入报告陈述，但作为前提时标记为假设；所有 AS 都是外部假设。E 维度不能是 `INDEPENDENT`，只要前提里有假设、外部假设，或机制只出自与结果同源的材料。

## 5. 与 SD 1.0 的对应（TDL2-R04）

机制解释推导的是读方观察（读出几条请求、读出什么）。观察与安全性质之间的一步单独登记，不把观察的推导当作完整的安全性质证明。每一条推导结论都要登记一项：

- `SAME_INSTANCE`：用这一解释自己的见证，证明了 TS-Σ 成员系统的 SD 结论。
- `SAME_SYSTEM`：同一成员系统的 SD 结论已证，但用的是另一见证。
- `SHAPE_ONLY`：成员之外的系统上，证明了与 SD 同形的性质（Refine.NoSmuggle 的形状）。
- `OBSERVATION_ONLY`：只推导了读方观察，没有 SD 结论。

v0.6 的这一步现在已证，用的是 v0.6 自己的见证 `TSL2.kw`：

- `TSL2R.skip_sd`：任何跳过这一请求（POST /x）内容的偏差 d，都使 MDEV 成员系统（`Pair.ngx_front`、d、strict）不满足 SD。
- `TSL2R.sd_contrast`：同一前端下，RFC 后端满足 SD，而这样的 d 不满足。

只有一个方向。不跳过这一请求不说明偏差安全，因为 SD 对前端的所有写出量化。

## 6. 按新方法重新登记 v0.6（TDL2-R05）

裁决来自用户 2026-12-23 的裁决：

| 评价项目 | 结果 |
|---|---|
| 形式化描述 | 通过 |
| 模型内联合可满足性 | 通过 |
| 组件行为到后果的数学推导 | 通过 |
| 固定实例内的必要性与充分性 | 通过 |
| 机制解释 | M3，限定实例 |
| 历史机制事实独立性 | 不充分 |
| 跨案例泛化能力 | 尚未验证 |
| JDC E_cond | 仍按原契约待审 |
| JDC E_cond_apart | 证据不足 |

两项限定：

- FA-1b 很可能来自原作者对结果的反推，只能作为机制假设；当前证明说明这一机制能够解释现象，尚未独立确认历史事件的实际成因。
- 核心定理直接证明的是读方观察；与 SD 1.0 的对应另行登记（sd），观察的推导不等于安全性质的证明。

- D：`PASS`。P1–P4 都在模型中写出。
- M：`M3`，范围 `FIXED_INSTANCE`。见证 `MC-10`、`MC-4`、`MC-9`；推导 `MC-1`。
  - 依赖 `IFF`（MC-1，`FIXED_INSTANCE`，任意内容偏差 d）：后端是否跳过这一请求（POST /x）的内容
  - 依赖 `EQUIVALENCE`（MC-2，`FIXED_INSTANCE`）：跳过这一请求的内容与把 Content-Length 读成 0
  - 依赖 `NECESSARY`（MC-3，`FIXED_INSTANCE`，所有接受这一输入的 RFC Profile）：后端偏离 RFC 的读法
  - 依赖 `NECESSARY`（MC-7，`MODEL_FAMILY`，nginx 前端下的任意请求序列）：后端的内容偏差在非空内容上生效
  - LOCALITY `PASS`：前端是 nginx 的转发模型（Pair.ngx_fwd），后端是带偏差 d 的读方（BodyDev.be_xspec）；读出两条请求是 be_stream 对字节算出的，不在任何一个组件的定义里
  - PROPERTY_INDEPENDENCE `PASS`：现象 Q 是 be_stream 的输出，SD 是 TS-Σ 成员上早已定义的 TSCand.SD；两者都没有为 v0.6 修改
  - NON_CIRCULAR `PASS`：结果片段 FA-1c 只作 TARGET；FA-1b 是结果反推，登记为假设
  - JOINT_SAT `PASS`：MC-10（TSL2Link.joint_model）：五项条件在模型层有共同见证
  - SCOPE `PASS`：固定输入、任意偏差；真实 C 执行的存在性、IV 的 MI3-P1 前提都登记在 v06 的条件里
- E：`INSUFFICIENT`。后端机制 FA-1b 是同源的结果反推；其他来源（FA-4、FA-5、FA-7、FA-8）只是同一类机制的其他实例，没有观察这一后端。
- G：`NOT_TESTED`，等 TD-L2-III。
- 来源：FA-1a `REPORTED`；FA-1b `INFERRED_FROM_OUTCOME`（假设）；FA-1c `OBSERVED`；FA-2 `REPORTED`；FA-3 `REPORTED`；FA-4 `REPORTED`；FA-5 `REPORTED`；FA-6 `REPORTED`；FA-7 `REPORTED`；FA-8 `REPORTED`；AS6-1 `EXTERNAL_ASSUMPTION`（假设）；AS6-2 `EXTERNAL_ASSUMPTION`（假设）；AS6-3 `EXTERNAL_ASSUMPTION`（假设）；AS6-4 `EXTERNAL_ASSUMPTION`（假设）；AS6-5 `EXTERNAL_ASSUMPTION`（假设）。
  - FA-1b：原文是后端“evidently”忽略它，从结果推断：只能作为机制假设，当前证明说明这一机制能够解释现象，没有确认历史事件的实际成因。
  - FA-1c：结果片段只作 TARGET。
- 与 SD 1.0：MC-1 `SAME_INSTANCE`（`TSL2R.skip_sd`、`TSL2R.sd_contrast`、`TSCand.dev_refuted`）。新增两条定理：任何跳过这一请求内容的偏差，都使（nginx 前端、这一后端、strict）这一 MDEV 成员系统不满足 SD，用的见证就是 v0.6 的 kw；RFC 后端在同一前端下满足 SD。只有一个方向：不跳过这一请求不说明偏差安全，因为 SD 对前端的所有写出量化。
- TD 内部等级仍为 `CONDITIONAL_EXPLANATION`，记在 v06.json 里，不改。

## 7. 报告模板与检查器（TDL2-R06）

此后每份历史解释报告按下面的结构写，检查器对每份报告用同一段检查：

1. 主张与选择：主张、来源、部分（P1…）
2. 事实：每条事实的用途（PREMISE、TARGET、CONTEXT）与来源分类（OBSERVED、REPORTED、INFERRED_FROM_OUTCOME、EXTERNAL_ASSUMPTION）；假设标出
3. 条件与五项审查；联合可满足性
4. 结论：已证定理，种类（WITNESS、IFF、NECESSARY…）与范围
5. 四个维度：D、M（见证、推导、依赖关系、五项要求）、E、G
6. 与 SD 1.0 的对应
7. TD 内部等级与 JDC 1.2 的正式评价，分开登记
8. 未覆盖的部分与失败分类

检查器（`scripts/check-td-sigma.py` 的 l2-r1 部分）检查：

- 四个维度、M0–M3、五项要求、四类来源、四种 SD 状态都已定义，高一级的准入条件包含低一级的；
- 每项登记的 M 等级满足它的准入条件：见证与推导是报告里的结论，五项要求都 PASS 且有理由，M3 至少有一条指向必要、充分、当且仅当、等价或不可能定理的依赖关系，见证只能登记充分性；
- 每条事实与 AS 都有来源分类；结果反推与外部假设必须标为假设；旧登记 LIKELY 的必须是结果反推，POSSIBLE、UNKNOWN 的前提必须标为假设；TARGET 不能是假设；
- 前提里有假设或同源机制时，E 不能是 INDEPENDENT；G 在冻结前只能是 NOT_TESTED；
- 每条推导结论都有 SD 对应，除 OBSERVATION_ONLY 外都要引用已有定理，SAME_INSTANCE 与 SAME_SYSTEM 要有 TS-Σ 成员上的定理；
- JDC 1.2 的表与 v0.6 的原表一致。

## 8. JDC 1.2

JDC 1.2 契约、四类证据与原有统计不变；v06.json 的 jdc 表不改。D、M、E、G 是 TD 的评价维度，与 JDC 的正式等级分开统计。

| 类 | 状态 |
|---|---|
| E | NOT_ADMITTED |
| E_apart | NOT_ADMITTED |
| E_cond | PENDING_JDC |
| E_cond_apart | INSUFFICIENT |

## 暂缓

L3、完整的实现细化、一般判定算法、新的元理论、G 维度的评价（TD-L2-III）。
