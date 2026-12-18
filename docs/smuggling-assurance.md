# 主线安全定理与 K3 的关系（SD56）

本文把 SD 分支的正式定义（K3，`SDSpec.SmugglingFree`，见 `smuggling-k3-spec.md`）放进主线的证据链（`assurance.md`）里看：主线已有的哪些定理推出 K3，哪些只是形式相近而还没有连到 K3。主线的 Assurance Matrix 本身由主线维护；本文合并后，Matrix 里只加一行指向这里（见第 4 节）。

## 1. 关系一览

| 主线定理 | 它证明的性质 | 与 K3 的关系 | 连接定理 | 状态 |
| --- | --- | --- | --- | --- |
| `CompTrace.trace_safe`（`Reach s -> Inv s`） | 执行模型的不变式：读方的报文都是写方报文的前缀 | **参与推出 K3，不单独推出**（SD-R24）：`Inv s ⇒ SDSpec.SmugglingFree` 不成立。还要三个前提：`MsgFaithful`（报文终点）、每次写入非空、执行记录与状态的对应（`SDH1.runrec_inv`）。关闭读取的研究已说明，只靠执行不变式定不出报文终点 | `SDContract.exec_ends_nms` 用 `trace_safe` 得到报文终点；`SDH1.runrec_inv` 得到起点；二者合成 `SDSpec.exec_smuggling_free` | 已证 |
| `CompTrace.trace_safe_wb` | 在 `mr_suffix` 与 `WellBehaved` 下的同一结论 | 前提更强，同样推出 K3 的前提（`accept_stable` 由 `stable_of_well_behaved` 给出） | 经 `trace_safe` | 已证 |
| `Refine.NoSmuggle F be` | 观察序列是转发序列的前缀（报文**内容**层） | **尚未连到 K3**：`SDRelations.refine_nosmuggle_encoded` 只把它化为 `PrefixFree`，比较的是报文值，不是字节边界 | `SDRelations.refine_nosmuggle_encoded`（只到 `PrefixFree`） | 缺口，记为 O25 |
| 各配对定理（前端类 × 后端类 ⇒ `NoSmuggle`） | 同上，针对具体 profile | 经 `NoSmuggle`，同样未连到 K3 | 无 | 缺口，同 O25 |
| 主线 INT：`ImplSD.pool_sd_k3`、`pool_sd_free` | nginx 写出边界（`SDH1.ends`）与后端消耗（`SDH1.RunRec`）不构成 `MsgViolation`，即满足 `SDSpec.SmugglingFree` | **就是 K3**（实现精化层，请求方向）；`pool_sd_k5` 另证 ¬Swallowed、¬Desync，`pool_sd_instance` 证明第 j 条报文就是第 j 次写出 | `ImplSD.not_violation_free`（¬MsgViolation ⇒ SmugglingFree，不需要 UWF/DWF） | 已证（PR #227，5cb61d2） |
| 主线 INT：`rr_sd_k3_resp`、`rr_sd_free_resp` | 响应方向的 K3 | K3 的响应方向实例；需要 `r_bad = false` 与 `ExchangeRefinesOn ResponseDomain`（RC 起由 `ExchangeRefines` 收窄，后者经 `ImplRR.refines_on` 仍蕴含它，见 `docs/response-contract.md`）；违约读者的反例 `ImplSDWit.naive_resp_k3` | 同上 | 已证 |
| 主线 INT：`int_secure` | 双向 K3 与请求响应对应的组合 | 组合定理；非空见证 `ImplSDWit.int_sat` | — | 已证 |

K4（`RefViolation`）不连到主线：主线模型没有 `hs`、`gs`（头部解释），所以 K4 在主线上无法陈述。这符合 v7 的决定：K4 是诊断量，不是走私定义。

## 2. 证据层次

| SD 结论 | 证据等级（`smuggling-evidence-levels.md`） | 在主线四层中的位置 |
| --- | --- | --- |
| `SDSpec.SmugglingFree` 的定义与 `smuggling_iff` | L6 一般定理 | 规范层：定义是否就是「走私」，靠第 3 节的外部证据与人工判断 |
| `exec_smuggling_free` | L6 | 逻辑层已证；前提 `faithful_tr`、`accept_stable`、`MsgFaithful` 属于实现层 |
| INT 的 `pool_sd_k3` 等 | L7 实现精化 | 实现层：依赖主线的函数模型与真实代码的对应（`assurance.md` 第 3、4 节） |
| 16 类外部攻击的编码与归约 | L1、L2 | 规范层；独立复核 O22 未完成 |

L3–L7 不是线性排序：L7 不包含 L1–L2 回答的「定义是否对」，L1–L2 也不回答「实现是否满足」。

## 3. 可信假设如何对齐

| K3 的假设（`smuggling-k3-spec.md` 第 4 节） | 主线中对应的东西 |
| --- | --- |
| A1 写方意图可观察 | 主线把前端写出的字节当作意图（`s_fwd`、`SDH1.ends`），与 A1 一致；对 nginx，由主线的实现层证据支撑 |
| A5 `accept_stable` | 主线 `stable_of_well_behaved`（由 `mr_suffix` 与 `WellBehaved` 推出） |
| C1 `MsgFaithful` | 主线读方契约；具体后端由各自的精化证明给出 |
| E 外部证据编码 | 主线没有对应物；属于 SD 的规范层证据 |

## 4. 待办

- **Matrix 链接行**：已加在 `assurance.md` 第 4 节（v8）。
- **O22**：未看过结果的人做独立复核。
- **O25**（SD-R25）：研究 `Refine.NoSmuggle` 与 `SDSpec.SmugglingFree` 两种规范之间的精化条件。不预设一般蕴含成立；可以接受的结论是：只有加上额外的观察条件（例如报文值能还原成字节边界）和编码条件时，才有蕴含。
