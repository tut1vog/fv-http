# Profile 精化审计（E03）

本文是 End-to-End Composition & Proof Migration 阶段第 E03 项，Rocq 部分在 `theories/ProfileRefine.v`。它回答两个问题：各种 Profile 之间是什么数学关系；Profile 更新时，哪些已证结论可以靠精化定理直接复用。

## 1. 三个概念分开

| 概念 | 定义 | 定理 |
| --- | --- | --- |
| 语义精化（Semantic Refinement） | `RefinesBy S mr' mr`：具体读者 `mr'` 接受的地方，抽象读者 `mr` 也接受，剩余字节与关闭标志相同，两个请求在观察映射 `S` 下相关 | `ProfileRefine.refines_eq`（`S = eq` 时就是 `CompRefine.accept_subset`）、`refines_trans`、`mstream_refines` |
| 观察精化（Observation Refinement） | 更强的观察推出更弱的观察 | `CompObs.obsby_weaken`、`CompSpec.prefix_by_impl`（未改） |
| 安全保持（Safety Preservation） | `RefinesBy S mr' mr ∧ Safe_R(mr) ⇒ Safe_{S;R}(mr')` | `ProfileRefine.safety_preservation` |

安全保持只对**在接收方序列上取前缀封闭**的性质成立（`prefix_by R (mstream _ fuel x) s`），这正是「行为包含」足以推出安全的原因；`CompSpec.prefix_closed` 说明所有 `CompSpec` 性质都是这一类。精化是对整段输入的读者定义的；`CompTrace` 轨迹层面的包含 `Traces(Impl) ⊆ Traces(Profile)` 还没有定理（[`trusted-base.md`](trusted-base.md) U5）。

`CompRefine` 只有精确版本（接受时请求逐字相同）。真实 Profile 之间的关系要松一些：两个 RFC Profile 可以把同一条请求读成 `SpRun.req_sim` 意义下相同的两个请求（obs-fold 读成不同个数的 SP），所以这里给的是带观察映射的版本。

## 2. 五类 Profile

| 类型 | 要回答的问题 | 在本仓库里是什么 | 定理 | 结论 |
| --- | --- | --- | --- | --- |
| RFC 合法选择 | 是否属于规范允许的行为 | `ProfileSets.RfcReqProfile` 中的 `Profile` 记录 | `ProfileRefine.rfc_choice_agree`（两个 profile 都接受时，读法在 `req_sim` 下相同、停在同一字节，即 `Ambiguity.req_unique`） | 彼此不精化；配对定理对任意 `q` 陈述，选择不影响结论 |
| 更严格的实现 | 是否只缩小可接受行为 | `profile_le p q` | `ProfileRefine.stricter_refines`、`strict_refines_all`、`all_refine_lenient`、`stricter_close` | 是语义精化（观察映射 `req_sim`）；`profile_update_keeps`：Profile 收紧后原有的每条单跳性质在 `req_sim` 下保持 |
| 兼容性扩展 | 是否改变原有语义保证 | 接受比模型多；本仓库里唯一的是 `ws_colon`，已在请求 Profile 之外（`ProfileSets.raw_not_rfc_req`） | `ProfileRefine.extension_not_refinement`（基于 `CompRefine.over_accept_unsound`） | 不是精化；只靠精化不能复用结论，需要自己的 faithful 引理 |
| 实现偏差 | 是否有独立的行为定义 | nginx、HAProxy、llhttp、Pingora 的函数模型（各自有偏差见证） | `ProfileRefine.deviation_enters_by_gamma`（即 `Refine.compose`） | 经各自的 faithful 引理进入 `Refine.gamma`，不经 Profile 精化；HAProxy、llhttp 的字段节另有对 `hap_profile`、`node_profile` 的全称精化（`ProfileSets` 的 `P_verified`） |
| 未知行为 | 是否被明确列为外部假设 | `go_be`、`envoy_be`、`tomcat_be`、`apache_be` 这些后端类 | `ProfileRefine.unknown_is_premise` | 配对定理是关于「类中每个成员」的定理；真实程序属于该类是外部假设（[`trusted-base.md`](trusted-base.md) X 类） |

## 3. 具体 Profile 怎样实例化通用精化定理

- `strict ⊑ p ⊑ lenient`（对任意 `p`）：`strict_refines_all`、`all_refine_lenient`。所以对 `lenient` 证明的单跳前缀性质，经 `safety_preservation` 对任何 Profile 成立（读法只差 `req_sim`），这正是 `Ambiguity.req_unique` 背后的结构。
- 真实请求 Profile（`ProfileSets.real_req_profiles`）都在 `P_RFC_req` 里（`real_req_rfc`），因此都落在 `strict ⊑ · ⊑ lenient` 的区间内。
- 实现模型（`be_ngx`、`be_hap`、`be_node`、Pingora）不是某个 Profile 的精化：它们有偏差（偏差见证在各自文件里），配对结论来自写出类上的 faithful 引理。`CompInst.accept_subset_nosmuggle` 是唯一用到「实现精化模型」方向的定理（`Refine.accept_subset`，精确版本）。
- 未知行为的后端类只在配对定理的前提里出现，没有任何精化定理把它们和 Profile 联系起来。

## 4. 本轮之后 Profile 更新怎样复用

- 收紧（`profile_le p q`，或者从 Profile 记录里关掉一个 RFC 自由度）：用 `profile_update_keeps`，不用重证。
- 在 RFC 自由度之间换（既不更严格也不更宽松）：配对定理本来就对所有 `q` 成立；完整观察下的 `InstH1.h1_full` 也是。
- 放宽到 RFC 之外（兼容性扩展）：需要新的 faithful 证明，`extension_not_refinement` 说明这一步不能省。
- 实现版本升级（新偏差）：需要重证该实现的 faithful 引理；它下游的配对定理经 `compose` 自动更新。
