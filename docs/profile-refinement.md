# Profile 精化审计（E03）

本文是 End-to-End Composition & Proof Migration 阶段第 E03 项，Rocq 部分在 `theories/ProfileRefine.v`。它回答两个问题：各种 Profile 之间是什么数学关系；Profile 更新时，哪些已证结论可以靠精化定理直接复用。

## 1. 三个概念分开

| 概念 | 定义 | 定理 |
| --- | --- | --- |
| 语义精化（Semantic Refinement） | `RefinesBy S mr' mr`：具体读者 `mr'` 接受的地方，抽象读者 `mr` 也接受，剩余字节与关闭标志相同，两个请求在观察映射 `S` 下相关 | `ProfileRefine.refines_eq`（`S = eq` 时就是 `CompRefine.accept_subset`）、`refines_trans`、`mstream_refines` |
| 观察精化（Observation Refinement） | 更强的观察推出更弱的观察 | `CompObs.obsby_weaken`、`CompSpec.prefix_by_impl`（未改） |
| 安全保持（Safety Preservation） | `RefinesBy S mr' mr ∧ Safe_R(mr) ⇒ Safe_{S;R}(mr')` | `ProfileRefine.safety_preservation` |

安全保持只对**在接收方序列上取前缀封闭**的性质成立（`prefix_by R (mstream _ fuel x) s`），这正是「行为包含」足以推出安全的原因；`CompSpec.prefix_closed` 说明所有 `CompSpec` 性质都是这一类。精化是对整段输入的读者定义的；`CompTrace` 轨迹层面的包含 `Traces(Impl) ⊆ Traces(Profile)` 见第 5 节（`theories/TraceRefine.v`，[`trusted-base.md`](trusted-base.md) U5）。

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

## 5. 轨迹精化（U5，`theories/TraceRefine.v`）

整段输入上的 `RefinesBy` 不看后端什么时候停下：`open_mr` 把关闭标志一律置为 `false`。`CompTrace` 的系统里，关闭标志决定后端是否继续读，所以轨迹层要比较的是两个**系统**，不是两个读者在同一段输入上的结果。

| 定理 | 内容 |
| --- | --- |
| `TraceRefine.RefinesClose S mr' mr` | 具体读者接受时，抽象读者以同一剩余接受，请求在 `S` 下相关，且抽象读者关闭时具体读者也关闭。具体读者可以更早关闭（关闭总是允许的，`CompTrace.SBClose`），但不能在抽象读者停下的地方继续读；拒绝与等待不受约束 |
| `TraceRefine.trace_refines` | 具体系统从 `init` 出发的每一次运行，都对应抽象系统的一次运行，终态相关（`StRel`：前端一侧、投递、位置、关闭状态相同，已提交列表逐项 `S` 相关）。事件序列是把具体的每次读改标（`TrMap`）：等待删去，拒绝改为关闭，带关闭的接受改为接受后再关闭；写出、中止、投递原样保留 |
| `TraceRefine.trace_safety_preservation` | 抽象系统的轨迹不变量（`CompTrace.Inv`，关系 `R`）对具体系统的每个可达状态在 `S;R` 下成立：任意交错下每个时刻的请求前缀、边界不变量、中止规则 |
| `TraceRefine.close_matters` | 只比较忘掉关闭标志的读者不够：两个读者忘掉关闭标志后 `RefinesBy eq` 成立，但不满足 `RefinesClose`；具体系统可达一个已提交两个请求的状态，而抽象系统的每个可达状态至多提交一个 |
| `TraceRefine.profile_trace_refines` | `profile_le p q` 时，带关闭标志的 profile `p` 读者（`Stream.spec_mr p`）对从不关闭的 `q` 读者（`open_mr q`）满足 `RefinesClose req_sim` |
| `TraceRefine.profile_trace_safe`、`h1_profile_trace_safe` | 由上两条：对 `open_mr q` 证明的轨迹性质，对更严格的 `p`（关闭标志在内）在 `req_sim` 下成立；对 `qw_ok` 写出给出具体实例（`open_faithful`、`open_stable`） |

所以 Profile 收紧时，轨迹层的结论也不必重证：`Traces(spec p) ⊆ Traces(open q)`（改标意义下）。

### 5.1 两个都带关闭标志的 profile（`theories/CloseExec.v`）

RFC 允许任何时候关闭连接（RFC 9112 §9.3），`Spec.Req` 的 `close` 是非确定的；但两边比较的是可执行语义 `Exec.spec`，它只在必须关闭时关闭：`close = forced || negb (persistent minor fs)`。这个值只取决于读出的请求：

| 定理 | 内容 |
| --- | --- |
| `CloseExec.close_of`、`spec_close_canon` | 规范关闭标志：分帧强制关闭（Transfer-Encoding 与 Content-Length 同在，或 HTTP/1.0 的 chunked）或不持久。任何 profile 的解析器给出的关闭标志都等于它所接受请求的 `close_of` |
| `CloseExec.Req_close_of`、`Req_close_of_allowed`、`Req_policy_close` | `close_of` 是 `Req` 允许的最小关闭标志：`close_of r = true` 时 `Req` 的关闭标志必为真；`close_of r` 本身被允许；任何被接受的请求也都允许关闭（策略关闭） |
| `CloseExec.exec_fuel_complete_close`、`spec_complete_close` | 完备性带上关闭标志：`Req p x r rest c` 时解析器以同一剩余接受，请求 `req_sim` 相同，且解析器关闭蕴含 `c` 为真 |
| `CloseExec.spec_close_agree` | 两个 profile 对同一输入都接受时，关闭标志相同、剩余相同、请求 `req_sim` 相同；不需要 `profile_le` |
| `CloseExec.stricter_refines_close` | `profile_le p q` 时 `RefinesBy req_sim (Stream.spec_mr p) (Stream.spec_mr q)`（关闭标志相等） |
| `TraceRefine.profile_trace_refines_close`、`profile_trace_safe_close`、`h1_profile_trace_safe_close` | 由上：两个都带关闭标志的系统之间 `RefinesClose req_sim`，对 `spec_mr q` 证明的轨迹性质对 `spec_mr p` 在 `req_sim` 下成立；`qw_ok` 写出的实例（`close_faithful`、`close_stable`） |

所以对 `profile_le` 下的所有 RFC profile，带关闭标志的轨迹精化是一条统一定理，不需要逐对证明。`close_matters` 仍然成立：它说明一般读者之间只比较忘掉关闭标志的结果不够，与这里的结论不矛盾。关闭的三种来源在模型里分开：协议要求的关闭是 `close_of`（解析语义）；部署或实现的策略关闭是 `Req` 允许而解析器不选的那部分（`Req_policy_close`），策略不同的实现之间没有一般的有向精化；网络、超时、对端断开是轨迹层的 `CompTrace.SBClose` 事件。

