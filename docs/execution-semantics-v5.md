# 执行语义 ES-IV-A：逻辑请求身份与重试授权（ES41–ES50）

ES-I 到 ES-III-B 用位置建立对应：前端第 j 个提交、第 2 跳第 j 个写出、后端第 j 个提交是同一个请求。重试打破这个对应：一个逻辑请求可以有多次转发尝试，每次尝试都可能被后端提交。本阶段建立一个抽象模型，把三种身份分开，把重试授权写成显式策略，然后研究边界完整性、尝试完整性、重试授权、每尝试至多一次、每逻辑请求至多一次这五个性质之间的蕴含与非蕴含。

本阶段只建立抽象的身份与策略模型，不涉及连接、连接池或调度。SD v1.0、ES-I 到 ES-III-B 的定义与定理一处未改。逻辑请求至多提交一次不是公理，在一般情况下也不成立。逻辑身份不从内容推断。后端的协议提交不等于应用成功。

文件：
- `theories/ESRetry.v`：ES42–ES48（模型、不变式、两种至多一次、生命周期、禁用重试）
- `theories/ESRetryEmbed.v`：ES48（ES-III-B 嵌入）
- `theories/ESRetryWitness.v`：ES49–ES50

检查：`scripts/check-es.sh`。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| 三种身份（ES42） | 逻辑请求是前端提交列表中的位置；尝试是尝试表中的位置，记录它转发的逻辑请求、是首次还是重试、完成状态和读端是否关闭；后端提交是提交列表中的位置，记录它读自哪次尝试。来源链为：提交 → 尝试 → 逻辑请求 | `ESRetry.att`、`ESRetry.rs`、`ESRetry.RStep` |
| 显式授权（ES43） | `RetryPolicy` 决定在给定尝试表下能否再试某个逻辑请求。模型的步骤不查策略，执行历史记录每次重试发生时的尝试表；`Authorized P h` 表示历史中每次重试都被 `P` 允许。授权不能从「存在多个尝试」推出 | `ESRetry.RetryPolicy`、`ESRetry.Authorized` |
| 来源与唯一性（ES44） | 每个执行上：每次尝试都有来源（重试之前有同一请求的首次尝试），每个逻辑请求至多一次首次尝试，每个提交对应一个已提交的尝试，每个已提交的尝试都有提交 | `ESRetry.es_r_inv` |
| 两种至多一次（ES45） | 每尝试至多一次：在每个执行上成立，无论有无重试。每逻辑请求至多一次：一般不成立；当所有重试都由 `SafeRetry` 授权时成立（只在先前的每次尝试都已死亡时才重试） | `ESRetry.es_attempt_amo`、`ESRetry.es_safe_logical_amo` |
| 尝试生命周期（ES46） | 尝试的身份不变，状态沿 ES35 的偏序只前进，读端关闭不可逆，死亡的尝试保持死亡 | `ESRetry.es_att_step`、`ESRetry.es_att_star` |
| 逻辑请求生命周期（ES47） | 聚合状态：未尝试、进行中、全部死亡、提交一次、提交多次。各自由尝试与提交刻画。提交次数单调不减；「提交多次」恰为违反每逻辑请求至多一次。聚合状态不单调：全部死亡后可以因重试回到进行中 | `ESRetry.lstat_of`、`ESRetry.es_lstat_spec`、`ESRetry.es_ncom_mono`、`ESRetry.es_lmulti_iff`、`ESRetryWitness.w_safe` |
| 禁用重试（ES48） | 在 `NoRetry` 下，所有尝试都是首次，逻辑请求到尝试是单射，每逻辑请求至多一次成立，没有「提交多次」。ES-III-B 每个可达状态读成本模型后，满足全部不变式；尝试 i 就是逻辑请求 i，状态是 `rst y i`，抽象边界一致性 `BoundaryOK` 成立。这是状态层面的结论，执行层面的结论见 ES-IV-B（v6 的 ES56） | `ESRetry.es_noretry`、`ESRetryEmbed.es_y_retry_embed` |
| 蕴含与非蕴含（ES49） | 见第 5 节。重复提交与抽象边界一致性 `BoundaryOK` 相互独立；`BoundaryOK` 不是 SD 的边界完整性，SD 意义下的结论见 v6 的 ES58–ES59 | `ESRetryWitness.es_retry_independent` |
| 实例（ES50） | 重复提交、无重试的边界失败、未授权但只提交一次、安全重试、同内容不同身份，各一个执行 | `ESRetryWitness.w_dup`、`ESRetryWitness.w_smuggle`、`ESRetryWitness.w_unauth`、`ESRetryWitness.w_safe`、`ESRetryWitness.w_same` |

## 1. ES41：依赖一对一映射、位置恒等与唯一提交的定义与定理

| 位置 | 依赖 | 重试下的情况 |
| --- | --- | --- |
| `SDExecution.policy` 的 `p_fanout` | 显式声明「一个上游请求可被提交多次」 | 已有。重试和镜像在 SD 层就是 `p_fanout = true` 的策略 |
| `SDExecution.one_to_one` | `p_fanout = false` | 重试下不适用 |
| `SDCorrespondence.Injectivity`（及 `ProvFree` 中的同名条款） | 仅当 `p_fanout = false` 时要求单射 | 条件式定义，重试下自动放开 |
| `SDTrans.TransInj` | 两个写出来自同一提交则相等 | 重试直接违反：`SDTrans.retry_dup` |
| `SDTransJoint.idown`、`SDTransH23.srcw` | 归属与来源都是位置恒等（第 p 个读出归第 p 个写出） | 重试下不再成立；需要尝试层的来源映射 |
| `SDTransMulti.Own`、`SDTransMulti.CommitOnce` | 每个提交在全局轨迹中只出现一次 | 是对提交事件的唯一性，不是对逻辑请求；重试下仍有意义，对应本模型的每尝试至多一次 |
| `ESAbort.XInv`、`ESClose.YInv` | `s_fwd = map fwd W`，`W` 是前端提交的前缀 | 位置对应；重试下第 2 跳写出不再是提交前缀的映像 |
| `ESClose.rst`、`ESAbortTrace.kind` | 状态与结局按位置 j 索引 | 在本模型中变成尝试级状态（第 4 节） |
| `ESAbortTrace.xtrace` 的 `GStart 2 j j` | 写出 j 的来源是提交 j | 重试下来源需要通过尝试来表达 |
| `SDSanity.retry_policy_dependent`、`SDRelations.provfree_not_prefix_retry`、`SDLayers.classify_duplicate` | SD 已经分析过重试轨迹：在声明了重试的策略下合法，在一对一策略下违反策略合规，但不违反结构完整 | ES49 的依据之一 |

结论：SD 的定义层（`policy`、`ProvFree`、`SDLayers` 的三层）已经为扇出留了位置；位置恒等主要在 SD 后期的传递定理（`SDTrans`、`SDTransJoint`）和 ES 的执行模型里。本阶段不改这些定义，而是另建身份模型，并证明禁用重试时它与 ES-III-B 一致（ES48）。

## 2. ES42–ES43：模型

状态 `ESRetry.rs`：前端提交 `rc`（内容）、尝试表 `ra`、后端提交 `rk`。步骤 `ESRetry.RStep`：

| 步骤 | 前提 | 效果 |
| --- | --- | --- |
| `SFront q` | 无 | 前端提交内容 q |
| `SFirst l` | `l` 已提交，且没有尝试 | 新增首次尝试 |
| `SRetry l` | `l` 已有尝试 | 新增重试尝试 |
| `SAdv i s` | `adv (a_st x) s`，`s ≠ SCommitted` | 尝试 i 的状态前进 |
| `SClose i` | 无 | 尝试 i 所在连接的后端停止读 |
| `SBack i q` | 尝试 i 已投递，读端未关闭 | 尝试 i 被提交，读出内容 q |

后端读出的内容 `q` 不受约束，所以抽象边界一致性 `BoundaryOK R`（读出的内容与逻辑请求的内容满足 `R`）是要检查的性质，不是模型的假设。具体模型中它由读方合同给出（见 ES48 的嵌入）。

三个策略：`NoRetry`（不允许重试）、`AnyRetry`（任何重试）、`SafeRetry`（仅当该请求的每个先前尝试都已死亡）。死亡 `deadb`：已中止、已取消，或未提交且读端已关闭。

## 3. ES44–ES45：来源、唯一性与两种至多一次

- `ESRetry.es_r_inv`：`RInv` = `AttemptSourced` ∧ `FirstUnique` ∧ `CommitSourced` ∧ `CommitComplete` ∧ `AttemptAMO`，在每个执行上成立。
- `ESRetry.es_attempt_amo`：每尝试至多一次，任何执行。
- `ESRetry.es_safe_logical_amo`：`Authorized SafeRetry h` 推出 `LogicalAMO`。证明的关键不变式是：同一逻辑请求的两次尝试中，较早的那次已死亡；死亡的尝试永不被提交。

## 4. ES46–ES47：生命周期

尝试级直接复用 ES34 的 `rstat` 和 ES35 的偏序 `adv`。逻辑请求级 `lstat_of`：

| 状态 | 刻画（`es_lstat_spec`） |
| --- | --- |
| `LNone` | 无提交，无尝试 |
| `LLive` | 无提交，有未死亡的尝试 |
| `LDead` | 无提交，有尝试，且全部死亡 |
| `LOnce` | 恰一个提交 |
| `LMulti` | 至少两个提交；`es_lmulti_iff`：所有请求都不是 `LMulti` 当且仅当 `LogicalAMO` |

`es_ncom_mono`：提交次数单调不减。聚合状态不单调：`w_safe` 中请求的状态依次是 `LDead`、`LLive`、`LOnce`。

## 5. ES49：核心问题——重复提交是否必然属于请求走私

### 已证明的蕴含

| 蕴含 | 依据 |
| --- | --- |
| 任何执行 → 尝试完整性 ∧ 每尝试至多一次 | `es_r_inv`、`es_attempt_amo` |
| `SafeRetry` 授权 → 每逻辑请求至多一次 | `es_safe_logical_amo` |
| `NoRetry` 授权 → 每逻辑请求至多一次 | `es_noretry` |

### 非蕴含（每条由一个执行给出）

| 执行 | 抽象边界一致（`BoundaryOK`） | 尝试完整 | 授权 | 每尝试至多一次 | 每逻辑请求至多一次 |
| --- | --- | --- | --- | --- | --- |
| `w_dup`：两次授权尝试都被提交 | ✅ | ✅ | ✅（`AnyRetry`；不满足 `SafeRetry`） | ✅ | ❌ |
| `w_smuggle`：无重试，读出内容不是请求的内容 | ❌ | ✅ | ✅（`NoRetry`） | ✅ | ✅ |
| `w_unauth`：首次尝试仍存活时重试，只提交一次 | ✅ | ✅ | ❌（`SafeRetry` 与 `NoRetry` 都不允许） | ✅ | ✅ |
| `w_same`：两个逻辑请求内容相同，各提交一次 | ✅ | ✅ | ✅（`NoRetry`） | ✅ | ✅，但按内容的至多一次 ❌ |

**更正（ES51）。** 表中的「抽象边界一致」是 `BoundaryOK`：后端读出的内容与该尝试的逻辑请求内容满足关系 `R`。它只看内容，不看字节。SD 的边界完整性是另一回事：读方报文的锚点要落在某个写方报文的起点（`SDGeneric.StructIntegrity`），足迹不越出该写方报文的字节，读方报文按锚点互斥（`SDGeneric.Exclusive`），这些都按字节位置定义；来源归属也由这个所有权关系给出。本模型不记录字节，所以 `w_dup` 和 `w_smuggle` 只说明重复提交与抽象内容一致性相互独立，不说明它们在 SD 走私定义下相互独立。

由此：

1. **重复提交与抽象边界一致性相互独立。** `w_dup` 中每次尝试的来源合法，`BoundaryOK` 成立，每次尝试只提交一次，但同一逻辑请求被提交两次。SD 在它自己的轨迹上给出的分类与此一致：`SDLayers.classify_duplicate` 说重复提交违反策略合规，不违反结构完整，而 SD 的走私候选正是结构违反（`SDLayers` 的 `StructViolation`）。但这是 SD 自己轨迹上的分类，不是把本模型的执行翻译过去后证明的。在具体连接上的结论见 v6：`ESRetryWitness2.i_dup` 中每条连接都满足 SD 的 `HopSI` 与 `Exclusive`，仍然重复提交。
2. **抽象边界失败不需要重复。** `w_smuggle` 没有重试，也没有重复，只有 `BoundaryOK` 失败。
3. **授权不保证至多一次。** 每次重试都被授权（`AnyRetry`）仍可能重复提交；只有像 `SafeRetry` 这样要求先前尝试已死亡的策略才保证至多一次。
4. **至多一次不保证授权。** `w_unauth` 是一次未授权的转发，只提交了一次，也没有越界。未授权转发是独立的违反。
5. **身份不是内容。** `w_same` 说明按内容去重会把两个不同的逻辑请求当成重复。

所以五个性质不能合并成一个。抽象边界一致、重试授权、每逻辑请求至多一次三者相互独立；唯一的正向联系是「特定策略的授权 → 至多一次」。尝试完整性和每尝试至多一次在本模型中由构造保证，不是独立变量。它们失败对应 SD 的来源违反（`SDLayers.classify_internal`、`SDLayers.classify_unauthorized`），也不是结构违反。

## 6. ES48：禁用重试时的退化

- `ESRetry.es_noretry`：`NoRetry` 下没有重试尝试，逻辑请求到尝试是单射，每逻辑请求至多一次，没有 `LMulti`，每个请求至多一次尝试。
- `ESRetryEmbed.es_y_retry_embed`：对 ES-III-B 的每个可达状态 y，`yemb y` 满足 `RInv` 与 `LogicalAMO`，所有尝试都是首次，尝试 i 是逻辑请求 i，状态是 `rst y i`，边界完整在 `R q c := R3 q (view3 (fwd c))` 下成立（来自读方合同）。

**更正（ES51）。** 以上是状态层面的结论：ES-III-B 的可达状态 y 满足 `RInv (yemb y)` 等。它不是「ES-III-B 可达蕴含身份模型可达」。原文「禁用重试时，它不给出 ES-III-B 以外的任何东西」说得过强，撤回。执行层面的关系在 v6 的 ES56 中给出：正向 `ESRetryExec.es_y_rrun` 无条件成立（每个 ES-III-B 执行都有一个不含重试、终点为 `yemb y` 的身份模型执行）；反向不成立，`ESRetryWitness2.w_not_image_y` 是一个无重试、却不是任何 ES-III-B 状态之像的执行，`ESRetryExec.es_y_image_shape` 给出像必须满足的形状（必要条件，不充分）。

## 7. ES50：实例与审计

实例见第 5 节的表；`w_safe` 另外展示了安全重试：首次尝试读端关闭（死亡）后，`SafeRetry` 授权重试，最终只提交一次。

审计：
- 无 `Admitted`、无公理；`check-es.sh` 对全部 ES 结果运行 `Print Assumptions`。
- 定义没有前提性的 `Hypothesis`；执行（`RRun`）和授权（`Authorized`）都是定理前提。
- 约束的落实：
  - 逻辑身份是位置，内容不参与（`w_same`）；
  - 授权显式记录在历史上；
  - 至多一次不是公理（`w_dup` 中不成立）；
  - 协议提交 `SBack` 不带任何应用语义；
  - 无连接池、无调度实现。

## 8. 限制

1. **抽象模型**：尝试的状态迁移没有与 `CompTrace` 的连接执行逐步联系；ES-IV-B（v6）才把重试执行落到连接上。ES48 的嵌入是状态层面的（每个可达状态满足不变式），不是执行层面的模拟；执行层面的模拟见 v6 的 ES55–ES56。
2. **`SafeRetry` 的可实现性**：它用到「后端已停止读」这一后端侧事实。中间节点在实践中往往无法知道后端是否已经提交，这正是非幂等请求重试的难点。本模型说明了「什么条件足以保证至多一次」，没有说明中间节点能否观察到这个条件。
3. **`SafeRetry` 是充分条件，不是必要条件**：违反它的执行也可能碰巧只提交一次（`w_unauth`）。
4. **SD 层的联系只在分类上**：第 5 节引用 `SDLayers` 的分类说明重复提交属于策略问题；本文没有把本模型的执行翻译成 SD 的 `trace` 再证明。`BoundaryOK` 与 SD 边界完整性的条件关系见 v6 的 ES58。
5. 本文全部结论都是模型内的证明和见证，没有在任何真实实现或环境中运行。
