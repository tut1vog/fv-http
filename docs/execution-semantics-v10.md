# 执行语义 ES-V-A：多连接与连接池（ES91–ES100）

到 ES-R-I 为止，每条连接要么单独存在（`CompTrace`），要么在重试模型中每次尝试各用一条新连接、依次使用、互不共享（`ESRetryConc`）。本轮第一次让多条连接同时存在：请求被分配到连接上，一条连接按顺序承载多个请求，不同连接的步骤任意交错。每条连接内部仍是原来的 `CompTrace` 连接，没有改动。

新文件是 `theories/ESPool.v`（模型与一般定理）与 `theories/ESPoolWitness.v`（反例与非空实例）。SD、DA、ES01–ES90 的定义都没有改动。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| ES91 审计 | 已有结论依赖五个与单连接有关的假设：一跳一条字节流、位置身份（第 k 次提交对应第 k 次写入）、前端的全局写入顺序、每次尝试独立一条连接、连接内 FIFO。连接池保留第一、二、五条（逐连接成立），去掉第三条，把第四条换成显式的分配关系 | 第 1 节 |
| ES92 身份 | 逻辑连接是 `p_conns` 的下标，永不复用；底层资源是槽位 `c_slot`，回收后复用。（槽位，代次）唯一确定逻辑连接；在被占用的连接之间，槽位本身就唯一确定逻辑连接 | `ESPool.gen`、`ESPool.gen_inj`、`ESPool.slot_determines` |
| ES93 状态 | 有限连接池 `pst`：请求列表、下一个待分配请求、全部逻辑连接（各带一个 `CompTrace` 状态与历史）、提交日志；容量 `N` 是任意参数 | `ESPool.pst`、`ESPool.pconn`、`ESPool.pinit` |
| ES94 迁移 | 前端追加请求；在空闲槽位上打开连接；分配并写出下一个请求；释放；空闲时关闭；关闭后回收槽位；后端在任何连接上交付、读、关闭，关闭和回收之后也可以 | `ESPool.PStep` |
| ES95 结构不变量 | 每个可达状态上：分配单射、连接流恰好是分配给它的请求、生命周期合法、槽位不冲突、提交日志准确。不需要读方合同 | `ESPool.es_pinv` |
| ES96 投影 | 每条连接的投影是合法的单连接执行；一步只改变它所指的连接 | `ESPool.es_proj_exec`、`ESPool.pstep_frame` |
| ES97 三种身份 | 全局请求 g、连接 i、连接内序号 k：`(i, k) ↦ g` 是单射，值小于已分配数，并且指向真实的请求 | `ESPool.es_ids` |
| ES98 逐连接迁移 | 读方合同下每条连接满足按位置的请求语义前缀关系（`LocalBoundary`，不是 SD 的边界完整性）；有消息终点时每条连接另外 `SmugglingFree` | `ESPool.es_pool_local`、`ESPool.es_pool_sd` |
| ES99 组合 | 逐连接安全不足以推出连接池安全。精确的组合：`LocalBoundary ∧ Isolation ∧ LogOK ⇒ GlobalProvenance`，`AssignIntegrity ∧ LogOK ⇒ GlobalAMO`；`LifecycleIntegrity` 两者都不需要。三个前提各有反例；在模型中它们都是定理，所以每个可达状态都有全局来源与至多一次 | `ESPool.compose_provenance`、`ESPool.compose_amo`、`ESPool.es_pool_safe`、`ESPoolWitness.w_assign`、`ESPoolWitness.w_isolation`、`ESPoolWitness.w_local`、`ESPoolWitness.w_lifecycle` |
| ES100 退化与非空 | 每个没有中止的单连接执行都是一条连接的连接池运行；一个两条连接交错、提交顺序与请求顺序相反的可达运行 | `ESPool.single_embed`、`ESPoolWitness.two_conns` |

## 1. ES91：单连接假设的审计

| 假设 | 出现在 | 连接池中 |
| --- | --- | --- |
| H1 一跳是一条字节流 | SD 的配置 `(cs, ce, me)`；`CompTrace.st` 的 `wire`；DA 的历史 | 逐连接保留：每条逻辑连接有自己的 `CompTrace` 状态 |
| H2 位置身份：第 k 次提交对应第 k 次写入 | `CompTrace.trace_safe`（`prefix_by`）、`SDSynObs.exec_refexact`（`i = j`）、ES-R 的 `ExactRep` | 逐连接保留，k 是连接内序号；全局身份要另外通过分配关系得到 |
| H3 前端只有一个全局写入顺序 | SD 链与 ES-I–III 的转发：前一跳提交的顺序就是后一跳写出的顺序 | 去掉：不同连接之间没有统一的写入或完成顺序 |
| H4 每次尝试独立一条连接，依次使用 | `ESRetryConc.ZStep`（`Idle` 条件，`zfresh`） | 换成显式的分配：一条连接承载多个请求，多条连接同时打开 |
| H5 连接内 FIFO | `CompTrace` 的 `avail` 与 `s_pos` | 保留 |

H2 是关键。单连接上，“请求是谁”由位置给出；在连接池里，位置只给出连接内的序号，“这是哪个全局请求”需要额外的事实：这个序号上写的就是分配给这条连接的那个请求（隔离），以及一个全局请求只分配一次（分配完整性）。

## 2. ES92–ES94：模型

**身份。** 逻辑连接是下标 `i`，打开时追加，永不复用。资源是槽位 `c_slot < N`，连接回收（`PReclaim`）后槽位可以被新连接使用（`ESPool.Free`）。`ESPool.gen cs i` 是同一槽位上更早的连接数；`ESPool.gen_inj`：槽位相同、代次相同的两个连接是同一个。`ESPool.slot_determines`：在可达状态上，两个被占用的连接槽位相同就是同一个连接。全局请求是 `p_reqs` 的下标 g；连接 i 上第 k 个请求是 `nth k (c_reqs c)`；提交是日志项 `(i, k, q)`。

**状态。** `ESPool.pconn`：槽位、是否可分配（`c_open`）、是否占用槽位（`c_held`）、是否有正在写的请求（`c_busy`）、分配给它的请求序列、`CompTrace` 状态与历史。`ESPool.pst`：请求列表、下一个待分配的请求、全部逻辑连接、提交日志。

**迁移（`ESPool.PStep`）。**

| 步骤 | 条件 | 效果 |
| --- | --- | --- |
| `PFront` | — | 追加一个请求 |
| `POpen k` | `k < N`，槽位 k 空闲 | 追加一个新连接，`CompTrace` 初始状态 |
| `PAssign i` | 连接 i 可分配且空闲；还有未分配的请求 | 把下一个请求分配给 i，并在 i 上执行 `CompTrace` 的写步骤 |
| `PRelease i` | i 正在写 | 释放，之后可以再分配（流水线） |
| `PBack i e` | — | 在 i 上执行一个不提交的后端步骤（交付、读、关闭读端） |
| `PCommit i` | — | 在 i 上执行一个提交的读，日志追加 `(i, k, q)` |
| `PClose i` | i 可分配且空闲 | 不再分配 |
| `PReclaim i` | i 已关闭 | 释放槽位 |

后端步骤不检查前端的生命周期：连接关闭或回收之后，它的后端仍可以读完已交付的字节。这些读仍归属原来的逻辑连接，这正是隔离要求的。

不在本轮：重试、中止、HTTP/2 多路复用、连接迁移、响应。

## 3. ES95–ES97：不变量、投影与身份

`ESPool.PInv`，由 `ESPool.es_pinv` 在每个可达状态上证明，不需要读方合同：

1. 已分配数不超过请求数；
2. `ESPool.Isolation`：每条连接的写入流恰好是分配给它的请求的写出，按分配顺序（`ESPool.Owns`）；
3. 每条连接的投影是 `SDMsg.Exec`；
4. `ESPool.AssignIntegrity`：所有连接的分配序列拼起来没有重复；
5. `ESPool.LifecycleIntegrity`：正在写 ⇒ 可分配 ⇒ 占用槽位 ⇒ 槽位 `< N`，两个占用槽位的连接槽位不同；
6. `ESPool.LogOK`：每个日志项对应一次真实提交，每次提交都在日志中，同一（连接，序号）只记一次。

`ESPool.es_proj_exec`：投影合法。`ESPool.pstep_frame`：一步只改变它所指的连接，其余连接的状态不变（打开只追加）。`ESPool.es_ids`：`(i, k) ↦ g` 单射，`g` 小于已分配数并指向一个真实请求。

## 4. ES98：单连接定理逐连接迁移

- `ESPool.es_pool_local`：读方合同 `faithful_tr`、`accept_stable` 下，每条连接上读方取到的第 k 个请求与第 k 次写入相关（`CompTrace.trace_safe` 作用在投影上）；
- `ESPool.es_pool_sd`：再加消息终点合同 `MsgFaithful` 与不写空请求，每条连接的配置 `SDSpec.SmugglingFree`（`SDSpec.exec_smuggling_free` 作用在投影上）。

迁移只用到投影合法（ES96），没有重新证明单连接的结论。

## 5. ES99：逐连接安全能否推出连接池安全

系统级性质：

- `ESPool.GlobalProvenance`：每个提交 `(i, k, q)` 都有全局请求 g（连接 i 上第 k 个分配），并且读方的请求 `q` 与 g 的写出相关；
- `ESPool.GlobalAMO`：没有全局请求被提交两次。

**组合定理**（在任意状态上，不需要可达）：

    LocalBoundary ∧ Isolation ∧ LogOK  ⇒  GlobalProvenance     (ESPool.compose_provenance)
    AssignIntegrity ∧ LogOK            ⇒  GlobalAMO            (ESPool.compose_amo)

**每个前提都需要**（`ESPoolWitness`，在长度前缀载体上，读方取到的请求必须等于写出的请求）：

| 反例 | 成立的 | 不成立的 | 后果 |
| --- | --- | --- | --- |
| `ESPoolWitness.w_assign` | 每条连接 `LocalBoundary`、`Isolation`、`LogOK`、`LifecycleIntegrity`、`GlobalProvenance` | `AssignIntegrity`（一个请求分给两条连接） | 同一请求提交两次，`GlobalAMO` 不成立 |
| `ESPoolWitness.w_isolation` | `LocalBoundary`、`AssignIntegrity`、`LogOK`、`LifecycleIntegrity` | `Isolation`（连接流上是另一个请求的字节，如槽位复用留下的旧字节） | 提交没有正确的全局来源 |
| `ESPoolWitness.w_local` | `Isolation`、`AssignIntegrity`、`LogOK`、`LifecycleIntegrity` | `LocalBoundary` | 提交没有正确的全局来源 |
| `ESPoolWitness.w_lifecycle` | 其余全部 | `LifecycleIntegrity`（两个占用的连接共用槽位） | 全局来源与至多一次仍成立 |

所以对用户提出的问题，答案是：

1. 只有逐连接安全（`∀ c, BoundarySafe(c)`）推不出连接池安全：`w_assign` 中每条连接都边界安全，同一请求却提交了两次；`w_isolation` 中每条连接也都边界安全，提交却来自错误的请求。
2. 研究目标中的组合形式需要调整：全局来源由 `LocalBoundary ∧ Isolation ∧ LogOK` 推出，全局至多一次由 `AssignIntegrity ∧ LogOK` 推出；`LifecycleIntegrity` 对这两个性质都不是必要的。它的作用在身份层：只有在它成立时，槽位才能唯一确定一个活动的逻辑连接（`ESPool.slot_determines`）。如果实现按槽位而不是按逻辑连接保存后端状态，槽位复用就会破坏隔离，这时生命周期才间接影响来源。
3. `LogOK` 是隐含的第五个条件：提交日志要如实记录每条连接上的提交。模型中它是定理，不是假设。整个 `LogOK` 是充分条件，但不是两个结论各自最弱的条件：`compose_provenance` 只用它的第一部分（每个日志项对应真实提交），`compose_amo` 只用第三部分（每个提交身份只记一次），见 [`execution-semantics-v11.md`](execution-semantics-v11.md) 第 6 节。

`LocalBoundary` 是按位置的请求语义前缀关系 `prefix_by R got (map view fwd)`，与 SD 的 `SmugglingFree`（`ESPool.es_pool_sd`）是两条不同的结论。本轮分别得到逐连接 SD 边界安全、全局来源和全局至多一次，没有一条定理把三者连起来；v11 的 `ESRes.es_pool_system` 把它们放在同一个可达状态上，并给出逐连接 SD 推不出来源的可达反例（[`execution-semantics-v11.md`](execution-semantics-v11.md) 第 6、8 节）。

**在模型中**：`ESPool.es_pool_safe`：读方合同下，每个可达状态同时满足五个组合前提、`GlobalProvenance` 与 `GlobalAMO`。系统级来源正确性没有作为模型假设，前提都由 `ESPool.es_pinv` 与 `ESPool.es_pool_local` 证明。

## 6. ES100：退化、非空实例与依赖

- `ESPool.single_embed`：每个没有中止的单连接执行（`s_fclosed = false`）都是容量为 1 的连接池中唯一一条连接的运行，请求即写入、分配序列是 `0, 1, …`。反过来，连接池中每条连接的投影都是单连接执行（`ESPool.es_proj_exec`）。所以单连接模型是连接池的退化情形。
- `ESPoolWitness.two_conns`：容量 2，两条连接分别在槽位 0、1 上，请求 0 分给连接 0、请求 1 分给连接 1；连接 1 先交付并提交，然后连接 0。日志顺序 `[(1,0,[6]); (0,0,[5])]` 与请求顺序相反：模型不要求跨连接的完成顺序。

**依赖审计。**

| 结论 | 依赖 |
| --- | --- |
| `ESPool.es_pinv`、`ESPool.es_proj_exec`、`ESPool.es_ids`、`ESPool.slot_determines`、`ESPool.pstep_frame` | 无（只用模型的迁移） |
| `ESPool.compose_provenance`、`ESPool.compose_amo` | 无（状态上的逻辑蕴含） |
| `ESPool.es_pool_local`、`ESPool.es_pool_safe` | 读方合同 `faithful_tr`、`accept_stable` |
| `ESPool.es_pool_sd` | 再加 `MsgFaithful`、不写空请求 |
| `ESPool.single_embed` | 没有中止 |

全部结论在 `Print Assumptions` 下闭合（`scripts/check-es.sh`）。

## 7. 限制与待办

1. 没有中止、重试、响应；释放（`PRelease`）没有和响应关联，只表示前端不再等这个请求。
2. 后端状态按逻辑连接保存，所以隔离在模型中成立。按槽位保存后端状态的实现需要另外证明隔离；`w_isolation` 给出它不成立时的后果，但本轮没有建立按槽位保存的模型（v11 建立，见 [`execution-semantics-v11.md`](execution-semantics-v11.md)）。
3. 没有 HTTP/2 多路复用与跨连接迁移；一条连接上的请求严格按 FIFO。
4. 系统级性质只到来源与至多一次；跨连接的顺序性质（例如同一客户端的请求顺序）没有讨论。
5. 全部结论是模型内的证明与见证，没有在任何真实实现或环境中运行。
6. 下一阶段是 ES-V-B：按有限槽位保存连接状态的资源模型及其到本模型的精化，见 [`execution-semantics-v11.md`](execution-semantics-v11.md)。
