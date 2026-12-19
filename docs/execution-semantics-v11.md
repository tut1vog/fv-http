# 执行语义 ES-V-B：有限资源、代次隔离与精化（ES101–ES110）

ES-V-A（v10）的连接池按逻辑连接保存状态：每条逻辑连接一条记录，永不删除，回收槽位之后它的状态和历史仍然留在 `p_conns` 里，新的逻辑连接总是从一条新记录开始。本轮建立一个只保存 `N` 个槽位的资源模型，并证明它精化到 v10 的逻辑连接池，再通过精化把全局来源、全局至多一次和逐连接 SD 安全迁移到资源模型上。

新文件是 `theories/ESRes.v`（资源模型、对应关系、模拟定理与迁移）和 `theories/ESResWitness.v`（`LogOK` 拆分的反例、SD 载体与来源的反例、资源模型的实例，以及“复用槽位却不清状态”的反例）。SD、DA、ES01–ES100 的定义都没有改动。本轮只做槽位复用，不做持久连接复用和跨客户端共享（ES-V-C）。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| ES101 审计 | v10 保存了实现不会保存的三样东西：全部逻辑连接的记录、每条连接的 `CompTrace` 轨迹 `c_t`、日志中的逻辑连接下标。调度只读被步骤指名的那条连接的字段 | 第 1 节 |
| ES102 资源模型 | 运行态 `ESRes.rst`：请求队列、下一个请求、`N` 个槽位、提交日志。槽位有代次计数器，至多装一条连接；连接只带自己的代次、标志、在途请求和 `CompTrace` 状态。`ESRes.QStep` 的每个条件都只读运行态 | `ESRes.rst`、`ESRes.rconn`、`ESRes.QStep` |
| ES103 代次与回收 | 打开槽位开始第 `s_gen` 代并把计数器加一；回收把连接置为“回收中”（不再占用，后端仍可推进）；清除（`QWipe`，内部步骤）丢弃连接状态，之后槽位才能再打开。清除只要求已回收，不要求后端已处理完已交付的数据 | `ESRes.QStep` |
| ES104 唯一所有者与生命周期 | 每个槽位中的连接恰好有一个逻辑所有者，即槽位与代次都相同的那条逻辑连接；正在写 ⇒ 可分配 ⇒ 占用；连接的代次小于槽位计数器 | `ESRes.res_owner`、`ESRes.res_lifecycle` |
| ES105 对应关系 | `ESRes.Sim`：请求与下一个请求相同；每个槽位与逻辑状态按 `ESRes.SlotRel` 对应；每条运行日志与逻辑日志按 `ESRes.LogRel` 对应 | `ESRes.Sim`、`ESRes.SlotRel`、`ESRes.LogRel` |
| ES106 模拟 | 对任意与运行态对应的逻辑状态，资源模型的每一步都由逻辑连接池的一步模拟（清除由零步模拟），对应关系保持；每个可达资源状态都对应一个可达逻辑状态 | `ESRes.res_sim_step`、`ESRes.res_refines` |
| ES107 隔离与稳定 | 槽位中的状态是从 `CompTrace.init` 开始的一次执行，不含前代的任何东西；属于当前代的日志项恰好是这一代自己的提交；日志只增不改；不在任何槽位中的逻辑连接，其记录在模拟中保持不变 | `ESRes.res_gen_isolation`、`ESRes.res_gen_log`、`ESRes.res_log_prefix`、`ESRes.res_sim_step` |
| ES108 迁移 | 读方合同下，每个可达资源状态满足 `RProv`（每个提交与连接所归属的请求相关）、`RAMO`（没有请求被归属两次提交）、`RIds`（槽位、代次、序号唯一确定一次提交），槽位中的每条连接 `SmugglingFree`。三条性质都只用运行态的数据陈述 | `ESRes.res_safe`、`ESRes.res_ids`、`ESRes.res_sd`、`ESRes.res_src` |
| ES109 `LogOK` 拆分 | `LogOK` 是三部分的合取：可靠、完整、不重复。全局来源只用可靠，全局至多一次只用不重复，完整两者都不用；三种情形各有反例 | `ESRes.logok_split`、`ESRes.compose_provenance_sound`、`ESRes.compose_amo_unique`、`ESResWitness.w_sound`、`ESResWitness.w_unique`、`ESResWitness.w_complete` |
| ES109 SD 载体与来源 | 逐连接 `SmugglingFree` 加隔离、分配单射、准确日志仍推不出全局来源（一个可达的反例）。来源依赖读方取到的内容，SD 只约束位置。读方合同下两者在每个可达逻辑状态上同时成立 | `ESResWitness.w_sd_not_prov`、`ESRes.es_pool_system` |
| ES110 实例与反例 | 容量 1 的两代连续运行；容量 2 的交错运行；一个不清状态就复用槽位的资源管理器到达违反 `RProv` 的状态，读方合同始终成立 | `ESResWitness.cap1_generations`、`ESResWitness.two_slots`、`ESResWitness.lp_res_safe`、`ESResWitness.w_stale` |

## 1. ES101：逻辑连接模型依赖了什么

| v10 中的成分 | 用途 | 实现是否保存 | 本轮的处理 |
| --- | --- | --- | --- |
| `p_conns`：全部逻辑连接，永不删除 | 逻辑身份、隔离、日志的对象 | 否，只保存活动连接 | 运行态只有 `N` 个槽位；全部逻辑连接只出现在 ghost 状态里 |
| 每条连接的 `c_t`（`CompTrace` 状态的完整历史） | 投影是 `SDMsg.Exec`，SD 结论用到 | 否 | 运行态不保存；需要时由 ghost 状态给出（`ESRes.res_gen_isolation`、`ESRes.res_sd` 中的 `t`） |
| 回收之后的连接记录仍在，后端仍可推进 | 隔离：读完已交付字节的提交仍归属原逻辑连接 | 部分：回收中保留，清除后丢弃 | 回收后进入排空，后端仍可推进；清除后状态丢弃，不能再推进 |
| 新逻辑连接总从新记录开始 | 隔离（`ESPool.Isolation`）的来源 | 取决于实现 | 打开要求槽位已清除，并装入新的初始状态；`ESResWitness.w_stale` 给出不这样做的后果 |
| 日志项 `(i, k, q)` 的逻辑下标 `i` | `GlobalProvenance`、`GlobalAMO` | 否 | 运行日志记（槽位，代次，序号，归属请求，取到的请求） |
| 代次 `ESPool.gen` | 由历史计算，只出现在定理里 | 是，作为计数器 | 槽位上的 `s_gen` 计数器，连接带自己的 `r_gen` |

v10 的每个调度条件只读被步骤指名的那条连接的字段（`ESPool.PStep` 的前提）以及请求队列，这是资源模型能够模拟它的原因。

## 2. ES102–ES104：资源模型

**运行态。** `ESRes.rconn`：代次 `r_gen`、是否可分配、是否占用、是否正在写、已分配给它的请求序列 `r_reqs`（实现中的在途请求队列）、`CompTrace` 状态 `r_s`。`ESRes.slot`：代次计数器 `s_gen` 和至多一条连接 `s_conn`。`ESRes.lent` 是一条运行日志：槽位、代次、连接内序号、连接把这次提交归属的请求 `l_src`（提交时取 `r_reqs` 的第 k 项）、读方取到的请求。`ESRes.rst`：请求队列、下一个待分配的请求、`N` 个槽位、日志。

**迁移（`ESRes.QStep`）。**

| 步骤 | 条件 | 效果 | 对应的逻辑步骤 |
| --- | --- | --- | --- |
| `QFront` | — | 追加请求 | `PFront` |
| `QOpen k` | 槽位 k 为空 | 装入代次为 `s_gen` 的新连接，计数器加一 | `POpen k` |
| `QAssign k` | 连接可分配且空闲；还有请求 | 分配下一个请求，在连接上写出 | `PAssign i` |
| `QRelease k` | 正在写 | 释放 | `PRelease i` |
| `QBack k e` | — | 不提交的后端步骤 | `PBack i e` |
| `QCommit k` | — | 提交，日志追加（k，代次，序号，归属，请求） | `PCommit i` |
| `QClose k` | 可分配且空闲 | 不再分配 | `PClose i` |
| `QReclaim k` | 已关闭 | 进入回收中（不占用），后端仍可推进 | `PReclaim i` |
| `QWipe k` | 已回收（`r_held = false`） | 丢弃连接状态，槽位变空 | 无（内部步骤） |

其中 `i` 是槽位 k 中这条连接的逻辑所有者。`QStep` 的类型是 `rst → rev → rst → Prop`，没有 ghost 参数：每个调度条件都只读运行态。

**ES104。** `ESRes.res_owner`：可达资源状态中，槽位 k 里代次为 g 的连接对应一条逻辑连接 i，它的槽位是 k、代次是 g、各字段相同，并且槽位和代次都相同的逻辑连接只有 i。`ESRes.res_lifecycle`：正在写 ⇒ 可分配 ⇒ 占用，连接的代次小于槽位计数器，`k < N`。

**三个阶段要分开。** 回收（`QReclaim`）、后端处理完成、资源清除（`QWipe`）是三件事。模型只有第一和第三个是步骤：回收后连接不再占用槽位，后端仍可交付、读取、提交；清除的守卫只是 `r_held = false`，并不要求已交付的数据都已被后端读完。所以清除可能丢掉尚未处理的数据，这些数据此后不会产生提交。这不影响前向模拟：清除被逻辑模型的零步模拟，逻辑模型中那条连接停在清除时的状态（`ESRes.res_sim_step` 第 3 条）。“后端处理完成”在模型中没有对应的谓词，要求清除前处理完成是一个更强的资源管理策略，本轮没有建模。

## 3. ES105–ES106：对应关系与模拟

`ESRes.SlotRel cs k s` 有三条：计数器等于逻辑状态中槽位为 k 的连接数（`ESRes.cnt`）；每条占用槽位 k 的逻辑连接都在槽位中，并且代次相同；槽位中的连接对应一条槽位为 k、代次相同、字段相同（`ESRes.Abs`）的逻辑连接。`ESRes.LogRel` 让第 m 条运行日志对应第 m 条逻辑日志：槽位与代次是那条逻辑连接的，序号与请求相同，若运行日志记了归属请求，它就是那条逻辑连接上该序号的分配。

`ESRes.Sim r z`：请求队列与下一个请求相同，槽位数为 `N`，每个槽位 `SlotRel`，日志逐条 `LogRel`。

**ES106 模拟（`ESRes.res_sim_step`）。** 对任意满足 `Sim r z` 的逻辑状态 `z` 和资源步骤 `r → r'`，存在 `z'` 使得：

1. 步骤是清除且 `z' = z`，或者存在逻辑步骤 `z → z'`，标签按 `ESRes.Match` 对应（槽位事件对应槽位所有者的事件，`ESRes.Owner`）；
2. `Sim r' z'`；
3. 每条不在任何槽位中的逻辑连接（`ESRes.Retired`），在 `z'` 中的记录与 `z` 中相同。

定理不要求 `z` 可达，也不要求任何读方合同。`ESRes.res_refines`：每个可达资源状态都对应一个可达的逻辑状态。

**ghost 不参与调度。** 证明中使用的历史是逻辑状态 `z`。`QStep` 的条件不读 `z`；`res_sim_step` 对每个与运行态对应的 `z` 都成立，所以无论 ghost 怎样选取，都不会阻止或允许任何运行步骤。精化关系没有作为假设出现：`Sim` 的保持由 `res_sim_step` 证明，初态由 `ESRes.sim_init` 证明。

## 4. ES107：代次隔离与历史稳定

- `ESRes.res_gen_isolation`：可达状态中槽位里的每个连接状态都是从 `CompTrace.init` 开始的一次合法执行（`SDMsg.Exec`）。前代留下的字节、已交付位置和已提交的请求都不在其中。
- `ESRes.res_gen_log`：对槽位 k 中代次为 g 的连接，日志中标为（k，g）的项恰好是它自己状态中的提交，序号与请求都一致；它的每次提交都在日志中。
- `ESRes.res_log_prefix`：每一步之后日志是原日志加上零项或一项。
- `ESRes.res_sim_step` 第 3 条：清除之后，一条逻辑连接不再出现在任何槽位中，它在逻辑状态中的记录此后不再改变。

`ESPool.gen_inj`（v10）保证（槽位，代次）不会指向两条逻辑连接，所以日志中的代次足以区分同一槽位上的前后两代。

## 5. ES108：通过精化迁移安全性质

运行态上的性质（不提逻辑状态）：

- `ESRes.RProv`：每个日志项都有归属请求 g，g 已分配，读方取到的请求与 g 的写出相关；
- `ESRes.RAMO`：两个日志项归属同一个请求，则它们是同一项；
- `ESRes.RIds`：槽位、代次、序号都相同的两个日志项是同一项。

`ESRes.res_safe`：读方合同（`faithful_tr`、`accept_stable`）下，每个可达资源状态满足三者。证明链：

1. `ESRes.res_refines` 给出可达的逻辑状态 `z` 与 `Sim r z`；
2. `ESPool.es_pool_safe` 给出 `z` 上的 `GlobalProvenance` 与 `GlobalAMO`；
3. `LogRel` 把逻辑日志的第 m 项与运行日志的第 m 项连起来；
4. `ESRes.res_src`：提交时连接一定知道它在回答哪个请求（`l_src` 不为空）。这一步用读方合同：读方取到的请求数不超过写出数（`ESRes.got_le_reqs`）。

`ESRes.res_ids` 不需要读方合同。`ESRes.res_sd`：再加 `MsgFaithful` 与不写空请求，槽位中的每条连接 `SmugglingFree`。

观察映射与保持条件：逻辑日志项 `(i, k, q)` 映射为（i 的槽位，i 的代次，k，i 的第 k 个分配，q）；`GlobalProvenance` 迁移为 `RProv`，需要归属请求非空（`res_src`）；`GlobalAMO` 迁移为 `RAMO`，需要 `LogRel` 的归属一致；`RIds` 来自 `LogOK` 的不重复与 `ESPool.gen_inj`。

## 6. ES109：`LogOK` 的拆分与 SD 载体

**拆分。** `ESRes.logok_split`：`LogOK ⇔ LogSound ∧ LogComplete ∧ LogUnique`。

    LocalBoundary ∧ Isolation ∧ LogSound   ⇒  GlobalProvenance    (ESRes.compose_provenance_sound)
    AssignIntegrity ∧ LogUnique            ⇒  GlobalAMO           (ESRes.compose_amo_unique)

| 反例（任意状态，不可达） | 成立的 | 不成立的 | 后果 |
| --- | --- | --- | --- |
| `ESResWitness.w_sound` | `LocalBoundary`、`Isolation`、`AssignIntegrity`、`LogComplete`、`LogUnique` | `LogSound`（日志记了一次不存在的提交） | `GlobalProvenance` 不成立 |
| `ESResWitness.w_unique` | `LocalBoundary`、`Isolation`、`AssignIntegrity`、`LogSound`、`LogComplete`、`GlobalProvenance` | `LogUnique`（同一提交记两次） | `GlobalAMO` 不成立 |
| `ESResWitness.w_complete` | 其余全部 | `LogComplete`（一次提交没有记入日志） | `GlobalProvenance` 与 `GlobalAMO` 仍成立 |

所以 v10 的组合定理中，整个 `LogOK` 是充分条件，不是两个结论各自最弱的条件：来源只需要可靠，至多一次只需要不重复，完整两者都不需要。完整性的作用在于把“后端提交了什么”和“日志说了什么”对齐，这对审计有意义，但不是这两条性质的前提。

**SD 载体与来源。** `ESResWitness.w_sd_not_prov` 用读方 `blind`：它按长度前缀切分消息，与 `lp_read` 完全相同（`ESResWitness.blind_msg`：`MsgFaithful`），但返回的请求每个符号加一。在逻辑连接池的一个可达状态上：

- 唯一的一条连接 `SmugglingFree`（边界位置完全正确）；
- `Isolation`、`AssignIntegrity`、`LogOK` 成立（由 `ESPool.es_pinv` 得到）；
- `LocalBoundary` 与 `GlobalProvenance` 不成立：写出 `[7]`，读方取到 `[8]`。

SD 的 `SmugglingFree` 只说消息边界在哪里，来源说的是取到的内容是谁的。从逐连接 SD 到系统来源，必须经过内容层的 `LocalBoundary`，它来自读方合同 `faithful_tr`（`CompTrace.trace_safe`），不来自边界。`ESRes.es_pool_system`：读方合同、`MsgFaithful` 与不写空请求下，每个可达逻辑状态上每条连接同时 `SmugglingFree` 并满足 `LocalBoundary`，连接池满足 `GlobalProvenance` 与 `GlobalAMO`。这是一个统一的系统级载体定理，但它是合取，不是从 SD 推出来源。

## 7. ES110：实例、反例与依赖审计

- `ESResWitness.cap1_generations`：容量 1。第 0 代打开、分配 `[5]`、释放、交付、提交、关闭、回收、清除；第 1 代重新打开、分配 `[6]`、交付、提交。日志是（0，0，0，请求 0，`[5]`）和（0，1，0，请求 1，`[6]`），槽位计数器为 2。
- `ESResWitness.two_slots`：容量 2，两个槽位交错，槽位 1 先提交，日志顺序与请求顺序相反。
- `ESResWitness.lp_res_safe`：长度前缀实例的每个可达资源状态（任意容量）满足 `RProv`、`RAMO`、`RIds`，由 `ESRes.res_safe` 得到。
- `ESResWitness.w_stale`：在 `ESRes.QStep` 上加一个步骤 `ESResWitness.SStep` 的 `SStale`：回收后不清除，直接以下一代重新打开槽位，并沿用旧的连接状态。运行：第 0 代写出 `[7]` 后释放、关闭、回收（后端还没读）；以第 1 代重新打开；写出 `[9]`；后端交付并读到 `[7]`。日志项是（0，1，0，请求 1，`[7]`）：第 1 代把旧请求 `[7]` 当作自己的请求 1（`[9]`）提交，`RProv` 不成立。读方始终满足合同（`lp_read`），破坏来源的是状态复用。

**任意状态与可达状态。** `w_sound`、`w_unique`、`w_complete` 是任意数学状态上的反例，在模型中不可达（模型中 `LogOK` 是定理）。`w_sd_not_prov` 是逻辑连接池在一个不满足 `faithful_tr` 的读方下的可达状态。`w_stale` 是一个修改过的迁移关系下的可达状态，不是 `ESRes.QStep` 的可达状态（读方合同下 `QStep` 的可达状态都满足 `RProv`）。

**依赖审计。**

| 结论 | 依赖 |
| --- | --- |
| `ESRes.res_sim_step`、`ESRes.res_refines`、`ESRes.sim_init` | 无 |
| `ESRes.res_owner`、`ESRes.res_lifecycle`、`ESRes.res_gen_isolation`、`ESRes.res_gen_log`、`ESRes.res_log_prefix`、`ESRes.res_ids` | 无 |
| `ESRes.logok_split`、`ESRes.compose_provenance_sound`、`ESRes.compose_amo_unique` | 无（任意状态） |
| `ESRes.res_src`、`ESRes.res_safe` | 读方合同 `faithful_tr`、`accept_stable` |
| `ESRes.res_sd`、`ESRes.es_pool_system` | 再加 `MsgFaithful`、不写空请求 |

全部结论在 `Print Assumptions` 下闭合（`scripts/check-es.sh`）。

## 8. 对 ES-V-A（v10）表述的两处收紧

1. **`LocalBoundary` 不是 SD 边界完整性。** `ESPool.LocalBoundary` 是按位置的请求语义前缀关系 `prefix_by R got (map view fwd)`：读方取到的第 k 个请求与第 k 次写入相关。SD 的 `SmugglingFree` 是另一条结论，由 `ESPool.es_pool_sd` 在额外的 `MsgFaithful` 与不写空请求下证明。v10 分别得到了逐连接 SD 边界安全、全局来源和全局至多一次，三者没有被一条定理连起来；本轮的 `ESRes.es_pool_system` 把它们放在同一个可达状态上，`ESResWitness.w_sd_not_prov` 说明不能从 SD 推出来源。
2. **`LogOK` 不是两个结论各自最弱的条件。** v10 第 5 节把 `LogOK` 称为必要的第五个条件，这一说法过强。`ESPool.compose_provenance` 只用 `LogOK` 的第一部分，`ESPool.compose_amo` 只用第三部分；见第 6 节。

## 9. 限制与待办

1. 本轮的准确结论是**有限连接资源模型的精化**，不是有界内存实现的精化。“有限”只指活动连接记录的个数：运行态只有 `N` 个槽位。仍可能增长的有：全局输入请求列表 `q_reqs`、提交日志 `q_log`、每条活动连接的写入与提交历史（`CompTrace` 状态）、在途请求队列 `r_reqs`。把它们换成有界缓冲需要另一层精化。
2. 清除之后后端不能再推进，清除也不要求后端已处理完已交付的数据（第 2 节末）；逻辑模型允许回收之后的后端永远推进，资源模型只模拟其中清除之前的部分。资源模型是逻辑模型的子集，不是等价。
3. 只证明了资源模型到逻辑模型的前向模拟；没有证明逻辑模型的每个运行都能由资源模型实现（容量与清除时机会限制它）。
4. 释放（`QRelease`）仍只表示前端不再等这个请求，与后端提交和响应无关，这一点保持 v10 的语义。
5. 没有持久连接复用的跨请求状态、跨客户端共享、中止、重试、HTTP/2 多路复用和连接迁移（ES-V-C 及以后）。
6. 全部结论是模型内的证明与见证，没有在任何真实实现或环境中运行。
