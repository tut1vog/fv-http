# 执行语义 ES-IV-B：重试执行语义与安全性质迁移（ES51–ES60）

ES-IV-A（v5）在一个抽象的身份模型里定义了逻辑请求、尝试、后端提交与重试授权。那个模型不记录字节，尝试只有一个状态和一个读端标志。本轮把它落到连接执行上。具体做法是给出一个具体重试执行模型：每次尝试是一条 `CompTrace` 连接。然后证明这个模型到身份模型的模拟，再把 ES-IV-A 的安全性质迁移过来。迁移时区分三样东西：SD 意义下的边界完整性、抽象的边界一致性 `BoundaryOK`、逻辑重复提交。

SD 与 ES01–ES50 的定义都没有改动。本轮只修正了注释和 v5 文档里两处过强的表述。具体执行从不直接假设 `RInv` 或 `LogicalAMO`，也不假设 `BoundaryOK` 等价于 SD 的边界完整性。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| ES51 更正 | `BoundaryOK` 只是内容一致性，不是 SD 的边界完整性（锚点、字节足迹、来源归属、互斥）；`w_dup`、`w_smuggle` 只说明重复提交与抽象内容一致性相互独立。ES48 是状态层面的结论，不是可达性蕴含 | `docs/execution-semantics-v5.md` 第 5、6、8 节 |
| ES52 映射 | 逻辑请求是 `zc` 的位置，尝试是 `za` 的位置并记录所服务的逻辑请求与种类，连接执行是尝试自己的 `CompTrace` 状态与历史，后端提交是 `zk` 中的 (尝试, 请求)。`abs` 把具体状态读成身份模型状态 | `ESRetryConc.abs`、`ESRetryConc.cst` |
| ES53 模型 | 连接顺序使用：没有当前尝试时才能开新连接（首次或重试），前端只写或中止当前尝试，后端在任何连接上都可以继续交付、读、关闭。无连接池，无并发尝试，一条连接只承载一次尝试 | `ESRetryConc.ZStep`、`ESRetryConc.es_z_curunique` |
| ES54 每次尝试是合法单连接执行 | 每次尝试的连接满足 `SDMsg.Exec`，与 ES-III-B 第 3 跳连接相同的状态、事件与关闭语义；至多写一次，写的是它所服务的逻辑请求 | `ESRetryConc.es_zinv`、`ESRetryConc.es_z_attempt_level` |
| ES55 模拟 | 读方满足合同（`faithful_tr`、`accept_stable`）时，每个具体执行都对应一个身份模型执行，终点是 `abs z`，具体重试对应抽象重试，授权随之迁移 | `ESRetryConc.zsim_step`、`ESRetryConc.es_z_rrun`、`ESRetryConc.es_z_auth` |
| ES56 禁用重试时的执行层保守性 | ES-III-B → 身份模型：正向无条件成立；反向不成立，像必须满足 FIFO 单连接的形状。具体模型 → 身份模型：无重试的具体执行给出 `NoRetry` 授权的抽象执行；反向同样不成立 | `ESRetryExec.es_y_rrun`、`ESRetryExec.es_y_image_shape`、`ESRetryWitness2.w_not_image_y`、`ESRetryConc.es_z_one_queued`、`ESRetryWitness2.w_not_image_z` |
| ES57 尝试层性质 | 从连接执行推出：每个提交读自写了该逻辑请求的连接，内容满足读方关系，每次尝试至多提交一次，`RInv (abs z)` 与 `AttemptAMO (abs z)` | `ESRetryConc.attempt_commit`、`ESRetryConc.es_z_attempt_level` |
| ES58 SD 边界与 `BoundaryOK` | 条件关系：两者都由读方合同推出，但来自合同的不同部分。`faithful_tr` 推出 `BoundaryOK`；再加上 `MsgFaithful` 与非空写，推出每条连接的 `HopSI` 与 `Exclusive`。在具体执行上两者互不蕴含 | `ESRetryConc.es_z_boundaryok`、`ESRetryConc.es_z_sd_boundary`、`ESRetryConc.es58_both`、`ESRetryWitness2.i_bok_not_sd`、`ESRetryWitness2.i_sd_not_bok` |
| ES59 `SafeRetry` 迁移 | `SafeRetry` 授权的具体执行每逻辑请求至多一次；`NoRetry` 同样。每条连接的 SD 边界都完整时，`AnyRetry` 下仍可重复提交。`SafeRetry` 判断的是后端真实状态，前端可观察的部分不足以判定它 | `ESRetryConc.es_z_safe`、`ESRetryConc.es_z_noretry`、`ESRetryWitness2.i_dup`、`ESRetryWitness2.i_safe`、`ESRetryWitness2.i_unobservable` |
| ES60 实例 | 无重试、安全重试、任意重试下的重复提交，加上两条 ES58 独立性见证和一条可观察性见证 | `ESRetryWitness2.i_noretry`、`ESRetryWitness2.es_retry_instances` |

## 1. ES51：对 ES-IV-A 的更正

v5 有两处表述过强，已在 v5 文档中改正。相应的注释在 `ESRetry.v`、`ESRetryEmbed.v`、`ESRetryWitness.v` 中，也已改正。

1. **`BoundaryOK` 不是 SD 的边界完整性。** `BoundaryOK R s` 说的是：每个提交 (i, q) 中，q 与尝试 i 所服务的逻辑请求内容满足 `R`。它只涉及内容。SD 的边界完整性按字节位置定义：读方报文的锚点要落在某个写方报文的起点，足迹不越出该写方报文（`SDGeneric.StructIntegrity`、`SDTrans.HopSI`），读方报文按锚点互斥（`SDGeneric.Exclusive`），来源归属由这个所有权关系给出。抽象模型不记录字节，所以 `ESRetryWitness.w_dup` 和 `ESRetryWitness.w_smuggle` 只说明重复提交与抽象内容一致性相互独立。它们不说明两者在 SD 走私定义下相互独立。具体连接上的结论见第 8、9 节。
2. **ES48 只在状态层面成立。** `ESRetryEmbed.es_y_retry_embed` 说的是：ES-III-B 的每个可达状态 y 满足 `RInv (yemb y)` 等。它不是「ES-III-B 可达蕴含身份模型可达」。原文「禁用重试时，它不给出 ES-III-B 以外的任何东西」撤回，执行层面的关系见第 6 节。

## 2. ES52：四类对象的映射

| 对象 | 具体模型（`ESRetryConc`） | 身份模型（`ESRetry`） |
| --- | --- | --- |
| 逻辑请求 | `zc z` 中的位置 l | `rc` 中的位置 l |
| 尝试 | `za z` 中的位置 i；`z_lid`（所服务的逻辑请求）、`z_kind`（首次或重试）、`z_cur`（是否为前端当前尝试） | `ra` 中的位置 i；`a_lid`、`a_kind`、`a_st`、`a_rcl` |
| 连接执行 | 尝试 i 自己的 `CompTrace` 状态 `z_s` 与历史 `z_t`，一次尝试一条新连接 | 无（只有状态与读端标志） |
| 后端提交 | `zk z` 中的 (i, q)：尝试 i 的连接上后端接受了 q | `rk` 中的 (i, q) |

映射 `abs` 保持逻辑请求列表与提交日志不变，把每次尝试读成 `babs x`。其中 `a_st` 由 `cst` 从连接读出，顺序与 ES-III-B 的 `rstp` 对单个请求的读法相同：有提交为已提交；已写时，整条请求已交付为已交付，否则为已写；未写时，被中止为中止，仍是当前尝试为排队，否则为已取消。`a_rcl` 是连接的 `s_bclosed`。

这里的状态是后端的真实状态。提交（`s_got`）只有后端知道。第 9 节说明前端能观察到的部分不足以确定 `deadb`。

## 3. ES53：具体重试执行模型

`ESRetryConc.ZStep` 的步骤：

- `ZFront`：前端提交一个逻辑请求。
- `ZFirst`、`ZRetry l`：当没有当前尝试时（`Idle`），为下一个逻辑请求或已尝试过的逻辑请求 l 开一条新连接，新尝试成为当前尝试。
- `ZWrite i`、`ZAbort i k`：前端在当前尝试的连接上写出其逻辑请求（`fwd r`），或中途中止该写。连接上只写这一次。
- `ZBack i e`、`ZCommit i q`：任何连接（包括前端已放弃的连接）上的后端事件：交付、读、关闭读端。读出一个请求时把 (i, q) 记入 `zk`。
- `ZEnd i`：前端放弃当前尝试（例如超时）。连接仍在，后端仍可继续。

旧连接上后端还能提交，这正是重复提交的来源。`ESRetryConc.es_z_curunique` 证明任一时刻至多一个当前尝试：没有并发的重试，也没有多个同时存活的前端尝试。模型中没有连接池，一条连接只承载一次尝试。

## 4. ES54：每次尝试是合法的单连接执行

`ESRetryConc.es_zinv`（不变式 `ZInv`）在读方合同下证明，对每个可达的具体状态：

- 每次尝试的连接历史满足 `SDMsg.Exec`。它使用 `CompTrace.Step` 的同一组事件（写、中止、交付、读、关闭读端），与 ES-III-B 第 3 跳连接相同；
- 每条连接至多写一次，写的正是该尝试所服务的逻辑请求 `fwd r`；
- 每个逻辑请求 l < `zn` 都有一次尝试，每次尝试的 `z_lid` 都小于 `zn`；
- 提交日志与连接一致：(i, q) 在 `zk` 中，当且仅当尝试 i 的连接的 `s_got` 为 `[q]`。

## 5. ES55：到身份模型的模拟

`ESRetryConc.zsim_step`：每个具体步骤对应身份模型的一段路径，允许内部步骤。

| 具体步骤 | 抽象路径 |
| --- | --- |
| `ZFront q` | `RFront q` |
| `ZFirst` | `RFirst n` |
| `ZRetry l` | `RRetry l`（前提「已有 l 的尝试」由不变式给出） |
| `ZWrite`、`ZAbort`、`ZBack`、`ZEnd` | 若干 `RAdv`、`RClose`（`ESRetrySim.es_sync`） |
| `ZCommit i q` | `RBack i q`，若读同时关闭读端，再加一个 `RClose` |

`ESRetryConc.es_z_rrun`：每个具体执行都有一个身份模型执行，终点为 `abs z`，抽象历史中的每次重试都来自具体历史中的一次 `ZRetry`，并且发生在对应状态的像上。所以只要具体历史被策略授权（`ZAuth P h`：每次 `ZRetry l` 时，`P` 在 `abs z` 的尝试表上允许 l），抽象历史就被授权（`ESRetryConc.es_z_auth`）。

模拟需要读方合同 `faithful_tr` 与 `accept_stable`。`ZCommit` 对应 `RBack` 有两个前提：该尝试在提交前已交付（来自 `ESClose.committed_delivered`），并且此前没有提交（来自 `CompTrace.trace_safe` 的前缀关系：提交数不超过写数，而写数至多 1）。一个违反合同的读方可以从一次写里读出两个请求。那样一次尝试会提交两次，身份模型（`AttemptAMO`）无法表达。

## 6. ES56：禁用重试时的执行层保守性

**ES-III-B 与身份模型。**

- 正向，无条件成立：`ESRetryExec.es_y_rrun`。ES-III-B 的每个执行（`YRunH`）都对应一个身份模型执行，终点是 `yemb y`，且历史中没有重试，因此在任何策略下都被授权（`ESRetryExec.es_y_rrun_auth`）。逐步对应关系：前端提交对应 `RFront`，入队对应 `RFirst`，后端读出对应 `RBack`，其余状态变化（一次交付覆盖多个请求、读端关闭影响连接上所有请求）对应若干 `RAdv`、`RClose`。
- 反向，不成立：`ESRetryWitness2.w_not_image_y` 是一个无重试的身份模型执行，它先提交了尝试 1。`ESRetryExec.es_y_image_shape` 给出每个像都满足的形状：所有尝试都是首次，尝试 i 服务逻辑请求 i；所有尝试共享一个读端（同一条连接）；第 k 个提交来自尝试 k（FIFO）；已提交的尝试恰为前缀。这个形状是必要条件。即使满足了它，抽象执行也不记录字节，所以它不是充分条件。

**具体模型与身份模型。**

- 正向：无重试的具体执行（历史中没有 `ZRetry`）给出 `NoRetry` 授权的抽象执行，所以每逻辑请求至多一次（`ESRetryConc.es_z_noretry`）。
- 反向：抽象执行不必都可实现。`ESRetryConc.es_z_one_queued` 证明具体执行的像中至多一个尝试处于排队状态（一次只开一条连接）。`ESRetryWitness2.w_not_image_z` 是一个同时有两个排队尝试的抽象执行，它不在像中。

两个具体模型的连接方式不同：ES-III-B 是一条连接上依次承载所有请求，本模型是每次尝试一条新连接。它们是同一个身份模型的两种具体化，彼此都不是对方的像。

## 7. ES57：从连接执行推出尝试层性质

`ESRetryConc.es_z_attempt_level`，在读方合同下：

- 来源：提交 (i, q) 读自尝试 i 的连接，该连接唯一的写是逻辑请求 r 的 `fwd r`，连接的 `s_got` 为 `[q]`，且 `R q (view (fwd r))`（`ESRetryConc.attempt_commit`）；
- 状态一致：每次尝试的连接是 `SDMsg.Exec` 执行，提交数 ≤ 写数 ≤ 1，写的是该尝试的逻辑请求；
- `RInv (abs z)` 与 `AttemptAMO (abs z)`：由 ES55 的模拟加上 ES-IV-A 的 `ESRetry.es_r_inv`、`ESRetry.es_attempt_amo` 推出，不是假设。

## 8. ES58：SD 边界完整性与 `BoundaryOK` 的条件关系

记 `SDBoundary x` 为尝试 x 的连接上的 SD 边界完整性：该连接的第 3 跳（`ESRetryConc.ZHop`，即 `SDTransChain.h1hop`）满足 `HopSI` 与 `Exclusive`。它蕴含该跳上 SD 的 `BoundaryViolation`（`HopSI` 或 `Exclusive` 不成立）不发生。

**已证明的蕴含。**

| 前提 | 结论 | 依据 |
| --- | --- | --- |
| `faithful_tr`、`accept_stable` | `BoundaryOK (fun q p => R q (view (fwd p))) (abs z)` | `ESRetryConc.es_z_boundaryok` |
| 上述，再加 `MsgFaithful me` 与非空写 | 每次尝试 x 都有 `SDBoundary x` | `ESRetryConc.es_z_sd_boundary` |
| 全部 | 两者同时成立 | `ESRetryConc.es58_both` |

**互不蕴含（在具体执行上，各由一个实例给出）。**

| 实例 | 读方 | `BoundaryOK` | `SDBoundary` |
| --- | --- | --- | --- |
| `ESRetryWitness2.i_bok_not_sd` | 读出的内容正确（`faithful_tr`），但报告的报文终点比写多一个单元（`me_bad`，不满足 `MsgFaithful`） | ✅ | ❌（读方报文足迹越出写方报文） |
| `ESRetryWitness2.i_sd_not_bok` | 报文边界报告正确（`MsgFaithful`），但读出的内容是 `[9]`（`mr_bad`；它对 `R := True` 满足 `faithful_tr`，对内容相等不满足） | ❌（对内容相等） | ✅ |

因此两者之间的关系是条件性的。它们都由读方合同推出，但来自合同的不同部分：`BoundaryOK` 来自 `faithful_tr` 中「读出内容与所读写满足 R」这一半；SD 边界完整性来自 `MsgFaithful`（报文终点即写的终点），以及 `faithful_tr`、`accept_stable` 给出的位置前缀关系。在具体执行上，`BoundaryOK` 不蕴含 SD 边界完整性，SD 边界完整性也不蕴含 `BoundaryOK`。

**解释（未形式化）。** 在 SD 边界完整时，读方报文 j 的所有者是写方报文 j（`SDTransJoint.h1_bridge`）。此时 `BoundaryOK` 是对「所有者对」的内容要求，属于 SD 语义层（读出内容与其所有者内容的关系），不属于结构层。本轮没有把这一对应写成 Rocq 定理。

## 9. ES59：`SafeRetry` 迁移，以及边界安全与逻辑重复的区分

**迁移。** `ESRetryConc.es_z_safe`：历史被 `SafeRetry` 授权（每次重试时，该逻辑请求先前的每次尝试都已死亡）的具体执行，每逻辑请求至多一次（`ZLogicalAMO`，与 `LogicalAMO (abs z)` 等价，`ESRetryConc.zlogical_iff`）。`ESRetryConc.es_z_noretry` 对无重试的执行给出同样的结论。两条结论都由模拟和 ES-IV-A 的定理推出，没有对具体执行假设 `LogicalAMO`。

**边界安全与逻辑重复是两回事。** `ESRetryWitness2.i_dup` 的执行如下。前端在请求已交付后放弃第一次尝试（`ZEnd`），在新连接上重试（`AnyRetry` 允许，`SafeRetry` 不允许：重试时第一次尝试已交付、读端未关闭，不是死亡状态）。随后两条连接的后端都提交了。此时每条连接都满足 SD 的 `HopSI` 与 `Exclusive`，`BoundaryOK` 成立，但同一逻辑请求被提交两次。所以在具体连接上，重复提交同样不需要任何 SD 边界违反，它是策略问题。`ESRetryWitness2.i_safe` 是对照：第一条连接的后端未提交就关闭了读端，`SafeRetry` 允许重试，最终只提交一次。

**后端真实状态与中间节点可观察状态。** `abs` 与 `ZAuth` 用的是后端真实状态。`ESRetryConc.ZObs` 是前端能看到的自身连接的情况：所服务的请求、种类、是否当前、写了什么、中止的残余、是否中止、交付了多少、后端是否关闭了读端。它不包括后端是否已经提交。`ESRetryWitness2.i_unobservable` 给出两个可达尝试：`ZObs` 相同（都已交付，后端都已关闭读端），一个已提交（`deadb` 为假），一个未提交（`deadb` 为真）。所以 `SafeRetry` 是否允许重试，不是前端可观察信息的函数。前端怎样才能安全地近似它，留给 ES-IV-C。

## 10. ES60：实例、审计与回归

| 实例 | 内容 |
| --- | --- |
| `ESRetryWitness2.i_noretry` | 一次尝试，一次提交；无重试；SD 边界、`BoundaryOK`、每逻辑请求至多一次都由一般定理给出 |
| `ESRetryWitness2.i_safe` | 读端关闭后重试，`SafeRetry` 授权，只提交一次 |
| `ESRetryWitness2.i_dup` | 交付后放弃并重试，`AnyRetry` 授权、`SafeRetry` 不授权；每条连接 SD 边界完整，重复提交 |
| `ESRetryWitness2.i_bok_not_sd`、`ESRetryWitness2.i_sd_not_bok` | ES58 的两个方向的独立性 |
| `ESRetryWitness2.i_unobservable` | 前端看到的相同，`deadb` 不同 |
| `ESRetryWitness2.w_not_image_y`、`ESRetryWitness2.w_not_image_z` | ES56 的反向不成立 |

不同授权范围的对照汇总在 `ESRetryWitness2.es_retry_instances` 中。

实例使用玩具载体：字节为 `nat`，请求为 `[1; 2; 3]`，读方 `mrt` 一次读出整个请求。实例中成立的性质都由一般定理推出。为此实例先证明了一般定理的前提：`ESRetryWitness2.mr_ok_faithful`、`ESRetryWitness2.mrt_stable`、`ESRetryWitness2.me_ok_faithful`、`ESRetryWitness2.preq_ne`。这些前提可以满足，所以一般定理不是空真的。不成立的性质由计算给出。

审计：

- 无 `Admitted`、无公理；`scripts/check-es.sh` 对全部 ES 结果运行 `Print Assumptions`；
- 新文件中的 `Hypothesis` 只有读方合同（`faithful_tr`、`accept_stable`、`MsgFaithful`、非空写）。执行、不变式、`RInv`、`LogicalAMO`、`BoundaryOK` 都是定理的结论，没有一个作为前提；
- SD 冻结检查通过，SD 与 ES01–ES50 的定义未改动。

## 11. 限制

1. **一条连接一次尝试。** 具体重试模型不在一条连接上流水线承载多次尝试。这正是 ES-III-B 与本模型彼此不是对方之像的原因。在同一条连接上重试（ES-III-B 的连接加上重试）没有建模。
2. **实例用玩具载体。** 一般定理对任意载体成立，包括 ES-III-B 使用的 HTTP/1.1 字节与 `qwrite`。但本轮的具体实例在 `nat` 上，没有用 HTTP 字节实例化。
3. **没有响应。** 模型不含后端响应，所以前端能观察到的只有自己连接上的情况（`ZObs`）。`SafeRetry` 的可观察性与可实现性见 ES-IV-C（`docs/execution-semantics-v7.md`）。
4. **前端被简化为追加逻辑请求。** ES-III 的前端执行（`StpX`）没有接入本模型。
5. **ES58 的 SD 语义层对应只是解释。** `BoundaryOK` 与 SD 语义层（所有者对的内容关系）的对应没有写成定理。
6. 本文全部结论都是模型内的证明和见证，没有在任何真实实现或环境中运行。
