# 执行语义 ES-IV-C：可观察性与重试策略的可实现性（ES61–ES70）

ES-IV-B（v6）的 `ESRetryWitness2.i_unobservable` 说明，前端在某一时刻看到的状态快照不足以确定 `deadb`。但快照不可区分，不代表完整观察历史也不可区分：一个有记忆的策略也许能利用历史。本轮回答以下问题：一个只能使用前端观察历史的策略，在什么条件下能保证每逻辑请求至多一次；在给定观察能力下，它最多可以允许哪些重试。

本轮所有结论都建立在 ES-IV-B 的具体重试模型（`ESRetryConc`）上。SD 与 ES01–ES60 的定义都没有改动。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| ES61 观察字段审计 | `ZObs` 中，所服务的请求、种类、是否当前、写了什么、是否中止属于前端直接可见；交付字节数需要传输层反馈；读端关闭需要后端的关闭信息；是否已提交只有后端知道，前端需要可信确认才能得到。据此分四个层级 O0–O3 | `ESObs.lvl`、`ESObs.O0`、`ESObs.O1`、`ESObs.O2`、`ESObs.O3` |
| ES62 逐事件观察与观察历史 | 前端自己的步骤总是可见；后端步骤只显示其层级可见的变化；只等待更多字节的读什么也不产生 | `ESObs.oev_of`、`ESObs.ohist` |
| ES63 观察等价 | 等价关系；历史随最后一步增长；低层级是高层级的投影，高层级等价蕴含低层级等价；观察历史决定前端对每次尝试的视图，也决定能否作出重试决定 | `ESObs.ohist_snoc`、`ESObs.ohist_proj`、`ESObs.obseq_mono`、`ESObs.es_recon`、`ESObs.obseq_decision` |
| ES64 历史层面的不可区分 | 两个执行在 O2 下完整观察历史相同，都处于可以决定重试的状态，`SafeRetry` 一个允许、一个不允许 | `ESObsWitness.h_unobservable` |
| ES65 观察策略 | 策略是观察历史与逻辑请求上的谓词，按类型保证只依赖观察信息（是否可判定、可执行是另外的问题，见 v8 ES71）。可靠的策略授权的每个执行都被 `SafeRetry` 授权，每逻辑请求至多一次 | `ESObs.Sound`、`ESObs.ZOAuth`、`ESObs.es_obs_auth`、`ESObs.es_obs_logical` |
| ES66 精确实现 | O3 下可以：`SafeRetry` 是观察历史的函数。O0、O1、O2 下不可以：没有任何观察策略与 `SafeRetry` 处处一致 | `ESObs.es_o3_exact`、`ESObsWitness.no_exact_below_o3` |
| ES67 保守策略 | `KS lv o l`：与观察历史 o 一致、且可以决定重试的每个执行都允许重试 l | `ESObs.KS` |
| ES68 可靠性与最大允许性 | `KS` 可靠；每个可靠的观察策略都包含于 `KS`。可计算的下界 `KD` 也可靠 | `ESObs.ks_sound`、`ESObs.ks_maximal`、`ESObs.kd_sound`、`ESObs.kd_ks` |
| ES69 可信信息的作用 | `KS` 随层级单调增大；从 O1 到 O2、从 O2 到 O3 都是严格增大 | `ESObs.ks_mono`、`ESObsWitness.o1_o2_strict`、`ESObsWitness.o2_o3_strict` |
| ES70 实例 | 一个由 `KD O2` 在观察历史上授权重试的执行，只提交一次 | `ESObsWitness.i_kd_run` |

## 1. ES61：观察字段审计与观察层级

| 字段（v6 的 `ZObs` 与提交） | 谁知道 | 层级 |
| --- | --- | --- |
| 所服务的逻辑请求 `z_lid`、种类 `z_kind`、是否当前 `z_cur` | 前端自己的决定 | O0 |
| 写了什么（`s_fwd`）、是否中止（`s_fclosed`） | 前端自己的写端 | O0 |
| 中止残余 `s_tail` | 前端自己的写端；`deadb` 不需要它，视图中不保留 | — |
| 交付字节数 `s_dlv` | 后端收到的字节；前端需要传输层反馈 | O1 |
| 后端读端是否关闭 `s_bclosed` | 后端；前端需要关闭信息（例如连接被对端关闭） | O2 |
| 后端是否已提交 `s_got` | 只有后端；前端需要可信的提交确认 | O3 |

`ESObs.lvl` 用三个布尔值表示后三类信息是否可得。O0 = 只看自己，O1 = 加交付反馈，O2 = 再加关闭信息，O3 = 再加提交确认。v6 的 `ZObs` 包含 `s_dlv` 和 `s_bclosed`，相当于 O2。按本表，它高估了一个只看自己的前端。

## 2. ES62：逐事件观察

`ESObs.oev_of lv z e z'` 给出一步的观察：

| 具体步骤 | 观察 |
| --- | --- |
| `ZFront` | `OFront` |
| `ZFirst`、`ZRetry l` | `OFirst`、`ORetry l` |
| `ZWrite i` | `OWrite i n`，n 为所写请求的字节数（前端知道自己写了什么） |
| `ZAbort i k`、`ZEnd i` | `OAbort i`、`OEnd i` |
| `ZBack i e`、`ZCommit i q` | 依层级：交付数变了时为 `ODlv i d`（需 O1）；读端由开到关时为 `OClose i`（需 O2）；提交数增加时为 `OCommit i`（需 O3）；否则什么也没有 |

后端步骤只按其效果显示，不按事件种类显示：一次只等待更多字节的读、一次在低层级下进行的关闭，都是隐藏的内部事件。`ESObs.ohist lv h z` 是执行 (z, h) 的观察历史。

## 3. ES63：观察等价

`ObsEq lv z h z' h'` 表示两个执行在层级 lv 下观察历史相同。已证明：

- 它是等价关系（`ESObs.obseq_refl`、`ESObs.obseq_sym`、`ESObs.obseq_trans`）；
- 历史随最后一步增长：`ohist (h ++ [(z, e)]) z' = ohist h z ++ oev_of z e z'`（`ESObs.ohist_snoc`），所以执行前缀的历史是历史的前缀；
- 投影：低层级的历史是高层级历史滤去低层级看不到的观察（`ESObs.ohist_proj`），所以高层级等价蕴含低层级等价（`ESObs.obseq_mono`）；
- 历史决定视图：`ESObs.recon` 从历史重建前端对每次尝试的视图 `vw`（请求、种类、是否当前、写的长度、是否中止，以及层级允许的交付数、关闭、提交）。`ESObs.es_recon` 证明重建结果恰好等于真实状态的视图。重建不需要读方合同；
- 能否作出重试决定是可观察的：没有当前尝试（`Idle`）与逻辑请求已存在（`l < zn`）在等价的执行上同真同假（`ESObs.obseq_decision`）。

## 4. ES64：完整观察历史层面的不可区分

`ESObsWitness.h_unobservable` 给出两个执行，都处于可以决定重试的状态（没有当前尝试，逻辑请求 0 已存在）：

1. 写出请求，交付全部 3 个字节，后端读出并提交，随后关闭读端，前端放弃尝试；
2. 写出请求，交付全部 3 个字节，后端未读就关闭读端，前端放弃尝试。

两者在 O2 下的完整观察历史相同，都是：前端提交、首次尝试、写 3 字节、交付到 3、读端关闭、放弃。`SafeRetry` 在第 2 个执行上允许重试 0，在第 1 个上不允许。两者在 O3 下的历史不同，因为第 1 个多一个 `OCommit`。所以 v6 的快照不可区分可以提升到完整历史：在 O2 及以下，记忆不能弥补缺少的提交信息。

## 5. ES65：只依赖观察历史的策略

- 观察策略 `OPol` 是 `list oev -> nat -> Prop`。它只能读观察历史，所以按类型保证只依赖观察信息。这不等于可实现：返回 `Prop` 的谓词不一定可判定，更不一定是前端能运行的程序（例如 `KS` 对所有执行量化）。可观察、可判定、可执行三者的区分见 [`execution-semantics-v8.md`](execution-semantics-v8.md) 第 1 节（ES71）。
- 可靠性 `Sound lv Pol`：对每个执行，若它处于可决定重试的状态且 `Pol` 在它的观察历史上允许重试 l，则 `SafeRetry` 在真实状态上也允许。
- 授权 `ZOAuth lv Pol h`：执行中每次 `ZRetry l` 都被 `Pol` 在它之前的观察历史上允许。
- `ESObs.es_obs_auth`：可靠策略授权的执行被 `SafeRetry` 授权（`ZAuth SafeRetry`）。`ESObs.es_obs_logical`：在读方合同下，这样的执行每逻辑请求至多一次。

## 6. ES66：精确实现 `SafeRetry` 的可能与不可能

- 可能（O3）：`ESObs.es_o3_exact`。在可决定重试的状态上，`KS O3 (ohist O3 h z) l` 当且仅当 `SafeRetry` 在 z 上允许 l。原因是 O3 的视图决定每次尝试的 `deadb`（`ESObs.deadb_view`、`ESObs.safe_view`）。
- 不可能（O0、O1、O2）：`ESObsWitness.no_exact_below_o3`。对任何不高于 O2 的层级，都不存在一个观察策略，使它在每个可决定重试的状态上与 `SafeRetry` 同真同假。证明用 ES64 的两个执行，并通过 `obseq_mono` 把 O2 的等价传到更低层级。

## 7. ES67–ES68：保守策略及其最大性

`KS lv o l`（KnowledgeSafe）：对每个观察历史为 o、可决定重试的执行，`SafeRetry` 都允许 l。

- 可靠性：`ESObs.ks_sound`。
- 最大允许性：`ESObs.ks_maximal`。对任何可靠的观察策略 P，P o l 蕴含 `KS lv o l`。
- 结合 ES65：在给定观察层级下，由 `KS` 授权的执行每逻辑请求至多一次；任何其他可靠策略允许的重试，`KS` 都允许。

这里的最大性是相对于 `SafeRetry` 的。`KS` 是否也是所有能保证 `LogicalAMO` 的观察策略中最宽松的，本轮没有证明。

**可计算的下界 `KD`。** `KS` 是对所有一致执行的全称量化，不能直接计算。`ESObs.KD lv v` 只看视图：中止的尝试、未写且已放弃的尝试，在任何层级都已死亡；在 O2 下，读端在请求完整交付之前关闭的尝试也已死亡（未完整交付就不可能提交，来自 `ESClose.committed_delivered`）；在 O3 下，`KD` 恰好就是 `deadb`。`ESObs.kd_sound` 证明以 `KD` 为判据的策略可靠，所以它包含于 `KS`（`ESObs.kd_ks`）。

## 8. ES69：观察能力与允许集合

- 单调：`ESObs.ks_mono`。低层级 `KS` 允许的重试，高层级 `KS` 也允许。
- O1 → O2 严格：`ESObsWitness.o1_o2_strict`。执行如下：请求只交付了 3 个字节中的 2 个，后端就关闭了读端，前端随后放弃。`KS O2` 允许重试，由 `KD O2` 证明。`KS O1` 与 `KS O0` 不允许：另一个执行有相同的 O1 历史，但后端没有关闭，那里第一次尝试仍是已写、读端开着，没有死亡。
- O2 → O3 严格：`ESObsWitness.o2_o3_strict`，用 ES64 的第 2 个执行。`KS O3` 允许重试，`KS O2` 不允许。
- O0 与 O1：`KD` 在两者上相同，`KS O0 ⊆ KS O1`。两者是否相等本轮没有证明；在本轮实例中，交付反馈单独不改变判断，要有关闭信息才有用。（v8 已证明两者在每个可达历史上相等：`ESObsDec.es_ks_o0_o1`。）

所以，增加可信的观察信息确实扩大可靠重试的范围：关闭信息使“请求未完整交付就被关闭”的尝试变成可判定的死亡；提交确认使 `SafeRetry` 成为观察历史的函数，并且有可执行的判定程序（v8：`ESObsDec.es_exec_o3`）。

## 9. ES70：实例、审计与阶段总结

实例（玩具载体，与 v6 相同：请求 `[1; 2; 3]`，读方 `mr_ok`）：

| 实例 | 内容 |
| --- | --- |
| `ESObsWitness.h_unobservable` | ES64 |
| `ESObsWitness.no_exact_below_o3` | ES66 的不可能性 |
| `ESObsWitness.o1_o2_strict`、`ESObsWitness.o2_o3_strict` | ES69 的严格包含 |
| `ESObsWitness.i_kd_run` | 部分交付后读端关闭，`KD O2` 在观察历史上授权重试，第二次尝试提交，整个执行只提交一次（`es_obs_logical`） |

审计：

- 无 `Admitted`、无公理；`scripts/check-es.sh` 对全部 ES 结果运行 `Print Assumptions`，引用检查覆盖 v1–v7；
- 新文件中的 `Hypothesis` 只有读方合同 `faithful_tr`、`accept_stable`，只用于 `KD` 的可靠性和至多一次。观察历史、视图重建、`KS` 的可靠性与最大性、O3 的精确性都不需要合同；
- `KS` 中执行的可达性与一致性是量化的对象，不是假设；
- SD 冻结检查通过，SD 与 ES01–ES60 的定义未改动。

三个问题的区分：

1. 能否判断后端是否已提交：O3 能；O2 及以下不能（ES64）。
2. 能否安全地批准重试：任何层级都能（`KS` 可靠）；能批准的范围随层级严格增大（ES69），O3 下与 `SafeRetry` 一致（ES66）。
3. 能否保证业务效果恰好发生一次：超出本模型。模型只有协议层的提交，没有应用语义。

## 10. 限制与待办

1. `KS` 的最大性只相对于 `SafeRetry`；相对于 `LogicalAMO` 的最大性没有证明。（v8 ES79 已回答：读方接受完整请求时两者在授权历史上一致，否则不一致。）
2. O0 与 O1 的允许集合是否相等没有证明；O2 下 `KS` 的精确刻画（`KD O2` 是否等于 `KS O2`）也没有证明，本轮只有下界和实例上的上界。精确刻画需要对一般执行做改写论证（去掉隐藏的关闭或提交后仍得到可达执行）。（v8 ES73–ES76 已完成：O0 与 O1 相等；`KD O2` 不完备，加早关闭标志后的 `KD2` 在读方接受完整请求时精确。）
3. 观察模型中没有响应、超时、重排；O1–O3 的额外信息按“可信”建模，没有考虑伪造或延迟的确认。
4. 仍是一条连接一次尝试，不含连接池。按审查意见，连接池放到可观察性研究之后。
5. 实例用玩具载体，没有用 HTTP 字节实例化。
6. **ES 待办义务 O-a′（来自 DA 分支的移交，未排期）**：每个 H1 可表示（`H1Rep`）的历史能否由执行产生，即反向可达性。登记于此，何时开展由用户决定。（已排期：ES-IV-D 之后的 ES-R 阶段，见 v8 第 9 节。）
7. 本文全部结论都是模型内的证明和见证，没有在任何真实实现或环境中运行。
