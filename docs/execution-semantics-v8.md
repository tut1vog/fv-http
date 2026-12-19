# 执行语义 ES-IV-D：可计算性与最大安全重试策略的精确刻画（ES71–ES80）

ES-IV-C（v7）给出了保守策略 `KS`：在给定观察层级下，它可靠，并且包含每个可靠的观察策略。但 `KS` 对所有与观察历史一致的执行量化，本身不是前端能运行的程序。本轮回答：在每个观察层级下，最大的可靠策略能否写成可执行的判定程序；它到底由什么刻画；相对于 `SafeRetry` 的最大性与相对于逻辑至多一次（`LogicalAMO`）的最大性是否一致。

新文件是 `theories/ESObsDec.v`（一般定理）与 `theories/ESObsDecWitness.v`（玩具载体上的实例）。SD、ES01–ES70 的定义都没有改动，只在 `ESObs.v` 的注释和 v7 的措辞上做了 ES71 的更正。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| ES71 术语 | 区分三件事：按类型只依赖观察信息（`OPol` 的类型保证）、可判定（每个实例或真或假）、可执行（有一个 `bool` 程序反映它）。v7 的“按类型即可实现”已改为“按类型保证只依赖观察信息” | `ESObsDec.Observational`、`ESObsDec.Decidable`、`ESObsDec.Executable`、`ESObsDec.ExecOn` |
| ES72 可执行策略 | `KDb lv` 与 `KDb2` 是观察历史上的 `bool` 函数，分别反映 `KDP lv` 与 `KDP2` | `ESObsDec.kdb_spec`、`ESObsDec.kdb2_spec`、`ESObsDec.kd_exec`、`ESObsDec.kd2_exec` |
| ES73 观察等价的执行变换 | 在看不到关闭与提交的层级（O0、O1），删去一次尝试的全部读与关闭，得到的仍是执行，观察历史、请求与决定不变，其余尝试不变，被删的尝试读端打开、无提交 | `ESObsDec.es_surgery` |
| ES74 `KS_O0 = KS_O1`？ | 是：在每个可达历史上相等（猜想 A 成立）。交付反馈对重试安全没有帮助 | `ESObsDec.es_ks_o0_o1` |
| ES75 O0、O1 上 `KD` 完备？ | 是：在可达的决定点上 `KS ⇒ KD`（不需要读方合同），加上 v7 的可靠性得 `KS ⇔ KD`（猜想 B 在 O0、O1 成立） | `ESObsDec.es_kd_complete01`、`ESObsDec.es_ks_kd01`、`ESObsDec.es_exec_o01` |
| ES76 O2 上 `KD` 完备？ | 朴素的 `KD O2` 不完备：它读最终的交付数，而决定性的是关闭时的交付数。加上从历史读出的“早关闭”标志后得到 `KD2`，它可靠；在读方接受每个完整请求（`AccAll`）时完备。没有 `AccAll` 时 `KD2` 也不完备 | `ESObsDecWitness.kd_o2_incomplete`、`ESObsDec.kd2_sound`、`ESObsDec.es_kd2_complete`、`ESObsDec.es_exec_o2`、`ESObsDecWitness.kd2_needs_acc` |
| ES77 O3 | `KDb O3`、`KS O3` 与 `SafeRetry` 三者等价，不需要读方合同 | `ESObsDec.es_exec_o3`、`ESObsDec.es_o3_safe` |
| ES78 可执行的精确判定 | 四个层级都有：O0、O1 用 `KDb`（合同），O2 用 `KDb2`（合同与 `AccAll`），O3 用 `KDb O3`（无前提） | `ESObsDec.es_exec_o01`、`ESObsDec.es_exec_o2`、`ESObsDec.es_exec_o3` |
| ES79 两种最大性 | 没有接受的读方时不同：每个策略都 AMO 可靠，`KS` 不是最大的。读方接受完整请求、每个逻辑请求都可写时一致：AMO 可靠的策略在它授权的每个执行上只在 `SafeRetry` 允许时重试，在它的执行产生的每个历史上包含于 `KS`；`KS` 本身 AMO 可靠 | `ESObsDecWitness.amo_not_safe`、`ESObsDec.es_amo_safe`、`ESObsDec.es_amo_iff`、`ESObsDec.es_amo_ks`、`ESObsDec.es_ks_amo` |
| ES80 总结 | 第 8 节的分层表 | — |

## 1. ES71：可观察、可判定、可执行

| 性质 | 定义 | 说明 |
| --- | --- | --- |
| 只依赖观察信息 | `OPol = list oev -> nat -> Prop`；对执行上的策略，`ESObsDec.Observational`：观察历史相同的两个执行得到相同的答案 | 每个通过 `ohist` 读取的 `OPol` 都满足（`ESObsDec.opol_observational`）。这是类型给出的保证 |
| 可判定 | `ESObsDec.Decidable Pol`：对每个历史与请求，`Pol o l` 或 `¬ Pol o l` | 在经典逻辑下对任何谓词都成立，不说明前端能算出答案 |
| 可执行 | `ESObsDec.Executable Pol`：一个 `bool` 函数 `f` 与反射 `f o l = true ↔ Pol o l` | 前端能运行的程序。`ESObsDec.executable_decidable`：可执行蕴含可判定 |
| 在可达决定点上可执行 | `ESObsDec.ExecOn lv f Pol`：对每个执行产生的、处于可决定重试状态的历史，`f` 反映 `Pol` | 前端只会在自己的真实历史上、在决定点询问策略，所以这是本轮精确结论使用的形式 |

`KS` 只依赖观察信息，但写法是对所有执行的量化，不是程序。本轮的工作是在每个层级找到一个可执行的 `f`，使 `ExecOn lv f (KS lv)` 成立。

不可达的历史上 `KS` 空真，决定点之外 `KS` 也空真（`ESObsDec.ks_nondec`）；这些地方 `KDb` 可以返回 `false`，所以精确结论都限定在可达的决定点上。

## 2. ES72：可执行策略

- `ESObsDec.KDb lv o l`：对 `recon o` 中服务请求 l 的每个视图检查 `KD lv`。`ESObsDec.kdb_spec`：`KDb lv o l = true ↔ KDP lv o l`，其中 `KDP` 就是 v7 中的 `KD` 策略。
- `ESObsDec.early o i`：沿历史前进，遇到 `OClose i` 时看此刻的视图，若尝试 i 尚未写出（`wl = None`）或交付数小于写出长度，标记为早关闭。实现为对历史的一次左折叠（`ESObsDec.earlyf`）。
- `ESObsDec.KD2 o i v = KD O2 v || early o i`，`ESObsDec.KDb2` 是对应的 `bool` 函数，`ESObsDec.kdb2_spec` 是反射。

## 3. ES73：保持观察历史的执行变换

`ESObsDec.es_surgery`：设层级看不到关闭与提交（`lcls lv = false`、`lcom lv = false`，即 O0、O1）。对任意执行与任意尝试 i，存在另一个执行，满足：

- 观察历史相同，请求表 `zc` 与已开始的逻辑请求数 `zn` 相同；
- 其余尝试状态相同；尝试 i 的服务请求、种类、是否当前、写出、中止残余、是否中止、交付数都相同，没有任何提交，`pos = 0`，读端打开（关系 `ESObsDec.Rel1`，变换 `ESObsDec.clr`）。

构造：删去尝试 i 的每个读（包括提交）和每个关闭，其余步骤原样重放。删去的步骤在 O0、O1 下不产生观察（它们不改变交付数）。保留的步骤仍然合法：写、中止、交付只依赖写端与交付数，其他尝试的步骤与前端步骤不读取尝试 i 的读端状态，`Idle` 只依赖 `z_cur`。

所以，在 O0、O1 下可以改变而不影响观察历史与执行合法性的隐藏事件，恰好是单个尝试的读与关闭。交付在 O1 下可见，必须保留；在 O0 下也可以删去，但本轮不需要。O2 下关闭可见，这个变换不再保持历史；那里用另一个变换（第 5 节）。

## 4. ES74–ES75：O0 与 O1

`ESObsDec.es_kd_complete01`（不需要读方合同）：在可达的决定点上，若 `KS lv` 允许重试 l（lv 为 O0 或 O1），则服务 l 的每个视图都满足 `KD lv`。证明：若某个尝试 `KD` 为假，它在决定点上不是当前的，于是它已写出且没有中止。对它做 ES73 的变换，得到观察历史相同、仍在决定点的执行，其中这个尝试已写出、无提交、读端打开，`deadb` 为假，`SafeRetry` 不允许 l，与 `KS` 矛盾。

结合 v7 的 `ESObs.kd_ks`（需要读方合同），得 `ESObsDec.es_ks_kd01`：在可达的决定点上 `KS lv ↔ KDP lv`；即 `ESObsDec.es_exec_o01`：`KDb` 在 O0、O1 上精确实现 `KS`。

`KD` 在 O0、O1 上读的字段相同（`ESObsDec.kd01`），所以 `ESObsDec.es_ks_o0_o1`：在每个可达历史上 `KS O0 ↔ KS O1`（决定点之外两边都空真）。这回答了 v7 第 10 节的待办 2 的前半：交付反馈单独不扩大可靠重试的范围。能清除的只有中止或取消的尝试；已写出的尝试无论交付了多少，读端都可能仍然打开。

## 5. ES76：O2 与可信关闭信息

**朴素 `KD O2` 不完备。** `ESObsDecWitness.kd_o2_incomplete`：请求 `[1; 2; 3]` 交付 2 个字节后后端关闭读端，之后第 3 个字节仍被交付。`KS O2` 允许重试（关闭发生在完整交付之前），`KD2` 也允许，但 `KD O2` 看到的最终交付数是 3，不允许。

**`KD2` 可靠**（读方合同）。`ESObsDec.early_dead`：历史上标记为早关闭的尝试，在当前状态读端关闭且没有提交。关闭那一刻交付数小于请求长度（或尚未写出），由 `ESClose.committed_delivered` 与 `got ≤ fwds`，此刻没有提交；关闭之后读不再可能，所以以后也没有。`ESObsDec.kd2_sound` 由此得出可靠性。另有 `ESObsDec.early_close`（无前提）：读端在未写出时关闭的尝试一定被标记。

**`KD2` 完备**，在 `AccAll` 下：读方接受每个完整请求，`∀ w, P w → ∃ q r c, mr (wb w) = MAcc q r c`。`ESObsDec.es_surgery2`：若尝试 i 读端已关闭、无提交、已写出、未中止、未被标记早关闭，则存在观察历史相同的执行，其中尝试 i 已提交，其余尝试不变。构造：找到关闭那一步，此时交付数已不小于请求长度，后端位置为 0、中止残余为空，可读字节就是整个请求；在关闭之前插入一次接受读（提交），如果读方没有同时关闭，再补一个关闭步骤。两种情况下这一段在 O2 下都只产生一个 `OClose i`。关闭之后尝试 i 只可能有交付、重复关闭和放弃，这些在新执行上同样合法，观察相同。

`ESObsDec.es_kd2_complete`：在可达的决定点上 `KS O2 ⇒ KDP2`。若某个尝试 `KD2` 为假：它若在当前状态未死亡，执行本身就是反例；若已死亡，它读端已关闭、无提交、且关闭晚于完整交付，ES76 的变换给出观察相同、它已提交的执行。`ESObsDec.es_exec_o2`：`KDb2` 在 O2 上精确实现 `KS`。

**当前定理中的 `AccAll` 不能无条件删除。** `ESObsDecWitness.kd2_needs_acc`：读方从不接受（`ESObsDecWitness.mrn`），请求完整交付后读端关闭。任何执行都不会提交，`KS O2` 允许重试，但 `KD2` 不允许。这个反例只说明整条前提不能删去；`AccAll` 是否为最弱的必要条件（例如只要求读方接受可达执行中实际出现的完整请求）仍待研究，见第 9 节。

**可信关闭信息增加的恰好是**：读端在请求完整交付之前（或写出之前）关闭的尝试是死亡的。晚于完整交付的关闭不提供任何信息，因为在接受完整请求的读方下，同一个历史也可能来自先提交再关闭的执行。

## 6. ES77–ES78：O3 与可执行的精确判定

`ESObsDec.es_exec_o3`：在可达的决定点上 `KDb O3 = true ↔ KS O3`；`ESObsDec.es_o3_safe`：`KDb O3 = true ↔ SafeRetry`。都不需要读方合同：O3 下 `KD O3` 就是 `deadv`，历史决定 `deadb`（`ESObs.es_o3_exact`、`ESObs.safe_view`）。

| 层级 | 精确的可执行策略 | 前提 |
| --- | --- | --- |
| O0、O1 | `KDb`：每个服务 l 的尝试已中止，或不是当前的且未写出 | 读方合同 |
| O2 | `KDb2`：上述条件，或早关闭 | 读方合同、`AccAll` |
| O3 | `KDb O3`：`deadv` | 无 |

## 7. ES79：相对于 `SafeRetry` 与相对于 `LogicalAMO` 的最大性

定义：

- `ESObsDec.AMOSound lv Pol`：`Pol` 授权的每个执行（任意调度、任意长度）都满足 `ZLogicalAMO`。量化的是全部被授权的执行，不是某一个恰好没有重复提交的执行。读方（环境）是实例参数，固定不变。
- `ESObsDec.SoundOn lv Pol`：在 `Pol` 授权的每个执行上，`Pol` 只在 `SafeRetry` 允许时重试。v7 的 `Sound` 对所有执行量化，比它强（`ESObsDec.sound_soundon`）。

结论：

1. `ESObsDec.es_soundon_amo`（读方合同）：`SoundOn ⇒ AMOSound`。
2. 没有接受的读方时两者不同。`ESObsDecWitness.amo_not_safe`：读方 `mrn` 从不接受，任何执行都没有提交，所以允许一切重试的策略 `AnyPol` 在每个层级都 AMO 可靠；而在一个可达历史上（尝试已写出、读端打开），`KS O3` 不允许重试。所以此时 AMO 意义下的最大策略严格大于 `KS`。
3. `ESObsDec.es_amo_safe`（读方合同、`AccAll`、每个逻辑请求都可写 `HP`）：`AMOSound ⇒ SoundOn`。证明：若 `Pol` 在某个被授权的执行上越过一个未死亡的尝试重试，就把执行延长：重试、写出新尝试，再只用后端步骤让新尝试提交（`ESObsDec.can_commit`）；旧尝试若已提交，已有两次提交；否则同样让它提交。延长部分只有一次重试，就是 `Pol` 刚允许的那次，所以仍被 `Pol` 授权，却提交了同一逻辑请求两次。`ESObsDec.es_amo_iff`：两者等价。
4. 授权只依赖观察历史：重试在每个层级都可见（`ESObsDec.zoauth_hist`、`ESObsDec.zoauth_obs`）。所以 `ESObsDec.es_amo_ks`：在同样前提下，AMO 可靠的策略在它授权的执行产生的每个决定点历史上包含于 `KS`。`ESObsDec.es_ks_amo`：`KS` 本身 AMO 可靠。

所以猜想 C 的答案是：在读方接受完整请求、请求都可写的前提下，相对于 `LogicalAMO` 的最大策略与相对于 `SafeRetry` 的最大策略（`KS`）在可达的授权历史上一致；无条件去掉 `AccAll` 就可能不一致（`amo_not_safe`）；最弱条件仍待研究。

## 8. ES80：分层总结

| 层级 | 精确判定 | 可执行 | 最大策略的刻画 | 所需前提 | 实例 | 开放 |
| --- | --- | --- | --- | --- | --- | --- |
| O0 | `KS O0 ↔ KDP O0` | `KDb O0` | 每个服务 l 的尝试已中止，或已放弃且未写出 | 读方合同（可靠性）；完备性无前提 | v7 `o1_o2_strict` 的 O0 部分 | — |
| O1 | 与 O0 相同；`KS O1 = KS O0` | `KDb O1` | 同上 | 同上 | 同上 | — |
| O2 | `KS O2 ↔ KDP2`；朴素 `KD O2` 不完备 | `KDb2` | 上述条件，或读端在完整交付前关闭 | 读方合同、`AccAll`（不能无条件删除，`kd2_needs_acc`；是否最弱待研究） | `kd_o2_incomplete`、`kd2_needs_acc` | 读方只接受部分完整请求时的精确刻画 |
| O3 | `KS O3 ↔ SafeRetry` | `KDb O3` | `deadb` | 无 | v7 `o2_o3_strict` | — |
| 最大性 | `AMOSound ↔ SoundOn`；授权历史上 AMO 可靠 ⊆ `KS` | — | `KS` | 读方合同、`AccAll`、`HP`；没有 `AccAll` 时不成立（`amo_not_safe`） | `amo_not_safe` | 只对部分请求接受的读方 |

猜想的结论：

- 猜想 A（`KS_O0 = KS_O1`）：成立，在每个可达历史上（`es_ks_o0_o1`）。
- 猜想 B（可达决定点上 `KD_i ⇔ KS_i`）：O0、O1 成立；O3 成立；O2 对 v7 的 `KD O2` 不成立，对加了早关闭标志的 `KD2` 在 `AccAll` 下成立。
- 猜想 C：见第 7 节，依赖读方是否接受完整请求。

审计：

- 无 `Admitted`、无公理；`scripts/check-es.sh` 对全部 ES 结果运行 `Print Assumptions`，引用检查覆盖 v1–v8；
- 新文件的 `Hypothesis` 只有读方合同 `faithful_tr`、`accept_stable`，`AccAll` 与 `HP`，并且只出现在需要它们的定理上：O0、O1 的完备性、O3 的全部结论、两个执行变换中的第一个、授权的观察不变性都不需要前提；
- SD 冻结检查通过，SD 与 ES01–ES70 的定义未改动。

## 9. 限制与待办

1. 精确结论只在可达的决定点上成立；历史是否可达本身没有给出判定程序（前端只在自己的真实历史上询问，所以不需要）。
2. 当前 O2 完备性定理中的 `AccAll` 不能无条件删除（`kd2_needs_acc`、`amo_not_safe`），但它是否为最弱必要条件仍待研究（开放义务）。读方可能拒绝某些完整请求时，`KS O2` 的精确形式要看读方对具体请求的行为，本轮没有刻画。
3. ES79 的一致性需要 `AccAll` 与 `HP`，并且只在策略自己授权的执行上比较；未被授权的历史上的取值不影响任何执行。
4. 观察模型中仍没有响应、超时、重排；O1–O3 的额外信息按可信建模。
5. 仍是一条连接一次尝试，不含同一连接上的重试与连接池。
6. 下一阶段：按用户的安排，ES-R 处理义务 O-a′（每个 `H1Rep` 历史都能由执行产生，即反向可达性），之后才是连接池。（已完成：见 [`execution-semantics-v9.md`](execution-semantics-v9.md)。）
7. 本文全部结论都是模型内的证明和见证，没有在任何真实实现或环境中运行。
