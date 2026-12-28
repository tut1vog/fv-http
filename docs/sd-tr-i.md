# SD-TR-I：允许中止的事务精化，独立可行性验证

SD-TR 是一条独立候选：安全定义为“具体执行精化一个抽象事务机”，不修改也不替代 HCC-X。本轮（TR01–TR10）只回答它在当前执行域内是否成立、是否独立、相对 HCC-X 有没有增量价值。HCC-X v0.1、v0.2 候选、RT 与 HF 的定义和定理都没有改动。本轮已由用户验收，TR10 裁决为 B；后续是 SD-TR-II（TR11–TR20，与 HCC-X v0.2 交叉验证）。

## 一、结论

**裁决（用户已确认）：B，HCC-X 的参考安全规约。** SD-TR 在这个域内有独立语义；它的主要价值是验证 HCC-X 的 Safe 与关联冲突、解释 Gap，并指出 HCC-X 的执行观察缺少哪一类记录。依据见第八节。

| 用户的问题 | 答案 | 依据 |
| --- | --- | --- |
| 能否独立识别 RT 的真实响应错配 | 能。在任意可达执行中，抽象机拒绝，当且仅当发生了错误归属 | `TRRun.walk_exactly`、`TRRun.wire_exactly` |
| 能否解释合法终止，且不掩盖先前的错误 | 能。中止总被允许，错误永久保留；四条旧 Gap 都变为 Safe，先错配后中止的执行仍是 Viol | `TRMach.stops_free`、`TRMach.never_mended`、`TRHcc.gaps_closed`、`TRHcc.half_seen` |
| 能否证明某项 HCC-X 要求的显式记录可由其他证据推出 | 能，但有条件：代理每条响应至多取用一次时，最后一条来源记录可以推出。对任意代理不成立 | `TRHcc.row_implied`、`TRSource.last_row_safe`、`TREx.one_hidden_gap` |
| 是否存在独立通信错误与精化失败的双向定理 | 存在。适用于整个首轮研究域，不只是安全执行 | 同第一行 |

## 二、研究域（TR01）

单一代理、两跳、每个客户端请求至多转发一次（`TRRun.Single`）。排除共享响应（因此 T-FINAL-L1 域外）、重试、缓存、1xx 与协议切换。执行取自现有系统，不是新的玩具模型。不同的域分开写，结论不混用：

| 域 | 内容 | 对代理的假设 |
| --- | --- | --- |
| `TREx.WDom` | `RTSys` 的八位组执行 | 每个状态满足 `TRRun.sourced`：流上已有内容时，该流的回答已经选定。没有说明选得对。对正确代理以外的一般执行没有证明，具体执行中逐步检查 |
| `TRSettle.Dom` | `RTSettled` 的执行，任一端可随时重置流，源站可关闭 | 无。`sourced` 在这里是定理（`TRRun.walk_sourced`） |
| `TRSource.ODom` | `Dom` 加上“每条上游响应至多取用一次” | 关于存储的操作规则，不涉及响应交给谁。互换两条响应的代理满足它（`TREx.crossed_once`） |
| `TRHcc.FDom` | `Dom` 加上“代理的回答都是最终响应” | 只在与 HCC-X 比较时使用 |

四个域都包含会选错的代理，可达性没有带入安全结论。错误来源取自字节区间和动作的操作数，不由报文内容比较得到。

## 三、提交事件与抽象事务机（TR02、TR03）

**提交事件** `TRMach.commit`：上游的写出、读取、回答和代理的选择沿用 `RTSys.event`，坐标是从连接开始计的八位组区间（V-15）；另有 `Put i`（流 i 上首个不可撤销的回答单元）、重置、关闭、丢弃与放弃。代理内部的选择本身不算对外交付，`Put` 才是。事件随执行的每一步产生（`TRRun.news`），不是事后查表。

**抽象机** `TRMach.does` 从正面操作定义：为某个事务写出请求；源站取走一次、回答一次；代理取走响应一次；为事务选定一个回答；只把响应交给它所属的事务；任何一方都可以停止。

独立性按常量级依赖核对（`Print All Dependencies`）：上述定义、`Misdelivered` 与 `Settled` 不含 HCC-X 的冲突、完整性或裁决；唯一来自 X 系列文件的常量是请求头的编码函数 `XOneView.h2heads`，经由 REF 的客户端引入。`walk_exactly` 的证明另外用到 RT 证明中的记账引理，同样没有冲突或裁决。

**独立的错误** `TRRun.Misdelivered` 只谈执行：流 i 上已经出现回答；它选定的是第 n 条响应；这些八位组是源站对某个请求的回答；而那个请求的八位组是为另一条流写出的。

**双向定理** `TRRun.walk_exactly`：对任意调度、任意时刻、任意选择的代理，

    ¬ OK(p)  ⟺  Misdelivered(执行)

因此在这个域内，抽象机既不漏掉错误归属，也不因中止或其他原因多拒绝。需要说明两点：两侧都沿真实字节区间追溯来源，定理的内容是抽象机的其余条件在任意执行中都不会失败，以及逐事件的判断与最终状态一致；这个域里源站与代理对边界从不分歧，所以抽象机关于八位组的条件没有被触发过。

## 四、OK 与 Settled（TR04）

`OK`：迄今的提交前缀可由抽象机执行。`TRSettle.Settled`：已开始的事务义务都已了结，不要求连接关闭，也不谈对错。

- 失步的前缀不可修复：`TRMach.never_mended`；中止或关闭之后错误仍在：`TRRun.misdelivery_stays`。
- 两者独立，四种组合都有可达见证：`TREx.four_labels`。
- 与 `RTOver.Over` 不相等：`Settled` 当且仅当 `Over` 加上“客户端开始的流都已到达代理”（`TRSettle.settled_iff`）。缺少后一条时，`Over` 会因在途的帧而失去（`TREx.over_lost`）。这是对 RT-III-C 的 `Over` 的一处补充说明，RT 的定理不受影响。
- 只有重置而代理没有放弃请求时，尚未了结（`TREx.unsent_pending`）。

## 五、观察与裁决（TR05）

`TRObs` 对任意执行域与观察定义裁决：Safe 要求存在相容执行，且全部 `OK ∧ Settled`；Viol 要求存在相容执行，且全部不 `OK`；Gap 是其余；没有相容执行是 Invalid。相容集合只由域和观察决定，不剔除错误执行。

- 非空与互斥：`TRObs.actual`、`TRObs.verdicts_apart`。
- 证据增加、且仍有相容执行时，已确定的裁决不会反转：`TRObs.safe_mono`、`TRObs.viol_mono`。
- 任何只看同一观察的可靠判定，都不会比它判出更多：`TRObs.safe_maximal`、`TRObs.viol_maximal`。

Gap 量化所有相容执行，一般情形没有给出算法，本轮只作参考语义。

**哪些记录足够**：客户端与代理的日志和动作，加上连接是否结束，足以裁决域内的每一次执行（`TRSettle.near_enough`）。源站是否读过某个未答复的请求不影响裁决。所以剩下的 Gap 只有“尚未完成”一种。

## 六、RT 执行、Gap 与终止（TR06、TR07、TR09）

| 执行 | OK | Settled | 依据 |
| --- | --- | --- | --- |
| 正确回传（八位组） | 是 | 是 | `TREx.octet_labels` |
| 互换回传（八位组） | 否 | 是 | 同上 |
| 重复回传（八位组） | 否 | 否，有一条响应未处置 | 同上、`TREx.doubled_wrong` |

隐藏代理的选择以后，正确与互换两次执行在每条连接的八位组、两端状态和转发记录上完全相同，裁决是 Gap，且不存在只看这些观察的判定（`TREx.octets_gap`）。这是一组具体的可达执行，不是对任意部署的断言。

四条在 v0.1 中永久为 Gap 的合法终止（`cancel_half`、`cancel_reading`、放弃后的 `cancel_unsent`、`closed_untaken`）都判 Safe（`TRHcc.gaps_closed`）。两个负面对照：

- `misrouted`：先中止一条流，再把它的响应交给另一条流，仍判错（`TREx.misrouted_wrong`）；
- `half_wrong`：错误响应只交付了开头，随后所有流都被重置；已经了结，但判 Viol（`TRHcc.half_seen`）。

错误响应完整写出和只写出首个单元都已分别检查（`TRHcc.wrong_runs`）。

## 七、来源记录的数量（TR08）

有限定理（`TRRow`，n ≥ 2）：

| 已知条件 | 建立 Safe 至少需要的来源记录 | 依据 |
| --- | --- | --- |
| 没有单射证据 | n | `TRRow.all_needs` |
| 有独立的单射证据 | n − 1 | `TRRow.inj_needs` |

这是初等组合结论，不主张新颖。值得问的是单射证据从哪里来：

- 对任意代理得不到：重复回传是可达的，缺一条记录时裁决为 Gap（`TREx.one_hidden_gap`）。
- 代理取用响应后就从存储中移除时，由操作语义推出，不需要知道响应交给了谁（`TRSource.once_iff`）。此时对任意数目的事务，其余来源都正确，最后一条也正确（`TRSource.last_row`）；所以一条正确且已了结的执行，隐藏最后一条来源记录后仍判 Safe（`TRSource.last_row_safe`）。
- `last_row_safe` 是观察充分性结论，前提中有执行本身的事实（`ok`、`st`、代理至多取用一次）。它不是判定程序：面对一份不知是否安全的记录，不能只凭看到其余 n − 1 条就判 Safe。要用于 HCC-X，须先把这些前提换成可观察的条件，并独立证明代理的取用规则。
- 即使单射，缺两条仍是 Gap（`TREx.two_hidden_gap`）。

同一执行上，v0.1 与 v0.2 判 Safe；去掉这一条来源记录后，两者都因缺少该记录不再判 Safe，无论来源表是否声明完整；SD-TR 在取用一次的域内仍判 Safe（`TRHcc.row_implied`）。这条记录可由其他证据推出，不等于 HCC-X 的要求有误：HCC-X 没有假设代理的取用规则。

## 八、与 HCC-X 对照（TR10）

v0.2 指 PR #872 的两跳层 `UV02.QTSafe`、`QTViol`、`QTGap`，在 `TRHcc` 中用 main 上的组成部分写出同样的定义。在这个域的观察上，v0.2 两跳层与 v0.1 的裁决完全相同（`TRHcc.v2_same`），所以下表两者并列。SD-TR 列用客户端加代理的记录。

| 执行 | v0.1 与 v0.2 | SD-TR | 差异归类 |
| --- | --- | --- | --- |
| `right_two` | Safe | Safe | 无 |
| `crossed_two`、`doubled_two`、`misrouted` | 关联冲突 | Viol | 无 |
| 四条旧 Gap | Gap | Safe | HCC-X 的观察没有登记终止事实；执行安全 |
| `half_right` | Gap | Safe | 同上，未写完的消息 |
| `half_wrong` | Gap | **Viol** | HCC-X 的执行观察没有登记已开始而未写完的回答及其来源 |
| `begun_wrong` | 无关联冲突，不判 Safe | **Viol** | 同上 |

表中“关联冲突”指 `Assoc` 成立；`misrouted` 判 Viol 已由 `RTAbortEx.misrouted_viol` 证明，另外两条没有重新证明观察良构。

一般结论，不要求代理选择正确；涉及 Safe 的两行要求代理的回答都是最终响应：

| 关系 | 结果 | 依据 |
| --- | --- | --- |
| HCC-X Safe，SD-TR Viol 或 Gap | 不出现。v0.1 与 v0.2 的 Safe 在这个域内可靠 | `TRHcc.v01_safe_sound`、`TRHcc.v2_safe_sound` |
| HCC-X 关联类冲突，SD-TR Safe 或 Gap | 不出现 | `TRHcc.v01_assoc_sound` |
| HCC-X Gap，SD-TR Safe | 出现，见上表 | `TRHcc.gaps_closed` |
| HCC-X Gap，SD-TR Viol | 出现。v0.1 找到错误归属，当且仅当该回答已写完 | `TRHcc.assoc_exactly`、`TRHcc.half_told` |
| 两边都是 Gap | 出现。用 HCC-X 的观察时，SD-TR 对 `half_wrong` 也只能判 Gap | `TRHcc.no_reading` |
| HCC-X 单跳或转换类冲突 | 不比较：SD-TR 不判断这两类 | 第九节 |

### 最重要的发现

`half_right` 与 `half_wrong` 是两次可达执行，给 HCC-X 的观察相同，一次每条流收到的是自己的回答，另一次收到的是对方回答的开头。因此任何只看这个观察的条件，包括将来的版本，都不能正确判断 `OK`（`TRHcc.no_reading`）。这是观察的缺口，不是冲突条款的错误。

补上一张表就够：每个已经开始的回答，不论是否写完，都登记来源。此时 `OK` 等价于表中每一对都是已转发的对（`TRHcc.begun_decides`）。这对应 v0.2 尚未完成的 O-RT-3、V-14、RS-P4（部分消息）。

### 为什么是 B

- 不是 D：定义不依赖 HCC-X 的冲突，且得到了 HCC-X 观察之外的结论。
- 不是 C：双向定理、不可修复性和记录充分性都对域内任意执行成立。
- 不是 A：找到的安全差异可以用忠实补全加入 HCC-X，没有发现 HCC-X 补全后仍不能表达的安全差异；而且 SD-TR 目前不处理边界、内容转换和单跳冲突，不能单独作为安全定义。

### 建议的后续路线

1. 以本轮定理作为 v0.2 部分消息条款的验收条件：补全后 `half_wrong` 判 Viol，`half_right` 与四条旧 Gap 判 Safe，且 Safe 仍蕴含 `OK ∧ Settled`。
2. 对边界和转换仍用 HCC-X；SD-TR 不推广到完整的 H1、H2、H3，也不建立一般元理论。
3. 只有出现 HCC-X 忠实补全后仍不能表达的执行差异时，才重新考虑 A。

## 九、限制与 OPEN

- 响应归属是唯一判断的错误类别。边界错误、内容或字段转换错误、请求被改写后转发，都不判断。
- 代理读过别人的响应后生成自己的回答（`EReplace`）算作自己的回答，不判错；是否泄露信息不在本轮范围。
- 源站没有读完请求就作答的执行在域外，抽象机不接受它们，即使归属正确；扩展候选见 [`sd-tr-ii.md`](sd-tr-ii.md) 第四节。
- 重复转发、共享、重试在域外。重复转发时，一条流可以对应多个上游请求，需要重新定义归属。
- `sourced` 对 `RTSys` 的任意代理是否成立，未证明。流可被重置的系统在帧的层次建模，继承 RT-III-A 的限制。
- v0.1 的单跳或转换类冲突会不会出现在 SD-TR 判为 OK 的执行上，对会选错的代理未证明；对正确代理已知没有冲突（`RTAbortObs.abort_consistent`）。
- 与 v0.2 的对照只针对 #872 当前的两跳层。它内部仍使用 v0.1 的单跳接口（`XTwoHF.J21`，SD-II 的 F284、F285），所以“v0.2 与 v0.1 裁决相同”和“v0.2 的 Safe 可靠”不能直接用于整合新版单跳语义之后的判定器，届时需要重新证明。
- 冻结的 21 项历史案例将作为 HCC-X 与 SD-TR 共同的回归基线，本轮没有检查。其中多数是边界类机制，目前的抽象机不判断；把它们解释为“没有合法的事务历史”需要先给抽象机加上边界义务。
- 观察只给出一个时刻的状态。没有证明执行最终会结束。
- 相容执行的裁决没有一般算法。

## 十、验证

所有定理不依赖公理。源码依次为 `theories/TRObs.v`、`TRRow.v`、`TRMach.v`、`TRRun.v`、`TRSettle.v`、`TRSource.v`、`TREx.v`、`TRHcc.v`。提案附带的 Python 有限检查没有收入仓库，它的结论由 `TRRow` 对任意 n 证明。
