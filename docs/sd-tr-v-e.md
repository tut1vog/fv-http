# SD-TR-V-E：核心的必要性、充分性与生效时刻

**状态：TR75–TR84、TR-F01、TR-F02 已完成，已验收。** 用户已裁决：采用 `TRWhen.Sync2` 作为 HTTP Desync 的核心定义，以它进入 SD 2.0 候选阶段，暂不冻结；HCC-X v0.2 保留，v0.3 暂不启动。`TRSync.Sync` 与已有定理都没有修改，下文称它为原 `Sync`。

**证明范围的限定**（用户评审）：七类失步事实与核心的覆盖关系已经证明，但只有请求边界与响应归属两类有独立的语义对应，其余五类与核心共用谓词；七类是否穷尽现实的 HTTP Desync 仍是研究假设。因此**不能说 SD 2.0 已有完整的语义充分性证明**。待处理的问题 TR-F03、TR-F04、TR-F05 见第九节。

## 结论

| 问题 | 结果 | 依据 |
| --- | --- | --- |
| 原 `Sync` 的五个分量是否都必要 | **是。** 每个分量都有只违反它、其余四个都成立的历史 | `theories/TRApart.v` |
| 有没有冗余 | **有一处。** `ProtocolState` 的第二项 `Closes` 由第一项推出 | `TRApart.closes_free` |
| 错误发生而尚未交付时能否识别 | **原 `Sync` 不能。** 源站已颠倒次序作答、代理已读到，但还没有写给客户端时，`Sync` 接受 | `TRWhenEx.unseen_yet` |
| 可撤销的内部选择会不会被提前判错 | **原 `Sync` 会。** 选错响应种类但从未写出，或写出前已改正，也被拒绝 | `TRWhenEx.unsent_apart`、`TRWhenEx.better_apart` |
| 同一响应被完整交付两次 | **原 `Sync` 接受** | `TRWhenEx.parts_and_twice` |
| `Sync2` 是否排除第四节列出的七类事实 | **是**，不附条件。其中只有两类是独立的语义对应 | `TRFacts.step_enough` |
| 没有这七类事实的历史是否都被接受 | **是**，附两项关于代理登记的条件 | `TRFacts.step_needed` |
| 已有结果是否受影响 | 自产表示域上两者判定相同；首轮域上只差“不重复交付”一项 | `TRWhenMake.make_two`、`TRWhenRun.run_two` |

除执行域上的定理外，见证都是构造的历史，不是可达执行；没有一项是对真实软件的结论。全部证明不含公理和未完成的证明。

## 一、正式登记（TR75）

- **HTTP Desync 的核心定义**：$\mathrm{Desync}(E)\iff\neg\exists h,\ \mathrm{Realizes}(E,h)\land\mathrm{Sync2}(h)$。本阶段开始时登记的是原 `Sync`，现已改为 `Sync2`；源码中的 `TRSync.Desync` 仍按原 `Sync` 陈述。它只用于已建立忠实历史对应的执行域；没有这种对应的执行登记为域外或建模缺口。
- **`Integrity` 独立**：表示、字段含义与授权。它不是 Desync 成立的必要条件，也不由核心推出。
- 两者须由同一条实际历史满足时，才得到 `CommunicationIntegrity`。

## 二、允许各项出错的抽象执行域（TR76、TR81、TR82）

原来的两个执行域里，请求边界、响应结束和协议切换由系统构造保证，核心的这几项没有受过检验。这里改用**全部实际历史** `TRJoint.Real`：源站可以多读或乱序作答，代理可以任意使用已读到的响应，连接可以只在一端离开 HTTP。历史与所发生的事按构造逐步对应，因此满足 `Desync` 的适用前提。

| 分量 | 只违反它的历史 | 见证 |
| --- | --- | --- |
| `Boundary` | 源站答完第一个请求后，继续把第二个请求的开头读作第一个的内容 | `TRApart.boundary_alone` |
| `Attribution` | 源站先答第二个请求，代理按请求次序交付 | `TRApart.attribution_alone` |
| `TransactionLink` | 源站先答第二个请求，代理按八位组的真实来源交付 | `TRApart.link_alone` |
| `ProtocolState`，响应种类 | 最终响应被写成 100 | `TRApart.state_alone` |
| `ProtocolState`，协议切换 | 客户端认为连接已切换，源站没有切换；响应种类都正确 | `TRApart.switch_alone` |
| `EndGrounded` | 在响应实际结束之前宣告结束 | `TRApart.end_alone` |

所以原 `Sync` 的**五个分量都不能删去**。这个结论不能直接用于 `Sync2`：例如源站乱序的见证同时违反 `HopLinked`，七个新分量的独立性须重新证明（TR-F05）。冗余只在 `ProtocolState` 内部：实际历史中一个事务的回答只来自一条上游响应（`TRApart.one_source`），响应种类不变时，“最终响应之后不再有别的响应”自动成立。

## 三、各项义务从何时起生效（TR77、TR78、TR79、TR-F01、TR-F02）

原则：**一项义务从相应事实不可撤回的时刻起生效**，不更早，也不更晚。

| 义务 | 不可撤回的时刻 | 原 `Sync` | `Sync2` |
| --- | --- | --- | --- |
| 请求边界 | 源站读下这些八位组 | 一致 | 不变 |
| 响应归属 | 回答写出第一个八位组 | 一致 | 不变 |
| 源站作答的次序 | 代理把它读作某个请求的响应 | **过晚**：等到有回答写出 | 读到即要求，`TRWhen.HopLinked` |
| 响应种类 | 该选择生效时，回答已写出八位组 | **过早**：登记即要求 | `TRWhen.KindTold` |
| 最终响应唯一 | 八位组写出 | **缺少**：不管重复写出 | `TRWhen.OnceGiven` |
| 协议切换 | 一端按切换后的协议行动 | 一致 | 不变 |
| 响应结束 | 宣告结束 | 一致 | 不变 |

**源站乱序作答是一跳上的错误。** `TRWhen.Crossing` 只用这条上游连接上的事实：代理按次序读作请求 A 的响应，实际是源站为 B 生成的。它不提到下游，因此在交付之前就能识别。

- 它不可修复：此后任何事件都不能消除（`TRWhen.crossing_stays`、`TRWhen.desync2_stays`）。
- 无论代理怎样交付都救不回来：谁得到这条响应，`Sync` 就失败（`TRWhen.crossing_catches`）。按次序交付违反归属，按来源交付违反 `TransactionLink`（`TRWhenEx.either_way`）。
- `HopLinked` 与归属合起来推出 `TransactionLink`；反向只对已交付的响应成立（`TRWhen.link_from_hop`、`TRWhen.hop_from_link`）。
- 源站先处理完 B、仍按 A、B 写出的，不是错误：模型不要求处理完成的次序。

**响应种类（TR-F01）。** 登记一个转换只是选择。没有写出的选择可以撤回，不构成通信。`Sync2` 只要求写出时生效的那个选择。凡是告诉过客户端最终响应的，之后不会再告诉别的（`TRWhen.told_closes`）。

**最终响应唯一（TR-F02）。** 同一响应分几次写出，每次是不同的八位组，允许；同一段八位组再次写到同一事务，就是重复交付。`Closes` 与其他分量都不承担这项责任：两次交付同一条完整响应，五个分量都成立。

**两种定义的精确差别**（`TRWhen.sync_two`），对任意实际历史：

$$\mathrm{Sync}\land\mathrm{OnceGiven}\land\mathrm{HopLinked}\iff\mathrm{Sync2}\land\mathrm{PhaseKept}$$

`Sync2` 由七项组成：`Boundary`、`Attribution`、`OnceGiven`、`KindTold`、协议切换、`HopLinked`、`EndGrounded`。

**采用 `Sync2` 的影响：**

| 方面 | 影响 |
| --- | --- |
| 更严 | 交付前就识别源站乱序；拒绝重复交付 |
| 更宽 | 不再拒绝从未写出或写出前已改正的响应种类 |
| 删去 | `Closes`（冗余）；`TransactionLink` 由 `HopLinked` 与归属推出 |
| 保留 | 不可修复（`TRWhen.sync2_prefix`）；替换内容不改变判定（`TRWhen.substitution2`） |
| 自产表示域 | 每条历史的判定都相同，V-D 的结论不变（`TRWhenMake.make_two`） |
| 首轮两跳域 | `Sync2` 等于 `Sync` 加上 `OnceGiven`（`TRWhenRun.run_two`）。这个域的历史只规定谁得到哪条响应，不规定分几次写出，因此 `OnceGiven` 不由执行决定 |

**已裁决：三处修订都采用**，`Closes` 删去，原 `TransactionLink` 的职责由 `HopLinked` 与归属共同承担。

## 四、与独立定义的失步事实对照（TR76、TR84）

`TRFacts.OutOfStep` 直接列出失步是什么，只涉及写出、读到和交付了什么，不引用参考规约：

1. 请求被读得与写出的不同；
2. 某个事务得到了为别的请求生成的八位组；
3. 同一八位组两次写给同一事务；
4. 告诉客户端的响应种类不对；
5. 只有一端切换了协议；
6. 一条响应被读作别的请求的响应；
7. 在没有响应结束的地方宣告结束。

| 方向 | 结果 | 条件 |
| --- | --- | --- |
| 充分 | `Sync2` 接受的历史没有任何一项（`TRFacts.step_enough`） | 无 |
| 必要 | 没有任何一项的历史都被 `Sync2` 接受（`TRFacts.step_needed`） | 除交付外，登记的事实自洽；已开始的回答含有所登记响应的八位组 |
| 首轮两跳域 | 两个方向都成立，条件自动满足（`TRWhenRun.run_facts`） | 无 |

原 `Sync` 的对应结果是 `TRFacts.sync_exactly`：在没有源站乱序和重复交付的历史上，它还要求从未写出的选择也正确。

**第二项条件不能省。** 代理登记了别的事务的响应，却只写出自己的内容：归属不成立，但没有一个八位组是错的（`TRWhenEx.record_only`）。这时被拒绝的是登记，不是通信。

**这组定理的分量。** 七类事实的证明价值不同：

| 失步事实 | 独立评价程度 |
| --- | --- |
| 请求边界错误 | 独立的字节解释，已证明对应（`TRBound.bound_exactly`） |
| 响应归属错误 | 独立的字节来源，已证明对应（`TRFacts.right_bound`，不再要求每个请求一次写完） |
| 重复交付 | 与核心共用 `Repeats` |
| 响应种类错误 | 与核心共用 `Committed`、`SameKind` |
| 协议切换错误 | 与核心共用 `BadSwitch` |
| 上游事务错位 | 与核心共用 `Crossing` |
| 响应结束错误 | 与核心共用 `BadEnd` |

后五类的对照只确认它们都在核心里，仍需独立评价。七类是否穷尽现实的失步，是研究假设，不是定理。

## 五、PH-24 一类情形的裁决（TR80）

本轮只登记，不增加条件。首部与正文的分界不同、整条消息的结束位置相同时：

- 若消息实例、起止位置、下一条消息的位置、所属事务都相同，协议状态也相容，这是**对 HTTP 消息的解释不同**，不是无条件的 Desync。
- 下列任一项成立时**升级为 Desync**：有八位组改归别的消息；任一方认定的结束位置改变；响应的种类、协议状态或关闭判断改变；下一条消息的起点改变。
- 消息内部的结构分界不单独加入核心。PH-24 维持条件性 Desync。

目前的联合历史不登记消息内部的分界，所以这条裁决没有形式化见证。

## 六、v0.2 的派生冲突分类（TR83）

定义在 `theories/TRKinds.v`，只读取 v0.2 的观察，v0.2 的定义、冲突与 Safe 都不变。

| 类 | 含义 | 内容 |
| --- | --- | --- |
| `DesyncConflict` | 已证明存在事务失步 | 关联冲突、响应种类被改变、请求边界、单跳上与内容无关的冲突 |
| `IntegrityConflict` | 已证明内容、字段或表示错误 | 没有任何代理操作能解释的误导、长度冲突、请求转换冲突、其余单跳冲突 |
| `EvidenceGap` | 证据不足 | 上游响应未知；内容或编码不同而没有登记操作；关联已错时的长度冲突；v0.2 自身的未了结 |

一个观察可以同时属于几类。缺口不影响已成立的失步（`TRKinds.classes_free`、`TRKinds.desync_and_gap`）。

**`DesyncConflict` 与 Desync 的关系按执行域分别成立**，不能笼统地说“失步一类恰好等于 Desync”：

| 执行域 | 已证明的结果 | 依据 |
| --- | --- | --- |
| 自产表示域，完整观察 | `DesyncConflict` 与按原 `Sync` 定义的 Desync 等价；该域两种定义判定相同，因此也对应 `Sync2` | `TRKinds.desync_exact`、`TRWhenMake.make_two` |
| 自产表示域，上游记录缺失 | `DesyncConflict` 蕴含 Desync；反向要求响应种类都没有改变 | `TRKinds.desync_dark` |
| 首轮两跳域，按原 `Sync` | `TxConf` 与 Desync 等价 | `TRKinds.first_exact` |
| 首轮两跳域，按 `Sync2` | **尚未证明**：执行对应不规定分几次写出，缺少 `OnceGiven` 的对应 | `TRWhenRun.run_two` |

所以不能说现有判定器对 `Sync2` 的所有失步都精确。

**其余可靠性结论，在自产表示域上，对任意代理：**

| 结论 | 依据 |
| --- | --- |
| `IntegrityConflict` 成立时，这次执行的每条历史都有内容或表示错误 | `TRKinds.integrity_sound` |
| v0.2 的每个 Viol 与 Gap 至少属于一类，Safe 不属于任何一类 | `TRKinds.classes_there` |

有三点与直觉不同：

- **正确的重新编码属于 `EvidenceGap`，不属于 `IntegrityConflict`**（`TRKinds.recoding_open`）。v0.2 判它为 Viol，但观察中没有登记代理做了什么，不能说已证明内容错误。若已知代理只是转发，同样的差别就是错误（`TRKinds.loose_relayed`）。代价是：转发时改坏内容，在没有操作登记时也只列为证据不足。
- **证据不足是真的不能判定**：两个执行观察相同，一个完全正确，一个内容错误（`TRKinds.gap_undecided`）。
- **`FConfA` 不等于 Desync**：回答都在正确的事务上，但最终响应被写成 100，是 Desync 而没有关联冲突（`TRKinds.assoc_not_all`）。

分类的可靠性只在这两个域内证明。请求转换冲突与单跳冲突在域内不会发生，把它们归类只是定义。

## 七、对 v0.2 结论的影响

没有变化。在自产表示域上 `Sync2` 与 `Sync` 判定相同，所以 V-D 关于 v0.2 不漏 Desync、Safe 排除 Desync 的结论也适用于 `Sync2`。首轮域上，这些结论对 `Sync2` 只在没有重复交付时成立。

## 八、进入 SD 2.0 候选阶段（TR84）

**已裁决：以 `Sync2` 进入 SD 2.0 候选阶段，暂不冻结。** 下一轮是 SD-2.0-I“核心语义充分性验证”，目标是设法推翻这个定义、寻找冗余条件并验证独立充分性，不增加条款。

$$\mathrm{Sync2}=\mathrm{Boundary}\land\mathrm{Attribution}\land\mathrm{OnceGiven}\land\mathrm{KindTold}\land\mathrm{NoBadSwitch}\land\mathrm{HopLinked}\land\mathrm{EndGrounded}$$

其中 $\mathrm{NoBadSwitch}$ 指每条连接上都没有 `TRSync.BadSwitch`。

| 条件 | 状态 |
| --- | --- |
| 独立于 HCC-X | 满足：定义不引用 HCC-X 的冲突或裁决 |
| 错误不可修复 | 满足 |
| 各分量必要，无冗余 | 对原 `Sync` 已证；对 `Sync2` 的七个分量**尚未证明**（TR-F05） |
| 对失步事实充分 | 七类的覆盖关系已证；其中五类**仍需独立评价** |
| 只判断通信，不判断登记 | **不满足**：登记出错而通信正确的历史也被拒绝（TR-F04） |
| 在可能违反每一项的可达执行上受过检验 | **不满足**：系统的可达执行上只有归属与响应种类会出错 |

## 九、待处理的问题与限制

**留给下一轮的三个问题：**

- **TR-F03，重复交付的范围。** `OnceGiven` 检查的是来源八位组区间有没有重复。完整响应的重复交付属于 Desync；但代理生成新表示时可能合法地复制部分内容，这种复制是否属于失步尚无依据。反过来，它也不排除次序颠倒或中间缺失。下一轮要区分同一响应实例的重复提交、分段交付、转换中的字节复制与单纯的内容损坏，同时不把内容完整性重新引入核心。
- **TR-F04，登记错误与通信错误没有分离。** `TRWhenEx.record_only` 表明归属可以不成立而没有任何失步事实。`Sync2` 仍继承了 `Judge` 的部分登记自洽义务。下一轮比较按登记判断的 `Judge` 与按实际八位组来源判断的 `Right`；若应改用后者，先列出影响，由用户裁决。
- **TR-F05，七个分量的独立必要性。** 第二节的见证针对原来的五个分量，不能自动继承。每个新分量都要有只违反它的实际历史；找不到时，应证明它由其他条件推出。

**限制：**

- 见证都是构造的历史。没有证明哪个系统会走到这些历史。
- `EndGrounded` 只按读方的语法判断结束有没有依据，不判断内容是否完整交付。
- 一个事务只取用一条上游响应，所以“先交付 100，再交付最终响应”不能表示；`KindTold` 只检验单条响应的种类。纯本地生成的回答同样不能表示。
- 源站颠倒次序写出、代理尚未读到时，还不算 `Crossing`：客户端一方还没有作出解释。
- HF 一般连接执行是否从不违反协议切换这一项，本阶段没有证明；有序执行的情形后来在 [SD-2.0-I](sd2-i.md) 第八节证明。
- 联合历史不登记请求的改写与消息内部的分界。
- 仍只有单代理、HTTP/1.1。没有多连接、边收边转发、缓存、重试、HTTP/2 与 HTTP/3 的执行。

## 十、任务与文件

| 编号 | 结果 | 依据 |
| --- | --- | --- |
| TR75 | 已登记 | 第一节，[`research-goals.md`](research-goals.md) |
| TR76 | 原五个分量都必要；`Closes` 冗余；七类事实的覆盖关系已证 | `theories/TRApart.v`、`theories/TRFacts.v` |
| TR77 | 单跳事务对应错误有独立定义 | `TRWhen.Crossing` |
| TR78 | 交付前可识别，且不可修复 | `TRWhenEx.unseen_yet`、`TRWhen.desync2_stays` |
| TR79 | 生效时刻表 | 第三节 |
| TR80 | 只登记裁决与升级条件 | 第五节 |
| TR81、TR82 | 在边界、结束、协议状态都能出错的历史上评价 | 第二节、第四节 |
| TR83 | 可重叠的三类及可靠性 | `theories/TRKinds.v` |
| TR84 | 已裁决：以 `Sync2` 进入候选阶段，不冻结 | 第八节 |
| TR-F01 | 未写出的种类可撤回，`Sync` 判得过早 | `TRWhenEx.unsent_apart`、`TRWhenEx.better_apart` |
| TR-F02 | 分次写出允许；重复交付没有分量承担 | `TRWhenEx.parts_and_twice` |

其余文件：`theories/TRWhen.v`（`Sync2` 与生效时刻）、`theories/TRWhenMake.v` 与 `theories/TRWhenRun.v`（两个执行域）、`theories/TRWhenEx.v`（两种定义对照的见证）。
