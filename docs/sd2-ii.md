# SD-2.0-II：响应实例、事务生命周期与执行的决定性

**状态：已验收，`Core2` 已采用为 SD 2.0 主候选（第八节）。** 本阶段按 [SD-2.0-I](sd2-i.md) 第十二节的裁决修订核心候选。原有的 `TRWhen.Sync2`、`TRCore.Core` 及其证明不变，新定义为 `TRDown.Core2`。SD 2.0 不冻结。

## 结论

| 问题 | 结果 | 依据 |
| --- | --- | --- |
| 内容重复与重复响应能否区分 | **能。** 同样的八位组写在一条响应内不算失步，作为第二条最终响应提交则是失步 | `TRDownEx.same_octets_two_ways` |
| 先中间响应后最终响应是否接受 | **接受**；把中间响应当作最终响应则拒绝，之后再补一条也不能挽回 | `TRDownEx.hint_kept`、`TRDownEx.interim_as_final`、`TRDownEx.not_mended` |
| 新核心的八个分量有没有冗余 | **一般没有。** 每个分量都有只违反它的历史 | `TRDownEx.eight_lone` |
| 什么时候可以少两个分量 | 每条消息都写明取材于哪条响应时，八位组归属与取材对应由其余分量推出 | `TRDown.named_enough` |
| 同一执行的历史对核心的判定是否一致 | **旧核心在首轮域不一致；新核心在两个域都一致** | `TRDecide.first_open`、`TRDecide.first_determined`、`TRDecide.made_determined` |
| HTTP/2 一个流的多个响应实例能否对接 | **实例身份能，归属来源不能**：第几个实例就是第几次提交，生命周期总是成立；实例不说明它为哪个请求生成 | `TRDownH2.answers_open`、`TRDownH2.stream_lives`、`TRDownH2.src_free` |
| 已有的判定结论是否保留 | 首轮域上 v0.2 的冲突仍恰好是失步；自产表示域上与旧核心只差响应种类；两个小系统上与旧核心相同 | `TRDecide.first_desync2`、`TRDecide.made_old`、`TRDecide.silent_core2` |

见证都是构造的历史，不是对真实软件的结论。

## 一、下游的提交（SD2-12、SD2-13）

原来的联合历史只记录哪些八位组给了哪个请求，不记录它们写在哪一条消息里。这正是分不清“内容重复”与“重复响应”的原因。`TRDown.tale` 在历史的各步之间加入代理对下游的提交：

| 提交 | 含义 |
| --- | --- |
| `Open i last src` | 对请求 `i` 开始一条消息；`last` 表示是最终响应；`src` 是登记的上游响应，可以没有 |
| `Close i` | 这条消息写完 |
| `Abort i` | 放弃这个事务 |
| `Tunnel i` | 该事务离开 HTTP |

**响应实例**由第几次 `Open` 决定，**归属来源**由 `src` 决定，两者分开：两个实例可以取材于同一条上游响应。旧历史由 `TRDown.base` 取回，已有定理都可照用。

## 二、事务的生命周期（SD2-14）

`TRDown.Living` 要求每个事务按下表前进：

| 所处阶段 | 可以发生 |
| --- | --- |
| 等待响应 | 开始中间或最终响应；放弃；离开 HTTP |
| 正在写一条消息 | 写八位组；写完；放弃 |
| 已结束（最终响应写完） | 无 |
| 已放弃 | 无 |
| 已离开 HTTP | 写八位组 |

- 中间响应写完后回到等待响应，不消耗最终响应（`TRDown.interim_free`）。
- 开始一条最终响应后，不能再开始任何消息（`TRDown.one_final`）。
- 结束或放弃之后，既不能再写八位组，也不能再有提交（`TRDown.nothing_after`）。
- 不要求两跳进度相同：上游已结束而下游还在等待，不违反这一项。

## 三、取代 `KindTold`（SD2-15）

`TRDown.Sourced` 只要求：写明来源的消息，取材于自己请求的响应；若它是最终响应，来源也须是最终响应。它不要求两跳逐条相同。

| 上游 | 下游 | 新核心 | 见证 |
| --- | --- | --- | --- |
| 200 | 100、200 | 接受 | `TRDownEx.hint_kept` |
| 100、200 | 200 | 接受 | `TRDownEx.left_out_kept` |
| 100 | 把 100 当作最终响应 | 拒绝，且不可挽回 | `TRDownEx.interim_as_final`、`TRDownEx.not_mended` |
| 200 | 200、200 | 拒绝 | `TRDownEx.life_lone` |
| A 的中间响应 | 归入 B 的事务 | 拒绝 | `TRDownEx.misplaced_refused` |
| 200 | 一条响应内重复三个八位组 | 接受，属于内容损坏 | `TRDownEx.again_kept` |

**一处判定改变。** V-D 把“200 只变成 100”列为失步（`TRSyncEx.status_roles`）。按新核心，若代理把它作为中间响应提交，这个事务只是仍在等待最终响应，不算失步。它若一直没有最终响应，是活性问题，核心不处理。

## 四、新核心（SD2-11、SD2-17）

| 分量 | 要求 | 只违反它的历史 |
| --- | --- | --- |
| `Boundary` | 请求按写出的边界读取 | `TRDownEx.bound_lone` |
| `Delivered` | 写出的八位组来自自己的请求 | `TRDownEx.sent_lone` |
| `TransactionLink` | 自产回答取材于自己请求的响应 | `TRDownEx.link_lone` |
| `Living` | 事务按生命周期前进 | `TRDownEx.life_lone` |
| `Sourced` | 消息的来源属于自己的请求，最终响应来自最终响应 | `TRDownEx.from_lone`、`TRDownEx.interim_as_final` |
| `BadSwitch` 不出现 | 两端对协议切换一致 | `TRDownEx.switch_lone` |
| `HopRight` | 读入的八位组确由对应请求产生 | `TRDownEx.hop_lone` |
| `EndGrounded` | 响应结束有依据 | `TRDownEx.ends_lone` |

**有条件的冗余。** `Delivered` 与 `TransactionLink` 的独立见证都依靠“消息没有写明来源”。若每条消息都写明代理所用的响应（`TRDown.Named`），这两项由 `HopRight` 与 `Sourced` 推出（`TRDown.named_enough`）。要求写明来源就等于重新依赖代理的登记，所以本阶段没有合并。

`Core` 成立、且下游提交满足 `Living` 与 `Sourced` 时，`Core2` 成立（`TRDown.core_core2`）；`Core2` 加上 `OnceGiven` 与 `KindTold` 即得 `Core`（`TRDown.core2_core`）。违反不可修复（`TRDown.core2_stays`，要求写明来源的消息在那条响应读入之后才开始）。

## 五、执行能否决定核心（SD2-18）

`TRDecide.Determined` 指同一执行的任意两条历史对核心的判定相同。成立时，“存在一条合法历史”“所有历史都合法”与“任取一条历史是合法的”三者等价（`TRDecide.determined_one`）。不成立时，存在一条合法历史不能排除不合法的历史（`TRDecide.open_no_answer`），应标记为**执行语义不足**，不得据此给出无条件的安全结论。

| 执行域 | `Sync2`、`Core` | `Core2` |
| --- | --- | --- |
| 首轮两跳域 | 归属正确、且写出过上游八位组的执行都不能决定（`TRDecide.first_open`） | 由执行决定，恰好是归属正确（`TRDecide.first_core2`） |
| 含自产表示的域 | 由执行决定 | 由执行决定，恰好是每个回答都给对了请求（`TRDecide.made_core2`） |
| 两个小系统 | 由执行决定 | 相同（`TRDecide.cut_core2`、`TRDecide.end_core2`） |

首轮域的结论要正确理解。新核心不再问写出了多少八位组，所以缺少这项事实不再影响判定。但下游提交是按执行状态补上的：该域的状态只记录对哪些请求开始了回答，对应关系 `TRDecide.Tells` 据此为每个回答登记恰好一条最终响应。因此 `Living` 在这个域上总是成立，**这不是说该域验证了代理不会重复提交响应**。首轮域的每条旧历史都能这样补全（`TRDecide.first_has`）。

## 六、历史与执行域的回归（SD2-19）

- 首轮域：v0.2 判冲突，当且仅当没有满足 `Core2` 的历史（`TRDecide.first_desync2`）。
- 含自产表示的域：`Core` 等于 `Core2` 加上每次转换的种类相同（`TRDecide.made_old`）。所以差别只在 200 变成中间响应的转换。
- 两个小系统没有下游交付，两种核心相同（`TRDecide.silent_core2`），上一阶段的充要结果照样成立。
- 历史 21 项（V-D 第五节）归为 Desync 的 17 项不变，仍是定义层判断：15 项违反请求边界，PH-42 违反一跳上的对应或归属，PH-40（100 被当作最终响应）违反 `Sourced` 或响应结束。其余 4 项仍视效果而定。

## 七、与 HS644 的对接（SD2-16）

HS644 的 `HSH2Src.Answers` 把一个请求与它所在流上的多个响应实例配对，并把响应种类、消息是否完整、流是否终止分开。`TRDownH2.stream_tale` 把一个流的响应实例读成下游提交：

- 第 `j` 个实例就是第 `j` 次提交；它是否为最终响应只看种类，不看流是否终止（`TRDownH2.answers_open`）。
- 这样得到的提交总满足 `Living`（`TRDownH2.stream_lives`），一个流至多一个最终实例（`TRDownH2.one_final_inst`）。最终响应已开始而流尚未终止时，事务停在“正在写”（`TRDownH2.going_final`）。
- 客户端完整读到的第 `k` 个消息，就是源站在该流上开始的第 `k` 个，种类相同（`TRDownH2.read_open`）。
- 生命周期不依赖登记的来源（`TRDownH2.src_free`）。流上的实例只说明“这是第几条消息”，不说明它为哪个请求生成，所以来源一律记为未登记。HS644 的开放层 P3c 因此仍然开放，**此处不能由 `Sourced` 成立得出归属正确**。

这只对接了响应实例的结构。没有构造含 HTTP/2 一跳的联合历史，也没有在 HTTP/2 上判定 `Core2`。

## 八、裁决

| 编号 | 事项 | 裁决 | 影响 |
| --- | --- | --- | --- |
| SD2-R01 | 是否以 `Core2` 取代 `Core` 作为 SD 2.0 主候选 | **采用**，`Core` 与 `Sync2` 保留作对照 | 历史须登记下游提交；去掉 `OnceGiven` 与 `KindTold`，改用 `Living` 与 `Sourced`；已有执行域的结论见第六节 |
| SD2-R02 | “200 只变成中间响应”是否不再算失步 | **原则上不属于**，事务仍在等待最终响应；错误地结束事务并造成错位则属于 | 与 V-D 的 `TRSyncEx.status_roles` 不同；V-D 的结论仍对原定义成立 |
| SD2-R03 | 是否要求每条消息写明来源，从而省去两个分量 | **不强制**，八项全部保留，`Named` 只用于简化证明 | 要求则重新依赖代理的登记 |

首轮域的决定性依赖对应关系的预设，已改标为执行语义不足（SD2-R05），不作为 QA-F02 的修复；见 [SD-2.0-III](sd2-iii.md)。

## 九、尚未解决

- **提交是代理的提交，不是客户端的解释。** 重复的内容若超出声明的长度，会被客户端读成下一条响应；这要求对下游连接也登记分界，现有历史没有。
- **一个事务只能取用一条上游响应的八位组**，这是 `TRGround` 的限制。所以“100 与 200 都原样转发”不能表示，只能表示省略其中之一，或由代理生成中间响应。
- 生命周期、来源两项出错的历史都是构造的，没有可达执行；没有一个系统允许全部八种错误。
- 八个分量是否穷尽现实中的 HTTP Desync，仍是研究假设。只有单代理与 HTTP/1.1。

## 十、任务与文件

| 编号 | 结果 | 依据 |
| --- | --- | --- |
| SD2-11 | `Core` 已登记为候选，本阶段修订为 `Core2` | 第四节 |
| SD2-12 | 重复提交按响应实例定义；SD2-F01 已在上一阶段修正 | 第一节 |
| SD2-13 | 下游提交边界 | `theories/TRDown.v` |
| SD2-14 | 事务生命周期 | `theories/TRDown.v` |
| SD2-15 | 取代 `KindTold` | `theories/TRDown.v`、`theories/TRDownEx.v` |
| SD2-16 | 实例身份已对接，归属来源仍开放 | `theories/TRDownH2.v`、第七节 |
| SD2-17 | 八个分量各自必要 | `theories/TRDownEx.v` |
| SD2-18 | 两个域上由执行决定 | `theories/TRDecide.v` |
| SD2-19 | 两个域、两个小系统与历史归类已复核 | `theories/TRDecide.v`、第六节 |
| SD2-20 | 本文 | 第四、五、八、九节 |
