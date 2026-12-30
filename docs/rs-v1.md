# RS：参考实现 REF 与统一安全定义 HCC-X v0.1 的对应（RS01–RS10）

> 状态：2026-12-28 完成；同日通过评审（有条件），RS-F01–F03 的整改已并入本文，见第十节。

参考实现 REF 的三个封闭系统已经证明符合 HF 规约。本轮问另一件事：同样的执行，冻结的统一安全定义 HCC-X v0.1 怎么判。REF、HF-X 与 HCC-X 的文件都没有改动。

结论分五句：

1. **任何时刻都没有冲突。** HTTP/1.1、HTTP/2、HTTP/3 封闭系统的每条可达执行，无论怎样切分、交错或中断，都不被判为 Viol（`RSTwo.closed_two`、`RSH2.h2_agrees`、`RSH3.h3_agrees`）。HTTP/1.1 的结论同时覆盖两跳与代理的转发关联。
2. **正常完成的执行判为 Safe。** 每个请求都得到应有答复、目标有身份时，HTTP/2 与 HTTP/3 判为 `SafeHF`（`RSH2.h2_fulfils`、`RSH3.h3_fulfils`），HTTP/1.1 两跳判为 `TSafe`（`RSVerdict.closed_safe`）。
3. **已经证明缺少判定所需事实的执行是 Gap**；HTTP/1.1 上缺的是哪一项可以逐条指出（`RSEx.open_causes`）。不满足第 2 条的充分条件，不等于已经证明为 Gap：这样的执行要用精确判据另行判定，见第七节。
4. **有一条正确执行，结论取决于怎样抽取记录。** 源站只收到请求的第一个八位组、连接就断了，它按规约答 400。HCC-X 自带示例的抽取判 Viol，本轮的投影判 Gap（`RSEx.cut_head_apart`）。这条执行保留并提交 SD-II 审查；SD-II 线裁定采用本轮的登记方式，见第六节。
5. `Gap` 不是违反。HCC-X 的定义没有发现需要因为本轮结果而修改的内部矛盾。

## 一、任务编号

本轮使用自己的编号，避免与 REF-X 线扩展 HTTP/3 特性的 REF-X66–X75 混淆。

| 本轮 | 用户原表 | 任务 | 结果 |
| --- | --- | --- | --- |
| RS01 | X66 | 盘点三个封闭系统可提供的通信事实 | 第二节 |
| RS02 | X67 | 统一的请求与响应实例投影 | 第三节 |
| RS03 | X68 | HTTP/1.1 执行与 HF-X 的对应 | 第四节 |
| RS04 | X69 | HTTP/2 流、消息及字节实例对应 | 第四节 |
| RS05 | X70 | HTTP/3 流、消息及字节实例对应 | 第四节 |
| RS06 | X71 | 投影是否保留真实归属 | 第三节 |
| RS07 | X72 | 已完成执行的安全结论 | 第五节 |
| RS08 | X73 | 中断执行无冲突，分类剩余 Gap | 第五节 |
| RS09 | X74 | 无法建立安全结论的原因 | 第六节 |
| RS10 | X75 | 三协议联合裁决及剩余义务 | 第七、八节 |

## 二、可用的通信事实（RS01）

| 协议 | 两端各自的记录 | 归属从哪里来 | 字节依据 |
| --- | --- | --- | --- |
| HTTP/1.1 | 用户与代理的连接、代理与每台源站的连接，共用 `RefClosed.closed_joint` 给出的 HF 机器状态 | 客户端按次序记（`c_got`），服务器按日志记（`s_log`、`vgroups`）；代理的 `w_ups`、`w_org` 说明每条上游连接为谁开、每条响应从哪里来 | `HFConn.JRun` 的八位组前缀关系 |
| HTTP/2 | 每个程序自己看到的消息帧（`seen_of`） | 流号与流内序号 | 帧在连接上的位置（`RSH2.h2_grounded`） |
| HTTP/3 | 每个程序各条流上的事件（`m_lanes`） | 流号与流内序号 | 双方读写的八位组（`RSH3.h3_grounded`） |

HTTP/1.1 的 HF 机器状态由证明给出（存在性），不是从 OCaml 程序里读出的变量。HTTP/2 与 HTTP/3 的记录直接取自 Rocq 程序状态。

## 三、投影，以及它有没有替执行说好话（RS02、RS06）

每一端有一本账（`RSLedger.book`）：每个交换写了或读了哪些消息，每条消息的实例名，以及进行到哪里。`RSLedger.observed` 把两本账并排放成 HCC-X 的观察。

- **没有以 Safe、无 Viol 或等价条件为前提。** 一端的账只用这一端的状态写成；两本账对得上是定理（`RSLedger.Linked` 由封闭系统的已证性质推出），不是准入条件。
- **内容不参与归属。** 两端对同一实例属于哪个交换说法不同时，HCC-X 判为冲突，即使两条响应逐字节相同（`RSEx.crossed`、`RSEx.h1_crossed`）。因此投影不会把调换了的答复掩盖过去。
- **没读完的消息不冒充已知内容。** HTTP/2、HTTP/3 中内容没有结束时，内容与尾部登记为未知（`RSRows.veil`）。HTTP/1.1 中被拒绝或只读了头部的请求，登记为「读到过一条请求，内容一概不知」（`RSH1.blank`、`RSEx.refused_read`）。
- **没有请求来源的答复不冒充请求。** 服务器什么都没有读到就写出的答复（空闲连接上的 408，HF 的 `Idled`）不登记为读到过请求；`RSEx.idle_unread` 用 HF 自己的执行 `HFMultiEx.idle_crosses` 给出对照。REF 的代理与源站都不会产生这种答复，这是定理（`RefClosed.never_idle`），也是 `RSH1.Joined` 的一项，不是约定。本轮的裁决不涉及这类答复。
- **代理对上游响应的处置逐条有依据。** 见第四节末。
- **上游多条连接合成一跳**时，用连接编号作交换编号，合并保持原有对应（`RSHops.gathered_linked`）。

为了去掉 HTTP/1.1 上「内容只在空格数上相同」的余地，本轮补上了一条一般定理：被严格 profile 接受的八位组，任何 profile 读出的请求都与它完全相同（`RSExact.request_exact`），响应同理（`RSExact.response_exact`）。这关闭了 HS-V 登记的 G3 所缺的核心命题，即**请求对象相等**。它没有证明两次读取剩下的字节相等，也没有证明连接状态或后续执行相等；使用它的结论要自行补上这三项。

## 四、执行对应（RS03–RS05）

| 协议 | 定理 | 结论 | 条件 |
| --- | --- | --- | --- |
| HTTP/1.1 每条连接 | `RSRelay.closed_agrees` | 任意时刻良构且无冲突，裁决等价于 `RSH1.Served` | 用户的连接从头开始 |
| HTTP/1.1 两跳 | `RSTwo.closed_two` | 两跳、内容转换、转发关联各类冲突都不出现 | 同上 |
| HTTP/1.1 转换 | `RSConv.asked_on`、`RSConv.answered_on` | 参考代理转发的请求与响应满足冻结的 `XTwo.fwd1` | 请求已被代理读入并转发 |
| HTTP/2 | `RSH2.h2_agrees`、`RSH2.h2_verdict` | 任意时刻无冲突，裁决等价于表中每个交换都走完 | 客户端打开成功 |
| HTTP/3 | `RSH3.h3_agrees`、`RSH3.h3_verdict` | 同上 | 同上 |

`closed_two` 是存在性结论：对每条可达执行，存在一组与它的历史对应的代理状态与源站状态，在这组状态下没有冲突。它没有说任意一组只满足较弱对应关系的历史都得到同一裁决；HTTP/1.1 的这个问题由 [`rs-iii-v1.md`](rs-iii-v1.md) 解决。

代理读过或写过的响应按下表登记（`RSTwo.sources`、`RSTwo.fates`）：

| 情形 | 登记 | 依据 |
| --- | --- | --- |
| 已转发的响应，包括中间响应 | 来源为上游的那一条 | `w_org`，逐条 |
| 代理自己产生的响应 | 来源为代理自己 | `w_org` 没有上游来源，且是代理自产响应之一（`RefRelay.own_answer`） |
| 读到了上游最终响应，但代理的规则不予转发，并改答自己的最终响应 | 已替换 | `RSTwo.replaced_so`：规则确实拒绝它（`RSTwo.declined`），代理确实给了同一请求自己的最终响应，而且它没有被转发到任何地方 |
| 读到了上游响应，但不属于以上任何一种 | 不登记处置 | 命运未知，不能当作已替换 |

证明 REF 执行时给出的机器状态，不把代理不予转发的上游响应记为读到，只记那条连接关闭。所以这类执行目前得到 Gap，不是因为「已替换」而得到 Safe；补上这项事实是 RS15 的内容。

与 HF-X 的关系：HTTP/1.1 的代理执行已有联合历史（`HXRef.joint_history`），它的归属定理 `HXRef.ref_pairs` 与本轮使用的 `w_ups`、`w_org` 是同一份代理账目。本轮没有另建执行语义。HF-X 目前没有 HTTP/2、HTTP/3 的历史，REF 一侧提供的接口是 `RSRows.Tabled`：一张交换表，加上两本各自只含其前段的账。HF-X 将来支持这两个协议时可以直接对接。

## 五、裁决（RS07、RS08）

**完成的执行。** `RSVerdict.closed_safe`：前提是：用户的连接从头开始；用户的每个请求目标身份已知、为 origin-form、Host 没有被列入 Connection；每个请求都收到 2xx 最终响应；代理打开的上游连接不多于请求数。满足这些条件时，两跳观察为 `TSafe`。`RSEx.two_gets_safe` 给出一条具体执行，说明结论不空。2xx 只是目前使用的充分条件：它排除了「源站其实没读到请求就拒绝」的情形。**没有证明 4xx、5xx 执行是 Gap**，也没有证明它们是 Safe。任意状态码的精确条件是 `RSH1.h1_verdict` 与 `RSVerdict.hop_b_verdict`。

HTTP/2 与 HTTP/3 的精确判据 `RSRows.Through` 也接受某些终止状态：请求读完之后，答复一方什么都没有说就中断，双方记录一致，交换同样算走完。所以它不等于「所有应用任务都正常完成」；正常完成对应的是 `h2_fulfils` 与 `h3_fulfils` 的前提。

**没有完成的执行。** 只要任一跳有一个交换没有走完，就是 `TGap`（`RSVerdict.stands_open`；HTTP/2、HTTP/3 为 `RSH2.h2_open`、`RSH3.h3_open`）。HTTP/1.1 上缺的必是下列之一（`RSEx.open_causes`）：

| 原因 | 继续执行能否补上 |
| --- | --- |
| 服务器还没有读到这条请求 | 可能；连接已断则不能 |
| 服务器拒绝了这条消息 | 不能 |
| 目标没有 HCC-X 认可的身份 | 不能 |
| 服务器还没有写出最终响应 | 可能；连接已断则不能 |
| 客户端还没有读到最终响应，也没有关闭 | 可能 |

客户端什么都没有发出时，裁决为 Safe 但没有内容（`RSEx.nothing_asked`）。引用 Safe 时要连同有没有交换一起说。

## 六、无法建立安全结论的正确执行（RS09）

**被拒绝的消息算不算一条读到的请求。** `RefClosedEx.cut_head` 是一条可达执行：代理转发一个 HEAD，源站只读到字母 H，连接就断了，源站答 400。每个程序都符合规约，用户收到的 400 也确实是对自己请求的答复。

| 抽取 | 被拒绝的消息怎样登记 | 裁决 | 定理 |
| --- | --- | --- | --- |
| `XOneH13.h1obs` | 不登记，读记录仍标为完整 | Viol：响应属于一条没有人读过的请求 | `RSEx.refused_viol`、`RSEx.cut_head_apart` |
| `XOneH1Ex.h1b_of` | 不登记，读记录标为不完整 | 客户端读到答复后 Viol：写出时不属于任何交换，读取时属于一个 | `RSEx.refused_bounds_viol` |
| 本轮 `RSH1.h1_seen` | 登记为读到过、内容未知的请求 | Gap | `RSEx.cut_head_apart` |

`refused_viol` 对任何被拒绝并已答复的消息都成立，不限于这一条执行。`refused_bounds_viol` 只对一请求一答复且状态不是 408 的连接陈述，没有对 `cut_head` 本身陈述，不能读作 `h1b_of` 在这条执行上的裁决。HCC-X 的判定函数在三行里是同一个；不同的是「读到的请求」包括什么。前两个抽取是 HCC-X v0.1 随附的示例适配，它们的说明已写明不抽取 `Refused` 项（[`docs/sd-ii-t3a.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/sd-ii-t3a.md)，T3A-7），所以这不是说定义本身判错，而是说**定义没有规定被拒绝的消息该怎样登记，而这个选择会改变裁决**。SD-II 线的裁定（2026-12-28）：按「读到过、内容未知的请求」登记，即本轮的做法。源站开始读取了一条消息并为它作了答复，这个事实必须出现在观察里；省略这条读取却把记录标为完整，是不忠实的投影，由此得到的 Viol 不是通信错误的证据。`cut_head` 判 Gap 是保守而正确的结果，能否永久判定属于 O-RT-3。SD-II 将把登记方式记为 V-14，并继续检查 `h1b_of` 判违反的原因。

**目标没有身份。** `OPTIONS *` 一类请求与 `OPTIONS //x` 在 HTTP/2、HTTP/3 封闭系统上只能得到 Gap（`RSH2.h2_wide_gap`、`RSH3.h3_wide_gap`），与 SD-II 已登记的 O-RT-2 一致，是独立的第二处来源。

## 七、三协议联合裁决（RS10）

| | HTTP/1.1（两跳） | HTTP/2（一跳） | HTTP/3（一跳） |
| --- | --- | --- | --- |
| 任意可达执行 | 非 Ill、非 Viol | 非 Ill、非 Viol | 非 Ill、非 Viol |
| 满足正常完成的充分条件 | Safe（`closed_safe`） | Safe（`h2_fulfils`） | Safe（`h3_fulfils`） |
| 已证明缺少判定所需的完整性事实 | Gap（`stands_open`） | Gap（`h2_open`） | Gap（`h3_open`） |
| 不满足现有 Safe 充分条件的其他执行 | 需要应用精确判据或进一步证明 | 需要应用精确判据 | 需要应用精确判据 |
| 归属依据 | 次序与代理账目 | 流号与连接位置 | 流号与八位组 |
| 被判 Viol 的正确执行 | 在本投影下没有；在示例抽取下有 | 没有 | 没有 |

HTTP/2、HTTP/3 与单条 HTTP/1.1 连接有等价的判据（`h2_verdict`、`h3_verdict`、`h1_verdict`），所以第三行可以逐条判定。HTTP/1.1 两跳目前只有单侧条件：某一跳没有走完则为 Gap，满足 `closed_safe` 则为 Safe，两者之间没有结论。例如没有任何请求的执行不满足「完成」的字面意思，单条连接却判为 Safe（`RSEx.nothing_asked`）。

## 八、限制与剩余义务

- **RS-L1** 结论针对 Rocq 中的 REF 程序与封闭系统，不针对提取后的 OCaml、套接字或 QUIC 协议栈。对端也是 REF 程序，不是任意实现。
- **RS-L2** 观察里的 `FromHF` 是投影写上的标签，不是由 HCC-X 检查出来的。它的依据是 REF 已证的 HF 符合性。
- **RS-L3** REF 的 `ProvedConformance` 带有外部条件：证书已验证、连接确实通向目标源站。这里的安全结论不包括这些条件本身。
- **RS-L4** HTTP/1.1 的 `closed_safe` 只覆盖 2xx 答复与 origin-form 目标。其他执行在每条连接上有精确判据，两跳合在一起没有，因此没有裁决。代理自己作答的请求（例如 403、501）还没有 `TSafe` 的充分条件。 RS-II 已消除这项限制，见 [`rs-ii-v1.md`](rs-ii-v1.md)。
- **RS-L5** HTTP/2、HTTP/3 只有一跳，因为 REF 没有这两个协议的代理。跨版本转换不在内。
- **RS-L6** 裁决不说明执行会不会完成；进展见 REF 自己的定理。
- **RS-O1** 被拒绝消息的登记方式：SD-II 线已裁定（第六节），由 SD-II 登记并与 O-RT-3 一并处理。
- **RS-O2** HF-X 支持 HTTP/2、HTTP/3 之后，把 `RSRows.Tabled` 接到它的历史上。

## 九、文件

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/RSLedger.v` | RS02 | 账本、观察、`Linked` 与裁决的等价条件 |
| `theories/RSRows.v` | RS02、RS04、RS05 | HTTP/2、HTTP/3 共用的交换表 |
| `theories/RSH2.v`、`theories/RSH3.v` | RS04、RS05 | 两个封闭系统的账与裁决 |
| `theories/RSExact.v`、`theories/RSReads.v` | RS03 | 严格读取的唯一性，HTTP/1.1 两端读到的消息完全相同 |
| `theories/RSOrigin.v` | RS03 | 源站程序的第一条答复及其长度 |
| `theories/RSH1.v`、`theories/RSRelay.v` | RS03 | 一条 HTTP/1.1 连接的账，封闭系统的每条连接 |
| `theories/RSConv.v`、`theories/RSHops.v`、`theories/RSTwo.v` | RS03 | 转换、多条连接合成一跳、两跳合在一起 |
| `theories/RSVerdict.v` | RS07、RS08 | HTTP/1.1 两跳何时为 `TSafe`、何时为 `TGap` |
| `theories/RSEx.v` | RS06–RS09 | 具体执行、归属检查、被拒绝的消息、原因分类 |

全部不含公理与未完成证明。

## 十、评审整改

| 编号 | 要求 | 处理 |
| --- | --- | --- |
| RS-F01 | 不能把不满足 Safe 充分条件的执行一概写成 Gap | 第一段结论、第五节与第七节按三种情形改写 |
| RS-F02 | 区分被拒绝的消息与没有请求来源的连接级响应 | `RSH1.taken_line` 分开处理 `Refused` 与 `Idled`；`Idled` 不可达写进 `RSH1.Joined`；对照为 `RSEx.refused_read` 与 `RSEx.idle_unread` |
| RS-F03 | 处置登记要有来源依据 | `RSTwo.fates` 只登记代理规则不予转发的最终响应，依据为 `RSTwo.replaced_so` |
