# IV-X-E1：完整两跳的转发一致性（IV891–IV920）

> **状态：已验收，结果 A（用户 2026-12-28 裁决）。** 评审整改 IV-F209–IV-F213 已并入正文，见[整改记录](#fixes)。

> 上一阶段只处理 HAProxy 到 nginx 的一跳。本阶段处理的通信路径是：nginx 提供最终响应，HAProxy 转发请求并回传响应。从同一次执行取出三样东西：客户端到 HAProxy 的观察、HAProxy 到 nginx 的观察、HAProxy 自己的转发记录，然后交给冻结的 HCC-X v0.1 两跳定义（`XTwo`）判定。

- **域内任意执行的任意时刻，整链都不是 `TViol`**（`HccTwoSafe.two_never_viol`），请求个数没有限制。
- **已完成的状态是 `TSafe`**（`HccTwoSafe.two_safe`），反过来也成立：域内的状态是 `TSafe`，当且仅当它已完成；否则是 `TGap`（`HccTwoSafe.two_safe_iff`、`HccTwoSafe.two_hop_verdicts`）。
- **转发记录来自执行步骤**，不是按内容或按判定需要选出的（`HccTwoSafe.proxy_evidence`）。
- **判定能够识别归属错误。** 两个请求与两个响应的内容完全相同时，只把 HAProxy 的转发记录对调，两跳各自仍是 `Safe`，整链就变成 `TViol`（`HccTwoWit.reuse_two`）。
- 没有新增编号前提。HCC v1、HCC-X v0.1、HF、HS 与 SD-II 的定义没有改动。IV-O417 已拆分，第一跳所需的部分关闭，见 [IV896](#iv892)。

新文件在 `implementations/lifecycle/`：`HccTwoLook.v`（第一跳，只关于列表），`HapTaken.v`（HAProxy 读取客户端请求的位置），`HapReason.v`（回传响应的原因短语来自读到的响应），`HccClient.v`（客户端的接收与解析），`HccTwoSeen.v`（两跳观察与转发记录的构造），`HccTwoFirst.v`（第一跳的定理），`HccTwoSafe.v`（主定理），`HccTwoWit.v`（见证）。

## 验收问题

1. **消除了哪些尚未证明的假设？** 上一阶段的结论止于一跳，“完整两跳”是列出的限制。现在第一跳的读取、写出与边界，以及两跳之间的请求对应和响应对应，都由执行推出。
2. **哪些新定理可以直接引用？** 见 [IV910](#iv901) 与 [IV919](#iv919)。
3. **到真实程序还剩哪些可信前提？** 与 IV-X-D3-B2-C 相同，另加[客户端的假设](#client)与[执行域限制](#local)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 有三条，都限于本文的函数模型与执行域：

- **端到端的响应与请求对应**（RFC 9112 §9.2）：HAProxy 写给客户端的每个响应，都由 nginx 的一个响应转来，而 nginx 的那个响应所回答的消息，正是由这个客户端请求生成的。
- **两条连接上的消息边界**（RFC 9112 §6）：每一跳的读方已完成的消息，都恰好占据写方同编号消息的字节。
- **转发保持含义**（RFC 9110 §7.6）：转发前后的方法、目标、正文与保留的字段一致，响应方向的状态码、正文与保留的字段也一致。

<a id="iv891"></a>
## IV891：两跳定义需要哪些证据

| `XTwo` 的部分 | 需要的记录 | 取自 |
| --- | --- | --- |
| `ta` | 第一跳的写出、读取、响应写出、响应读取 | 客户端与 HAProxy |
| `tb` | 第二跳的观察 | IV-X-D3-B2-C 的 `HccXSeen.seen`，不变 |
| `fq` | 客户端请求 `kA` 转发为消息 `kB` | HAProxy 生成每条消息的步骤 |
| `fr` | 写给客户端的每个响应来自 nginx 的哪个响应 | HAProxy 写出每个响应的步骤 |
| `fqc`、`frc` | 两份记录是否完整 | 都声明完整；完整性由 `forwards`、`relays` 的构造得到 |
| `fx`、`fd` | HAProxy 代为回答 `Expect`；丢弃的响应 | 都为空：这个配置中 HAProxy 原样转发 `Expect`，也没有丢弃任何响应 |

<a id="iv892"></a>
## IV892–IV900：第一跳

| 任务 | 做法或结论 | 定义或定理 |
| --- | --- | --- |
| 892 客户端写出 | 沿用任意发送策略。请求按已写出的字节列出：没有写完的请求只列到已写出的位置，不给出内容 | `HccTwoSeen.c_places`、`HccTwoSeen.Views1` |
| 893 HAProxy 读取 | 每个请求的起点与终点由 HAProxy 自己的计数得到：收到的字节数减去缓冲区中剩余的字节数。不查看客户端打算写什么 | `HapTaken.taken`、`HapTaken.taking` |
| 894 HAProxy 写出 | 响应的编号与边界来自写出事件，内容来自它读到的响应与它写出的文本 | `HapReason.written_as` |
| 895 客户端读取 | 客户端有自己的状态：已收到的字节与已读出的响应。它按 RFC 9112、依自己的请求顺序逐个读取 | `HccClient.creads` |
| 896 IV-O417 | 见下 | `HccClient.client_matches` |
| 897 内容存在 | 域内每个状态都有符合条件的内容 | `HccTwoFirst.first_views` |
| 898 良构、无冲突 | 任意时刻都成立 | `HccTwoFirst.first_quiet`、`HccTwoFirst.first_never_viol` |
| 899 已完成则 `Safe` | 客户端开始写的请求都已读完，并且每个都有最终响应在客户端自己的记录中 | `HccTwoFirst.first_safe` |
| 900 冻结 | 前提是 `HccTwoFirst.Env2` | 见 [IV919](#iv919) |

**IV896，IV-O417 处理到哪里。** “HAProxy 写出”“客户端收到”“客户端读出”现在是三个不同的步骤。IV-O417 因此拆成三项：

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| IV-O417a | 第一跳所需的独立响应接收、解析与归属证明 | **关闭** |
| IV-O417b | 客户端的关闭、`101` 与隧道、未完成响应的解析进度、读到响应之后的行为，以及具体客户端程序与模型的对应 | 开放 |
| IV-O417c | 客户端的发送决定与它实际收到、读出的内容之间的因果约束 | 开放 |

- **IV-O417b 中的部分响应。** 客户端可以只收到一个响应的部分字节，模型记录这些字节；没有记录的是它对这个未完成响应已经解析到哪里。
- **IV-O417c 的原因。** 发送步骤（`TProg`）沿用原来的策略，策略读的是 HAProxy 的输出，不是客户端新增的接收状态。所以本阶段不是客户端行为的完整因果精化。安全结论对任意发送策略成立，不受影响。

<a id="client"></a>
**客户端证据的性质（IV-F209）。**

| 项目 | 性质 | 位置 |
| --- | --- | --- |
| 收到的字节是 HAProxy 已写出字节的前缀：有序、无篡改 | 传输环境假设 | `HccTwoSeen.tstep` 的 `TRecv` |
| 按 `Response.Resp` 读取响应，使用当前请求的方法 | 客户端模型假设 | `HccClient.creads` |
| 当前请求的编号等于已读出的最终响应个数，并且那个请求已经开始写 | 客户端模型定义，即 RFC 9112 §9.2 的关联规则 | `HccClient.c_here`、`HccClient.creads` |
| HAProxy 的输出是一列响应文本 | 定理 | `HccTwoFirst.speaks` |
| 客户端读出的边界、编号与内容同 HAProxy 写出的一致 | 定理 | `HccClient.client_matches` |
| 某个具体浏览器或 HTTP 库符合这个模型 | **没有证明** | IV-O417b |

`RProfile` 是解析响应时的宽松度。一次执行中它是固定的，定理对它的任意取值成立。原因是 HAProxy 写出的响应符合最严格的文法，而宽松的读法对严格的文本得到同样的结果。它不表示客户端可以偏离 `Response.Resp`，例如用错误的方法判断有没有正文。

第一跳不需要大幅扩展客户端语义，所以没有在 IV900 提前设关口。

<a id="iv901"></a>
## IV901–IV910：由单一执行提取的代理证据

`HccTwoSeen.forwards` 与 `HccTwoSeen.relays` 只读取 HAProxy 执行中记下的编号，没有选择。

| 任务 | 结论 | 定理 |
| --- | --- | --- |
| 901、903、908 | 每条后端消息都由恰好一个客户端请求生成，HAProxy 已经开始读取那个请求；完整的消息来自已读完的请求；消息的次序与请求的次序相同 | `HccTwoSafe.sent_for`、`HccTwoSafe.proxy_evidence` |
| 902、906 | 写给客户端的每个响应由 nginx 的一个响应转来，内容符合响应的转换条件 | `HccTwoFirst.delivered`、`HccTwoSafe.converted_back` |
| 904 | 那个 nginx 响应所回答的消息，由同一个客户端请求生成 | `HccWhose.whose`，在 `HccTwoSafe.proxy_evidence` 中接入 |
| 905 | 消息与请求符合冻结的转换条件 `XTwo.fwd1` | `HccTwoSafe.converted` |
| 907 | nginx 的一个响应不会转给客户端两次；内容相同的响应仍按编号区分 | `HccTwoSafe.proxy_evidence`、`HccTwoWit.reuse_two` |
| 909 | 见下 | |
| 910 | 以上结论合成一条定理 | `HccTwoSafe.proxy_evidence` |

**IV909，记录有没有直接假设安全结论。** 没有。三项依据：

- 两份记录的定义不依赖 nginx、内容、客户端或任何判定。`scripts/check-iv-life.sh` 用依赖清单检查（`ProxyRecords`）。
- 没有假设“两个列表的第 `i` 项属于同一个请求”。编号由生成消息的那一步记下。
- 记录可以是错的，判定会指出：对调后得到 `TViol`。

<a id="iv911"></a>
## IV911–IV915：整链结论

`HccTwoSeen.seen_two` 把两跳与记录放进 `XTwo.two`，判定用 HCC-X v0.1 在两跳上都取 HTTP/1.1 的实例（`HccTwoSeen.J`）。

**IV913。** `HccTwoSafe.two_never_viol`：在任意时刻，`XTwo` 列出的八类冲突都不出现，包括请求还没有写完、响应已经提前写出、nginx 已经关闭连接的状态。

**IV914。** `HccTwoSafe.Settled2` 要求：

1. 第二跳已完成（IV-X-D3-B2-C 的 `HccXSafe.Settled`）；
2. 客户端开始写的请求个数，等于 HAProxy 生成的消息个数；
3. 对每个编号，客户端自己的记录中都有一个最终响应。

它只有数量与编号，不提边界、内容、归属或判定。HAProxy 已读完每个客户端请求，是由它**推出**的（`HccTwoSafe.rest_done`），不是它的一部分。

**IV915。** `HccTwoSafe.two_safe` 与反方向 `HccTwoSafe.two_only`。与上一阶段一样，域内的 `Settled2` 恰好等价于 `TSafe`：冲突在域内从不出现，剩下的只有完成性。

`HccTwoSafe.rest_reached` 说明第三条能够达到：只要 HAProxy 已经为每个请求写出最终响应，客户端就可以把它们全部读出。这不是活性，没有证明前两条最终会成立。

<a id="iv916"></a>
## IV916–IV918：见证

| 状态 | 任务 | 判定 | 定理 |
| --- | --- | --- | --- |
| nginx 先读完正文再回答 | 916 | `TSafe` | `HccTwoWit.plain_two` |
| 响应提前写出，正文还在客户端 | 918 | `TGap` | `HccTwoWit.early_two` |
| 正文随后到达并全部丢弃 | 918 | `TSafe` | `HccTwoWit.early_two` |
| 同一对连接上的第二个请求也完成 | 916、918 | `TSafe` | `HccTwoWit.early_two`、`HccTwoWit.reuse_two` |
| 两个请求字节相同，两个响应字节也相同 | 917 | `TSafe`，转发记录是 `(0,0)`、`(1,1)` | `HccTwoWit.reuse_two` |
| 上一行的观察，转发记录对调；**不是执行的状态** | 917 | **`TViol`**，两跳各自仍是 `Safe` | `HccTwoWit.reuse_two` |
| 第二跳已是 `Safe`，客户端还没有读取响应 | | `TGap` | `HccTwoWit.unread_gap` |

<a id="contrast"></a>
### 归属信息的独立性（IV-F213）

`HccTwoWit.reuse_two` 比较两份观察。`HccTwoWit.swapped` 只改动请求转发关系 `fq`，其余各项不变。

| 项目 | 执行的记录 | 对调的记录 |
| --- | --- | --- |
| 两跳的观察、请求内容、响应内容 | 相同 | 相同 |
| 响应回传关系 `fr` | 相同 | 相同 |
| 请求转发关系 `fq` | `(0,0)`、`(1,1)` | `(1,0)`、`(0,1)` |
| 第一跳、第二跳 | `Safe`、`Safe` | `Safe`、`Safe` |
| 整链 | `TSafe` | `TViol` |

所以两跳各自 `Safe` 不能推出整链 `TSafe`：即使两条连接上的字节完全相同，仍需要代理内部的转发记录才能判断响应属于谁。

**对调后的记录没有本模型中的执行见证。** 它证明的是判定的区分能力，不能引用为 HAProxy 存在错配执行的证据。

所有见证都是函数模型的执行，没有向真实程序发送任何字节。

<a id="iv919"></a>
## IV919：循环性、忠实性与剩余前提

**循环性。** `Settled2` 与 `Env2` 的依赖中没有 HCC-X、HCC v1，也没有关于列表一致的 `HccXLook` 与 `HccTwoLook`（检查 `TwoSettled`、`TwoDomain`）。客户端的读取步骤不依赖 HAProxy、nginx 或任何判定（`ClientReads`）。HAProxy 的读取位置不依赖 nginx 与观察（`HaproxyTaken`）。8 个新文件的定理都不依赖公理。

**空真。** 域内有状态，内容总是存在（`HccTwoSafe.two_views`），已完成的状态含有一个或两个请求。没有请求时 `TSafe` 也成立，这是平凡的情形。

**前提。** `HccTwoFirst.Env2` 由三部分组成：

| 前提 | 内容 | 直接假设响应来源、归属或安全？ | 去掉后还剩什么 |
| --- | --- | --- | --- |
| `HccXSafe.Env` | 与上一阶段相同 | 否 | |
| 没有上游来源的响应事件不出现（`e2_src`） | **执行域限制**，有语义内容，见[下文](#local) | 否。它只排除 `Local`，不说明转来的响应来自哪个上游响应、属于哪个请求 | 见[下文](#local) |
| 合法请求之后的后续文本块非空（`e2_us`） | 技术条件，使写方的区间非空 | 否 | |

<a id="local"></a>
**执行域限制：HAProxy 自己生成的响应（IV-F211）。** `HccTwoFirst.e2_src` 排除写给客户端而没有上游来源的响应。代理直接拒绝请求、独立生成最终响应、替换上游响应，都没有整链的一般定理。这样的响应出现时：

| 仍然成立 | 没有证明 |
| --- | --- |
| 每条后端消息由哪个客户端请求生成（`HapNums.forwarded`） | 第一跳的 `first_never_viol`、`first_safe` |
| 每个**转来的**响应属于哪个客户端请求（`HccWhose.whose`） | `proxy_evidence` 作为一个整体的陈述 |
| 第二跳的 `HccXSafe.never_viol`、`HccXSafe.safe_iff` | 整链的 `two_never_viol`、`two_safe`、`two_safe_iff` |
| HAProxy 读取请求的位置（`HapTaken.taken_at`、`HapTaken.taking_at`） | |

左列的定理本来就不以 `e2_src` 为前提，它们各自的其他前提不变。右列是没有证明，不是已知不成立。

其余前提来自执行模型：IV-O411 至 IV-O414、IV-O418、IV-O419 与 IV-O420b。IV-O411 在本阶段多了一个用途：头部还没有到齐时，HAProxy 正在读取的位置不越过这个请求的末尾。

**忠实性还缺什么：**

| 项目 | 说明 |
| --- | --- |
| 函数模型到 C 程序 | 部分步骤由源码阅读得到，没有 C 合同 |
| 客户端 | 是按 RFC 9112 读取的模型，不对应某个具体程序 |
| 第一跳的关闭 | HAProxy 对客户端连接的关闭没有记录，未完成的部分标为进行中 |
| 第一跳的来源 | 该跳观察中的来源标为 `External`；响应的真实来源由 `fr` 给出 |
| 第二跳 | 与 [IV888](iv-x-d3b2c.md#iv888) 相同 |

**证据范围：**

| 结论 | 强度 | 定理 |
| --- | --- | --- |
| 第一跳不是 `Viol`，已完成则 `Safe` | 一般：域内任意执行、任意时刻、任意多个请求、任意发送策略 | `HccTwoFirst.first_never_viol`、`HccTwoFirst.first_safe` |
| 转发记录的性质 | 一般，同上 | `HccTwoSafe.proxy_evidence` |
| 整链不是 `TViol` | 一般，同上 | `HccTwoSafe.two_never_viol` |
| 整链已完成则 `TSafe`，未完成则 `TGap` | 一般，同上 | `HccTwoSafe.two_safe_iff`、`HccTwoSafe.two_hop_verdicts` |
| 三个程序的每次执行都能配上客户端 | 一般 | `HccTwoSeen.run_beside` |
| 表中各状态的判定，对调后的 `TViol` | 具体执行 | `HccTwoWit` |
| 执行最终会完成 | **没有证明** | |

<a id="iv920"></a>
## IV920：裁决

**用户裁决：通过，取结果 A。** IV-X-E1 闭合。下表是提交时的依据。

| 结果 | 是否符合 |
| --- | --- |
| **A 两跳观察及代理关联均由同一次执行推出，已完成执行普遍判整链 `Safe`** | **符合。** 还证明了反方向与任意时刻的 `¬TViol` |
| B 仍需额外的客户端或代理关联合同 | 不符合。客户端只有[已登记的假设](#client)，代理关联没有假设 |
| C 冻结的安全定义无法承接 | 不符合 |
| D 当前模型无法提供必要执行或独立证据 | 不符合 |

引用时使用这个表述：在指定的 HTTP/1.1 函数模型、执行环境与输入范围内，客户端经 HAProxy 到 nginx 的两跳通信，对任意有限请求序列，其按规定提取的 HCC-X v0.1 两跳观察均不发生冲突；所有满足完成条件的状态均为整链安全状态。它不是“HAProxy 与 nginx 不存在请求走私”。

随裁决确定：客户端的两条假设可以接受，须标明各自的性质；`e2_src` 作为执行域限制接受；IV-O417 拆分。下一阶段是 IV-X-FINAL（IV921–IV930），汇总并冻结 IV-X，不再扩大执行域。

<a id="fixes"></a>
## 评审整改

| 编号 | 整改 |
| --- | --- |
| IV-F209 | 分别登记传输前缀、解析模型与请求编号规则，说明 `RProfile` 的含义（[客户端证据](#client)） |
| IV-F210 | IV-O417 拆成 a、b、c，a 关闭（[IV896](#iv892)） |
| IV-F211 | `e2_src` 登记为执行域限制，列出仍成立的定理（[执行域限制](#local)） |
| IV-F212 | 可以收到部分字节，但未完成响应的解析进度没有建模 |
| IV-F213 | `reuse_two` 单列为归属信息独立性的对照，注明对调后的记录没有执行见证（[对照](#contrast)） |

<a id="limits"></a>
## 限制

- [`iv-x-d3b2c.md`](iv-x-d3b2c.md#limits) 中的其他限制保留。“只有一跳”这一条已由本阶段解决。
- 只有 HTTP/1.1 到 HTTP/1.1 的当前配置，请求只有 `Content-Length` 定界或没有正文。分块正文、重试、HAProxy 自己生成的最终响应与其他协议版本不在内。
- 一个客户端连接对一个后端连接，没有连接池。
- 带着未读正文关闭的执行不是已完成的执行，整链停在 `TGap`。IV-X-D3-B2-B 的结果 C 不变。
- 引用 `TSafe` 只得到该观察上的结论，要对执行本身下结论还需要观察忠实于执行。
