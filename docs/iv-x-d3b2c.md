# IV-X-D3-B2-C：从具体执行的 Safe 到一般的 Safe（IV861–IV890）

> **状态：已验收，结果 A（用户 2026-12-28 裁决）。** 评审整改 IV-F205–IV-F208 已并入正文，见[整改记录](#fixes)。

> 上一轮只对一次具体执行判定了 `Safe`。本轮在同一个函数模型与同一个执行域内证明一般结论：HAProxy 到 nginx 这一跳上，任何执行的任何时刻都不是 `Viol`；当 nginx 已完成的请求与 HAProxy 的消息数量相等、并且每个消息编号都已取得最终响应时，它就是 `Safe`。请求个数没有限制。

- **`¬HViol` 是无条件的**（在执行域内）：正文还在到达、响应已提前写出、连接已经关闭时都成立（`HccXSafe.never_viol`）。
- **已完成的状态是 `HSafe`**（`HccXSafe.settled_safe`），并且反过来也成立：域内的一个状态是 `Safe`，当且仅当它已完成；否则是 `Gap`（`HccXSafe.safe_iff`、`HccXSafe.two_verdicts`）。
- **“已完成”是指请求数量相等与最终响应编号覆盖**，不含 HCC-X 的任何定义。脚本检查它的依赖中没有 HCC-X、HCC v1 与 SD-II 的模块。
- **不是空真：** 两次执行的九个状态都在域内，四个已完成，五个未完成（`HccXSafeWit.verdicts`）。
- 没有新增编号前提。HCC v1、HCC-X v0.1、HF、HS 与 SD-II 的定义没有改动。

新文件在 `implementations/lifecycle/`：`HccXSeen.v`（观察的构造，从 `HccXRun.v` 移出，内容不变），`HccXLook.v`（只关于列表与 HCC-X 的定理），`NgxSpans.v`（nginx 一侧，每个请求的区间），`HapSpans.v`（HAProxy 一侧，每条消息的内容），`HccXSafe.v`（主定理），`HccPlainRun.v`（先读完正文再回答的执行），`HccXSafeWit.v`（九个状态）。

## 验收问题

1. **消除了哪些尚未证明的假设？** 上一轮的 `Safe` 需要逐个状态计算观察，并手工给出内容。现在内容是否存在、两侧的边界与内容是否一致，都由执行推出；两个请求的数量限制也不再需要。
2. **哪些新定理可以直接引用？** 见 [IV889](#iv889)。
3. **到真实程序还剩哪些可信前提？** 与 IV-X-D3-B2-B 相同，没有新增，见 [IV888](#iv888)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 有两条，都限于 HAProxy 到 nginx 的一条 HTTP/1.1 连接和本文的执行域：

- **消息边界**（RFC 9112 §6）：nginx 接受的第 `k` 个请求，恰好占据 HAProxy 写出的第 `k` 条消息的字节，方法、目标、正文与保留的字段相同。
- **响应与请求的对应**（RFC 9112 §9.2）：HAProxy 读到的第 `m` 个响应就是 nginx 写出的第 `m` 个，编号、状态码、正文与保留的字段相同。

任意多个请求、任意时刻都成立，没有证明活性。

<a id="iv861"></a>
## IV861：上一轮的结论中，哪些部分依赖具体见证

| `HccXRun.run_seen` 中的部分 | 本轮 |
| --- | --- |
| 两侧的事件列表由计算得到（`shows`、`events`） | 由执行的状态直接取得，列表的性质是定理 |
| 内容 `vws` 只适用于一个请求文本与一种响应 | `HccXSafe.views_there`：域内每个状态都有符合条件的内容 |
| 至多两条消息 | 任意多条 |
| 每个状态单独计算判定 | 由 `HccXSafe.two_verdicts` 判定 |
| 已经一般的部分：`HccXSeen.seen`、`HccXSeen.Views`、`HccXSeen.begun_not_safe`、`HccXSeen.ahead_not_safe` | 不变 |

<a id="iv862"></a>
## IV862–IV870：观察的一般构造

`HccXSeen.seen` 是状态的函数。每一项只取自一个程序：

| 任务 | 记录 | 取自 | 所需的事实 |
| --- | --- | --- | --- |
| 863 请求写出 | 第 `k` 条消息占据的区间，是否已全部交给内核 | HAProxy 的消息清单与已写字节数 | 每条消息非空；除最后一条外都完整；最后一条不完整时还有非空的剩余（`HapSpans.texts_now`） |
| 864 请求读取 | 已完成的第 `n` 个请求对象的区间；当前请求已取走的部分 | nginx 的请求对象 | 第 `n` 个对象恰好占据第 `n` 条消息（`NgxSpans.life_place`、`NgxSpans.ip_place`） |
| 865 响应生成 | nginx 的第 `m` 个响应事件 | nginx 的事件清单 | 每个事件都属于已经读到头部的请求（`NgxSpans.answered`） |
| 866 响应取得 | HAProxy 的第 `m` 次读取 | HAProxy 的读取清单 | 它是 nginx 事件清单的前缀（`HccXSafe.matches`） |

**IV862，参数与可计算的部分。** 区间、编号、最终性与关闭状态都是计算结果。`views` 仍是参数，但条件 `HccXSeen.Views` 把它限定为程序状态的内容：消息文本所表示的请求，nginx 请求对象持有的请求，nginx 生成的响应，HAProxy 解析出的响应。本轮证明了这样的 `views` 存在（`HccXSafe.views_there`）。主定理对所有符合条件的 `views` 成立，所以选择不同的 `views` 不会改变判定。

**IV867、IV868，编号的对应。** 请求编号的对应是由字节位置证明的：nginx 的第 `n` 个对象从前 `n` 条消息的末尾开始。响应编号的对应由连接上的文本证明。两者都没有假设“两个列表的第 `i` 项属于同一个请求”。

**IV869，字段与关闭的条件。**

- 响应的 `Connection` 字段两侧都不列，由关闭标志表示。两侧的标志相同是定理：HAProxy 从响应文本读出的标志，就是 nginx 写出它时的标志（`HccXSafe.got_views`）。
- 请求字段的相同需要 `HccView.Dom`：字段名由字母、数字与连字符组成，不含 `Connection`、`Upgrade` 与 `TE`。字段名含下划线时 nginx 会丢弃该字段，不在域内。
- `hclose` 仍固定为 `false`，原因与 [IV854](iv-x-d3b2b.md#iv851) 相同。nginx 自己的关闭只影响未完成的部分。

**IV870，冻结。** 观察构造是 `HccXSeen.seen` 与 `HccXSeen.Views`，前提是 `HccXSafe.Env`，见 [IV888](#iv888)。

<a id="iv871"></a>
## IV871–IV877：两侧一致

| 任务 | 结论 | 定理 |
| --- | --- | --- |
| 871 良构 | 每侧的区间首尾相接，各项记录自洽 | `HccXLook.fits_wf`、`HccXSafe.state_quiet` |
| 872 请求边界 | 已完成的请求对象与同编号的消息占据相同区间；未完成的读取从同编号消息的开头开始，不越过它目前的末尾 | `HccXSafe.life_read`、`HccXSafe.part_read` |
| 873 响应边界 | 读到的第 `m` 个响应与生成的第 `m` 个响应文本相同 | `HccXSafe.matches` |
| 874 请求内容 | 方法、目标、正文与保留的字段相同 | `HccXSafe.req_views` |
| 875 响应内容 | 状态码、正文、保留的字段与关闭标志相同 | `HccXSafe.got_views` |
| 876 归属 | 已完成时，HAProxy 写给客户端的每个响应都属于生成那条消息的客户端请求 | `HccXSafe.settled_whose`，由 `HccWhose.whose` 得到 |
| 877 生命周期 | 每个响应的请求已经读完，或者就是正在读的请求 | `HccXSafe.ev_nos`、`HccXSafe.fits` |

`HccXSafe.fits` 把它们合成一个记录 `HccXLook.Fits`。它只关于列表，由它推出判定的部分不提任何程序。

<a id="iv878"></a>
## IV878：任何时刻都不是 `Viol`

`HccXSafe.never_viol`：对执行 `e` 的任一状态，只要 `Env e` 且内容符合 `Views`，观察就不是 `HViol`。它不要求请求已完成，也不要求没有提前的响应。

**两条主定理对观察构造的要求不同。** `HccXSeen.seen all wc` 有两个参数：`all` 表示是否列出正在写的消息，`wc` 表示是否声明写方的列表完整。

| 定理 | 构造 | 含义 |
| --- | --- | --- |
| `never_viol` | `seen true wc`，`wc` 任意 | 必须列出正在写的消息；是否声明完整都可以 |
| `settled_safe`、`safe_iff`、`two_verdicts` | `seen true true` | 列出正在写的消息，并且声明完整 |

漏列正在写的消息（`all` 为 `false`）不在任何一条的范围内。这些结论也不能推广到其他的观察提取方式。

这一条不是因为观察缺少信息才成立。同一个构造只要记录失实，就会得到 `Viol`：漏列正在写的消息却声明列表完整（`HccXRun.a_short`），只在一侧保留 `Connection`（`HccXRun.b_raw`）。

<a id="iv879"></a>
## IV879：已完成的状态是 `HSafe`

`HccXSafe.Settled` 要求请求数量相等与最终响应编号覆盖：

1. nginx 已完成的请求个数，等于 HAProxy 已生成的消息个数；
2. 对每个消息编号，HAProxy 都读到过一个编号相同的最终响应。

第二条比“响应的个数相等”更强：它要求每个编号都被覆盖。两条都不涉及边界、内容、目标或归属的一致。

其余事实是由它**推出**的（`HccXSafe.settled_means`）：

| 裁决中列出的条件 | 推出的结论 |
| --- | --- |
| 请求正文已全部处理或丢弃 | 每个正文的每个字节都为它的请求取走，并且一个正文只有一种方式 |
| 最终响应已完成 | nginx 写出的响应全部被 HAProxy 读到 |
| 没有未决的正文读取 | nginx 没有正在读的请求 |
| 连接可以复用或正常结束 | 只推出所有消息已完整写出、全部被 nginx 取得，并且没有未完成的读取。**没有证明**这条连接以后一定可以复用，或一定正常结束 |

**请求个数没有限制。** `HSafe` 对空连接也成立，这是平凡的情形。

<a id="iv880"></a>
## IV880：循环与空真

**循环。** `Settled` 与 `Env` 的定义不经过 HCC-X、HCC v1，也不经过关于列表一致的 `HccXLook`。`scripts/check-iv-life.sh` 用依赖清单检查这一点（`SettledStates`、`SettledDomain`）。

需要直接说明的是：由 `safe_iff`，域内的 `Settled` 恰好等价于 HCC-X 的 `Safe`。原因是一致性在域内总是成立，剩下的只有完成性。所以这条定理的内容分成两部分：

- 一致性，没有假设，全部由执行推出，是 `never_viol` 的内容；
- 完成性，由数量相等与编号覆盖推出边界、内容与正文去向上的全部要求。HCC-X 的完成性条件要求每个区间有对应、每个编号有结束状态，`Settled` 没有直接说出这些。

**空真。** 三项检查：

| 可能的空真 | 检查 |
| --- | --- |
| 没有状态满足前提 | 九个状态满足（`HccXSafeWit.states`） |
| 没有内容满足 `Views` | `HccXSafe.views_there` |
| `Settled` 只在没有请求时成立 | 四个已完成状态各有一个或两个请求 |

<a id="iv881"></a>
## IV881–IV886：九个状态

判定由一般定理得到，不再计算观察。

| 状态 | 任务 | 内容 | 已完成 | 判定 |
| --- | --- | --- | --- | --- |
| `q` | 881 | nginx 先为处理器读完正文，再回答 | 是 | **`Safe`** |
| `b` | 882 | 先回答，正文随后到达并全部丢弃 | 是 | **`Safe`** |
| `c` | 883 | 接在 `b` 之后，连接保留 | 是 | **`Safe`** |
| `f` | 883、884 | 同一连接上第二个内容相同的请求也完成 | 是 | **`Safe`** |
| `p` | | `100 Continue` 已回传，正文与响应都没有 | 否 | `Gap` |
| `a`、`d` | 885 | 已回答，客户端还没有发送正文 | 否 | `Gap` |
| `e` | 885 | 正文已由 HAProxy 写出，还没有到 nginx | 否 | `Gap` |
| `g` | 886 | 正文没有读完就关闭 | 否 | `Gap` |

- `a` 到 `g` 来自 `HccEarlyRun.run_all`。`p`、`q` 来自新的执行 `HccPlainRun.run_plain`，两者使用同一组程序、合同与客户端请求。上一轮没有“先读完正文再回答”的执行，IV881 需要它。
- **IV884。** `HccXSafeWit.f_apart`：状态 `f` 中两个请求的字节完全相同，两个最终响应的字节也完全相同，但第一个响应属于第一个请求，第二个属于第二个。
- **IV886。** `g` 当前是 `Gap`，它的后续状态只要仍在域内、内容符合 `Views`，就一直是 `Gap`（`HccXSafeWit.closed_stays_gap`，由上一轮的 `HccXRun.closed_never_safe` 与本轮的 `never_viol` 得到）。`HccXSafeWit.closed_gaps` 给出一个域内的后续状态：nginx 关闭之后客户端才发送正文。没有证明后续状态一定留在域内。

<a id="iv887"></a>
## IV887：请求个数

限制已经解除。`never_viol`、`settled_safe`、`safe_iff` 与 `settled_whose` 对任意有限多个请求成立。具体见证最多有两个请求。

<a id="iv888"></a>
## IV888：执行到观察的忠实性与剩余假设

`HccXSafe.Env` 由两部分组成：

| 前提 | 内容 | 是否提到响应、观察或安全 |
| --- | --- | --- |
| `HccWhose.Scene` | 客户端写出的是合法请求序列的前缀；HAProxy 与 nginx 都没有拒绝当前请求；当前请求还没有建立流、已经完整，或者正文正在到达；头部标志与字段一致（IV-O380）；缓冲区与总长度的上限 | 否 |
| `HccView.Dom` | 客户端请求的字段名与目标的范围 | 否 |

其余前提来自执行模型：IV-X-D3-B2-A 的全部前提，包括 IV-O419 与 IV-O420b，以及 IV-O412 至 IV-O414、IV-O418。它们的来源与作用见 [IV849](iv-x-d3b2b.md#iv849)。

**忠实性还缺什么：**

| 项目 | 说明 |
| --- | --- |
| 函数模型到 C 程序 | 部分步骤由源码阅读得到，没有 C 合同 |
| HAProxy 写出的请求内容 | 按 HF 的严格文法读它自己写出的字节，不是读它的内部结构 |
| 后端连接的关闭 | HAProxy 一侧没有对应事件，所以 `hclose` 为 `false` |
| 响应来源 | 标为 `External`，没有对应到 HF 的执行 |
| 正文的去向 | 观察没有位置记录处理与丢弃之分；它在 `settled_means` 中单独陈述 |

<a id="iv889"></a>
## IV889：证据范围

| 结论 | 强度 | 定理 |
| --- | --- | --- |
| 不是 `Viol` | 一般：域内任意执行、任意时刻、任意多个请求 | `HccXSafe.never_viol` |
| 已完成则 `Safe`，未完成则 `Gap` | 一般，同上 | `HccXSafe.settled_safe`、`HccXSafe.safe_iff`、`HccXSafe.two_verdicts` |
| 已完成状态的性质 | 一般，同上 | `HccXSafe.settled_means` |
| 已完成状态的响应归属 | 一般，到 HAProxy 写给客户端的输出为止 | `HccXSafe.settled_whose` |
| 符合条件的内容存在 | 一般，同上 | `HccXSafe.views_there` |
| nginx 的请求区间等于消息区间 | 一般，任意时刻 | `NgxSpans.life_place`、`NgxSpans.ip_place` |
| 九个状态的判定，内容相同的两个请求 | 具体执行 | `HccXSafeWit.verdicts`、`HccXSafeWit.f_apart` |
| 带着未读正文关闭之后，域内的后续状态都是 `Gap` | 见证所用的配置，任意后续状态 | `HccXSafeWit.closed_stays_gap` |
| 失实的记录得到 `Viol` | 具体执行 | `HccXRun.a_short`、`HccXRun.b_raw` |
| 执行最终会完成 | **没有证明** | |
| 完整两跳的 `Safe` | 本阶段**没有证明**，见 [`iv-x-e1.md`](iv-x-e1.md) | |

<a id="iv890"></a>
## IV890：裁决

**用户裁决：通过，取结果 A。** 下表是提交时的依据。

| 结果 | 是否符合 |
| --- | --- |
| **A 冻结域内已完成的执行普遍满足 `HSafe`，并具有非空见证** | **符合。** 还证明了反方向，以及任意时刻的 `¬HViol`；请求个数没有限制 |
| B 一般结论依赖新增的实现对应合同 | 不符合：没有新增 |
| C HCC-X 的表达或判定要求阻碍一般结论 | 不符合。提前响应后关闭的执行仍停在 `Gap`，它不是已完成的执行，上一轮的 C 不变 |
| D 现有实现模型不足 | 不符合 |

引用时使用这个表述：在指定的 HTTP/1.1 函数模型、执行环境与输入范围内，HAProxy 到 nginx 的单跳通信，对任意有限请求序列，其按规定提取的 HCC-X v0.1 观察均不发生冲突；所有满足完成条件的状态均为安全状态。它不是“HAProxy 与 nginx 不存在请求走私”。

随裁决确定：IV-X-D 闭合；上一轮的结果 C 不变；下一阶段是 IV-X-E1（IV891–IV920），完整两跳的转发一致性。

<a id="fixes"></a>
## 评审整改

| 编号 | 整改 |
| --- | --- |
| IV-F205 | “两个计数”改为“请求数量相等与最终响应编号覆盖” |
| IV-F206 | 列明 `never_viol` 与 `safe_iff` 对观察构造参数的不同要求 |
| IV-F207 | 收紧 `settled_means` 中关于连接的一项 |
| IV-F208 | 新增 `closed_stays_gap`：带着未读正文关闭之后，域内的后续状态都是 `Gap` |

<a id="limits"></a>
## 限制

- [`iv-x-d3b2b.md`](iv-x-d3b2b.md#limits) 中的其他限制保留。“没有一般定理”这一条已由本轮解决。
- 只有 `Content-Length` 定界或没有正文的请求。分块正文、HAProxy 自己生成的最终响应、重试与其他 HTTP 版本不在内。
- 程序拒绝请求之后的状态不在域内，也没有给出判定。
- 引用 `Safe` 只得到该观察上的 `¬F`；要对执行本身下结论，还需要观察忠实于执行等条件（SD-II 的 F210）。
