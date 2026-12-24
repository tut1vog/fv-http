# IV-VI-B：请求处理与连接生命周期（IV191–IV200）

这一轮比较两份实现语义已经记录的事件：接收、读取、解析、提交、消费与结束。没有给任何一份语义添加事件，没有修改冻结的 1.0 语义、HF、HS 或 SD-II 的定义。

**结论：**

- 在两份语义中，“解析完成”“交给处理程序”“读到正文末尾”“调用返回”是不同的步骤，各有具体运行说明它们确实会分开；
- 只有被接受的请求有结束位置。被拒绝或中断的请求，语义只给出已经收到的字节，没有说哪些字节算被放弃；
- 两份语义都没有“主动放弃字节”的事件，也没有响应与连接关闭的事件。所以 `SFDiscard` 的 `KAbandon` 在这里没有对应物，这是**语义的表达范围**，不是“nginx 与 HAProxy 不丢弃字节”；
- 其余的事件可以对应到 HS 的执行。对被接受的请求，提交区间恰好是客户端写出的那个请求（nginx 以单次调用的合同为条件，HAProxy 另以 `HeadRead` 为条件）。

新文件在 [`implementations/lifecycle/`](../implementations/lifecycle/)。

## 验收问题

1. **消除了哪些尚未证明的假设？** 两条。
   - “实现读取、提交一个请求的过程可以看作 HS 的一次执行”，对 nginx 是定理（`LifeHS.ngx_sim`、`LifeHS.ngx_client`），对 HAProxy 在 `HeadRead` 之下是定理（`LifeHS.hap_client`）；
   - “HAProxy 从缓冲区删除的字节都属于这个请求”：在请求继续或已完成时是定理（`HapLife.owned`、`HapLife.deleted_used`），不再靠阅读。
2. **哪些新定理可以直接引用？** 见 [引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV200](#iv200) 的前提表。没有新增。

**本轮究竟证明了哪一条 HTTP 协议义务？** RFC 9112 §9.3 与 §6.3 在接收方一侧的要求：同一连接上，一个被接受的请求只占用自己的字节，后面的字节原样留给下一个消息。

| 部分 | nginx | HAProxy |
| --- | --- | --- |
| 收到的字节等于请求自己的部分加上后面的字节，次序不变 | 已证（`NgxLife.accept_parts`） | 已证（`HapLife.owned`）；等待时改写过的头部除外，见 IV197 |
| 请求的末尾就是 HTTP 规定的末尾 | 已证，在 `Calls` 之下（`LifeHS.ngx_client`） | 有条件，另需 `HeadRead`（`LifeHS.hap_client`） |

没有证明的义务：响应与请求的次序（§9.3.2）、出错之后必须关闭连接的情形（§6.3、§9.6）。两份语义都没有响应和关闭的事件，无法陈述。

<a id="iv191"></a>
## IV191：事件审计

| 事件 | nginx（`IVNgxCaller.CStep`） | HAProxy（`HapDemux.DStep`） |
| --- | --- | --- |
| 从连接读取 | 有：`LRead`、`HRead`，正文的两种读取 | 有：`DRecv`；`DFwd` 可以同时读取 |
| 头部解析完成 | 有：`SEmpty`，之后 `SPrhOk` 接受头部 | 有：`XHead` |
| 交给处理程序 | 有：`SClose`，即调用 `ngx_http_handler`（`NgxLife.handed`） | 有：`d_sc` 变为真，流已创建 |
| 正文逐段交出 | 只有累计的正文，没有“交给谁” | 有：`XBody`、`XFwd` 追加 `d_data` |
| 请求读完 | 有：结局 `EAcc` | 有：`XDone`，状态 `DBlk` |
| 从缓冲区删除字节 | 有：换缓冲区、清空缓冲区，但不影响流中的位置 | 有：`XLeave` 等按已用长度删除 |
| 协议拒绝 | 有：`ELine`、`EHost`、`EHand`、`EHeader`、`EPrh`、`EBody` | 有：`DRefuse` |
| 其他中断 | 有：`EEarly` 带原因 | 有：`DLimit`、`DCut`、`DOther` |
| 应用处理完请求 | **没有** | **没有** |
| 写出响应 | **没有** | **没有** |
| 实现关闭连接 | **没有**。`rq_keep` 是决定，不是关闭 | **没有** |
| 对端关闭 | 只作为 `EEarly` 的一种原因 | 有：`DEos`、`DReset` |
| 读取字节只为丢弃 | **没有** | **没有** |

<a id="iv192"></a>
## IV192–IV194：接收、读取、消费与剩余

四个量不要混用：

| 量 | nginx | HAProxy |
| --- | --- | --- |
| 已收到 | `got` | `b ++ d_recvd tr` |
| 已看过或用过 | `NgxLife.scan`：`b->pos` 在流中的位置 | `h_used evs`：各阶段取走的字节 |
| 已从缓冲区删除 | 不单独记录 | `HapLife.del` |
| 已消费，即归入一个请求 | 只有 `EAcc` 的位置 | 只有 `DBlk` 时已用的字节 |

- nginx：每一步只在末尾追加已收到的字节，追加时别的都不变（`NgxLife.step_reads`）；位置在已收到的范围之内，从不后退（`NgxLife.scan_in`、`NgxLife.scan_mono`）。清空或移动缓冲区不丢字节；
- HAProxy：已收到的长度等于删除的加上缓冲区里的，在每个时刻都成立（`HapLife.step_deletes`、`HapLife.deleted`）。请求进行中，两次调用之间删除的长度恰好等于各阶段用掉的长度（`HapLife.deleted_used`）。

`scan` 不是消费：在请求被接受之前，看过的字节还没有归入任何请求。

<a id="iv195"></a>
## IV195：解析完成、提交与返回

**nginx。** `ngx_http_handler` 在头部之后、正文之前被调用（`NgxLife.handed_at`）。被接受的请求一定先交给了处理程序（`NgxLife.accepted_handed`），反过来不成立。`LifeWit.handed_not_read` 给出同一个状态的两种未来：正文还在路上，处理程序已经被调用；接下来请求可能读完，也可能中断。

**HAProxy。** 三件事的先后不固定：

| 情形 | 见证 |
| --- | --- |
| 流已创建并收到一部分正文，请求还没有读完 | `LifeWit.stream_before_body` |
| 请求已读完，调用还没有返回；流没有建成，请求以 `DOther` 结束 | `LifeWit.complete_no_stream` |

读完发生在一次调用之内，这一步本身不交出内容，也不创建流（`HapLife.complete_first`）；流只在调用返回时创建（`HapLife.stream_created`）。

所以：

- “解析完成”不能当作“应用已经处理”。两份语义都没有后者的事件；
- 以“提交”作为安全定义的事件时，必须说明取哪一步。本轮的对应取“读到请求末尾”。

<a id="iv196"></a>
## IV196：放弃、尚未处理与关闭

| 结束方式 | 语义说了什么 | 没有说什么 |
| --- | --- | --- |
| nginx 接受 | 结束位置；之后的字节是下一个请求的开头 | |
| nginx 拒绝、中断，或 HTTP/0.9 | 已收到的字节；没有结束位置，也没有下一步（`NgxLife.refused_no_end`） | 剩下的字节是忽略、读掉还是留在套接字里 |
| HAProxy 读完 | 之后只删除已用的字节，新到的都保留（`HapLife.complete_keeps`） | |
| HAProxy 拒绝 | 这次调用一个字节也不删（`HapLife.refuse_keeps`） | 之后怎样处置缓冲区 |
| 对端关闭或连接失败 | 缓冲区、状态与已交出的内容都不变（`HapLife.peer_end_keeps`） | |

**没有进入提交区间的字节，不能归类为主动放弃。** `LifeWit.refused_buffer` 说明为什么：HAProxy 在一次调用中读完头部，又拒绝了正文。头部已经用过，但缓冲区里仍是全部输入，删除数为 0。这时缓冲区既不是“尚未处理的字节”，也不是“被放弃的字节”。要作出归类，需要拒绝之后的事件，语义中没有。

<a id="iv197"></a>
## IV197：归属与守恒

- `NgxLife.accept_parts`：nginx 接受时，已收到的字节是头部段、正文、后续字节依次相接；结束位置是前两段的长度，大于 0；后续字节加上还没有收到的字节，就是下一个请求的输入。适用于全部三种正文；
- `HapLife.owned`：请求进行中或已读完时，已收到的字节是各阶段用掉的字节，后接尚未使用的字节，没有遗漏，没有重复。

HAProxy 一侧的条件：等待更多头部时，标签机会就地改写已收到的前若干字节，长度不变。定理因此说的是一个等长的序列，它从某个位置 `m` 起与原始输入相同。没有改写时就是原始输入（`HapFinal.quiet_exact`），`LifeHS.hap_client` 用的是这种情形。

适用范围不含拒绝与中断的请求，理由见 IV196。

<a id="iv198"></a>
## IV198：MI-4 的表达范围

MI-4 问的是：消息在 `m` 结束，读方却消费到 `c`，并且 `m < c`。

| 问题 | 回答 |
| --- | --- |
| 被接受的请求会不会这样 | 不会。结束位置与下一个请求的起点是同一个量（`NgxLife.accept_parts`、`LifeHS.ngx_client`；HAProxy 是 `HapLife.owned`、`LifeHS.hap_client`）。TD-Σ 的 `TSIV.reads_no_skip` 说的也是这件事 |
| 语义能不能表示“读掉一段字节只为丢弃” | 不能。两份语义都没有这个事件，见 IV191 |
| 能不能由此推出真实程序没有跳读 | **不能** |

登记为 **UNSUPPORTED**：现有语义无法观察，不是性质成立，也不是性质不成立。

如果以后需要这个能力，应单独立项。候选的现实依据是 nginx 丢弃请求正文的函数 `ngx_http_discard_request_body` 与延迟关闭（lingering close），以及 HAProxy 中处理剩余请求正文的路径（如果有）。本轮没有审查这些源码，仓库中也没有它们的合同，所以这里只登记名称，不陈述它们的行为。在有合同之前不向语义添加这个事件。

<a id="iv199"></a>
## IV199：与 `SFDiscard` 的条件性对应

`SFDiscard` 从 HS 的执行中读出一个请求的提交区间、消费与放弃的字节。`LifeHS` 把两个调用者的状态映射为 HS 的状态：

| HS 事件 | nginx | HAProxy | 状态 |
| --- | --- | --- | --- |
| `KRead` | 每次读取 | `DRecv`、`DFwd` | 对应。之前的 `KWrite`、`KDeliver` 属于环境，取为恰好在读取之前发生 |
| `KHead` | `SPrhOk` | 头部阶段结束 | 对应 |
| `KCommit` | 到达 `EAcc` | 到达 `DBlk` | 有条件：HS 要求它的读关系 `R` 也读出同样结束的请求 |
| `KProv`、`KFinal` | 没有 | 没有 | 无法观察 |
| `KAbandon` | 没有 | 没有 | 无法观察 |
| `KAbort`、`KClose` | 没有 | 没有 | 无法观察。对端的关闭不对应它们 |

- `LifeHS.ngx_sim`：nginx 调用者的**每一步**都是 HS 的零步或若干步；`LifeHS.ngx_reach`：所以每个状态在 HS 中可达；
- `LifeHS.hap_reach`：HAProxy 的状态级对应，请求进行中或已读完；
- `LifeHS.ngx_client`、`LifeHS.hap_client`：客户端先写出请求 `q`，再写任意字节；实现接受之后，HS 中恰好有一次提交，区间是 `q` 的字节，并满足 `SFDiscard.ProcOrigin`。HF 的读关系 `RelRfc` 作 `R`，它的条件由 IV-VI-A 与 `ser_roundtrip` 得到，不再是假设。

四处要读准：

1. **`k_skip = 0` 与 `k_open = true` 是映射的结果。** 没有事件映射到 `KAbandon` 与 `KClose`，所以这两个等式只反映语义没有这类事件。不能引用它们说明实现没有丢弃字节或没有关闭连接；
2. **`KAbandon` 需要响应。** HS 只允许在已回答但没有提交的请求上放弃字节。两份语义没有响应事件，所以即使补上丢弃的事件，也还不能对应；
3. **提交的粒度不同。** HS 在提交时一次消费整个请求；两个实现分段读取，HAProxy 还边读边交出正文；
4. **拒绝与中断没有对应的 HS 事件。** 映射停在它们之前的状态。`ngx_client` 与 `hap_client` 只谈被接受的请求。

所以这一轮支持在“被接受的请求”上使用 `ProcOrigin`，不支持用 `SFDiscard` 的放弃区间解释任何实现的运行。

<a id="iv200"></a>
## IV200：审计

### 非空性

| 见证 | 说明 |
| --- | --- |
| `LifeWit.handed_not_read` | nginx：已交给处理程序，正文未读，两种未来都存在 |
| `LifeWit.ngx_committed` | `ngx_client` 的前提同时成立：一个 56 字节的 POST，后接 3 个字节，提交区间是 `[0, 56)` |
| `LifeWit.stream_before_body`、`LifeWit.complete_no_stream`、`LifeWit.refused_buffer` | HAProxy 的三种分离 |
| `LifeWit.hap_committed` | `hap_client` 的前提同时成立 |

都是模型内的运行，没有在真实程序上运行。nginx 的单次调用取函数模型。HAProxy 的头部阶段取参考模型，不是标签机，所以 `hap_committed` 不说明标签机满足 `HeadRead`。

### 剩余前提

| 前提 | 用在哪里 | 状态 |
| --- | --- | --- |
| 无 | `NgxLife` 的全部定理 | 对任意的单次调用关系成立，不需要 `Calls` |
| `IncOk` 与撤销条件；`deleted` 等另需首次调用的标志合法 | `HapLife.owned`、`HapLife.deleted`、`HapLife.deleted_used`；其余定理没有前提 | 标签机上的 `IncOk` 已证（`MachInc.mach_inc_ok`），在另一个 Rocq 构建中 |
| `Calls` | `LifeHS.ngx_client` | 同 IV-VI-A |
| 实现接受时 `R` 也读出同一末尾 | `LifeHS.ngx_sim`、`LifeHS.ngx_reach`、`LifeHS.hap_reach` | 在 `ngx_client` 中已消去；`hap_client` 中由 `HeadRead` 得到 |
| `HeadRead`；没有改写与撤销；没有 Transfer-Encoding | `LifeHS.hap_client` | 开放义务 IV-O190-1，专项暂缓 |
| 语义到 C 程序 | 落到真实程序时 | 没有变化，见 [`iv-final.md`](iv-final.md)、[`iv-hap-final.md`](iv-hap-final.md) |

### 没有覆盖

- 应用何时处理完请求、响应、连接关闭；
- 拒绝或中断之后字节的去向，以及读取只为丢弃的路径（MI-4）；
- 同一连接上的第二个请求；转发出去的请求；
- HAProxy 改写过头部时与 HS 的完整对应。

### 独立性

`scripts/check-iv-life.sh` 检查：没有别的文件加载这一层；`NgxLife` 与 `HapLife` 不加载 HTTP 理论，所以事件的说法不受安全定义影响；这一层没有为调用者另立步骤关系；全部结论没有公理。只有 `LifeHS` 与 `LifeWit` 加载 HS 与 `SFDiscard`。

<a id="cite"></a>
## 引用清单

| 需要 | 引用 |
| --- | --- |
| nginx 接受的请求占哪些字节，下一个请求从哪里开始 | `NgxLife.accept_parts` |
| nginx 的处理程序在正文之前被调用 | `NgxLife.handed_at`、`NgxLife.accepted_handed`、`LifeWit.handed_not_read` |
| nginx 拒绝后没有结束位置 | `NgxLife.refused_no_end` |
| HAProxy 的收到、用掉、删除三者的关系 | `HapLife.owned`、`HapLife.deleted`、`HapLife.deleted_used` |
| HAProxy 拒绝不删除字节 | `HapLife.refuse_keeps`、`LifeWit.refused_buffer` |
| HAProxy 读完、返回、建流的次序 | `HapLife.complete_first`、`HapLife.stream_created`、`HapLife.complete_keeps` |
| 在 HS 中的执行 | `LifeHS.ngx_sim`、`LifeHS.ngx_reach`、`LifeHS.hap_reach` |
| 提交区间就是客户端的请求，`ProcOrigin` 成立 | `LifeHS.ngx_client`；`LifeHS.hap_client`，以 `HeadRead` 为前提 |

给 SD-II 的使用者：可以引用提交区间与 `ProcOrigin`；不能引用 `k_skip = 0` 说明没有放弃字节。

## 下一步

IV-VI-B 到此为止。S1、第三方实现与 IV-O190-1 专项按评审决定暂缓。是否为丢弃正文、响应与关闭建立新的语义，由具体的使用需求决定。
