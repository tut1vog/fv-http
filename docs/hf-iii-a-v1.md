# HTTP 协议形式化 HF-III-A（HF91–HF100）：HTTP/1.1 消息与双向执行基础

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，覆盖 RFC 9112 的消息分帧，以及一次交换中两个方向的字节执行。

定义以协议关系为核心，读取算法只用来证明关系可以实现。已有的 `Spec`、`Response`、`Exec`、`H1Ser`、`RSer` 与 `Server` 都直接复用，没有改动，也没有建立第二套消息语义。

新增七个 Rocq 文件，共 119 条结论。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientRead HFConditional HFContext HFDuplex HFDuplexEx HFExact HFExchange HFField HFGenerate HFLookup HFMedia HFMessage HFMethod HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFProcessing HFProxy HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFServerRead HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 1647 -->共 1647 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFOctets.v` | HF91、HF93、HF95、HF97、HF98 | 一条消息占用哪些字节；正文长度的分帧决策 |
| `theories/HFWaits.v` | HF95、HF96 | chunked 正文何时不必再等 |
| `theories/HFServerRead.v` | HF92–HF94、HF96、HF97 | 服务器对输入的判断，以及之后的连接 |
| `theories/HFClientRead.v` | HF92–HF94、HF96、HF98 | 客户端对输入的判断、之后的连接、向上报告什么 |
| `theories/HFAssoc.v` | HF99 | 响应属于哪个请求 |
| `theories/HFDuplex.v` | HF96、HF100 | 双向单次交换 `Trip` 与可实现性 |
| `theories/HFDuplexEx.v` | HF91–HF100、HF-R1 | 具体字节上的回归用例 |

## 0. 六个问题的答案

| 问题 | 答案 | 位置 |
| --- | --- | --- |
| 1. 输入的哪些字节构成当前消息？ | 输入的一个非空前缀。这段字节单独就是这条消息，后面跟什么都不影响读取。唯一的例外是以连接关闭定界的响应，它占用全部输入 | `req_octets`、`rsp_octets`、`rsp_octets_or_close` |
| 2. 接收方何时可以接受、拒绝或等待？ | 服务器是 `ServerSays`，客户端是 `ClientSays`。严格文法下完整的请求不能等待，也不能当作不完整；连接结束后不能等待 | `strict_settled`、`no_wait`、`complete_read`、`client_no_wait` |
| 3. 读完后消费了哪些字节？ | 恰好是第 1 问的前缀。任何两个接收方在同一位置切开，消息内容除连续空格外相同；真前缀不会被当作完整消息 | `server_reads`、`client_reads`、`req_one_cut`、`req_not_early`、`rsp_not_early` |
| 4. 剩余输入怎样交给后续执行？ | `ServerThen` 与 `ClientThen` 给出下一步：从剩余输入读下一条、先读完被拒绝的消息、停止、交给隧道或新协议，或者连接仍开着但已不知道边界 | `next_suffix`、`client_next_suffix`、`drain_ends` |
| 5. 响应属于哪个请求？ | 第一个还没有收到最终响应的请求。编号可以由之前的最终响应个数算出；没有未完成的请求时，任何字节都不是响应 | `owner_spec`、`no_owner` |
| 6. 出错时允许或要求什么动作？ | 见第 4 节 | `only_400`、`faulty_closes`、`suspect_closes`、`client_faulty`、`incomplete_stops` |

关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 1. 盘点与统一入口（HF91）

| 内容 | 已有定义 | 本阶段的处理 |
| --- | --- | --- |
| 请求的读取 | `Spec.Req`、`Head`、`Fields`、`Body`、`Chunked` | 直接使用；`ReqOctets` 说明它占用的字节 |
| 响应的读取 | `Response.Resp`、`RHead`、`RBody` | 直接使用；`RspOctets` 与 `ByClose` |
| 请求的接受、拒绝、等待 | `Spec.Allowed` | 没有改动；`Refusal` 与 `MayWait` 在它之上补四处 RFC 要求（第 4 节） |
| 响应的接受、拒绝、等待 | `Response.RAllowed` | 没有改动；增加连接异常结束的情形，`client_allowed` 证明两者一致 |
| 参考读取算法 | `Exec.spec`、`spec_resp` | 用作可实现性证据：`server_says_ok`、`client_says_ok` |
| 参考生成算法 | `H1Ser.ser`、`RSer.rser` | 用作见证；交换允许严格文法下的任何写法，不限于它们的输出 |
| 临时响应与最终响应 | `Response.Exchange` | 是一个未完成请求时的 `Answers`（`answers_exchange`、`exchange_answers`） |
| 一次完整往返 | `HFReceive.DirectVia` | 都是 `Trip`（`direct_trip`） |

统一入口有四个：

- 服务器方向：`ServerSays` 与 `ServerThen`；
- 客户端方向：`ClientSays`、`ClientThen` 与 `ClientTells`；
- 关联：`Answers`；
- 一次交换：`Trip`。

连接方向的状态是 `ending`：仍打开（`EOpen`）、正常关闭（`EFin`）、异常（`ELost`）。异常包括传输错误、TLS 没有收到关闭警报，以及接收方放弃等待。

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- `Trip` 中客户端写出的是请求在严格文法下的某种写法，服务器写出的是响应在严格文法下的某种写法（`ReqOctets strict`、`Wrote`）。
- 遵守 `Server.server_ok` 的响应序列都是 `Wrote`（`server_wrote`）。
- 参考算法在任何输入上给出的判断都满足 `ServerSays` 的 SHOULD 级与 `ClientSays`（`server_says_ok`、`client_says_ok`）。

### 2.2 充分性：RFC 允许的重要行为是否都能在规约中表达？

| RFC 允许的行为 | 规约中的位置 |
| --- | --- |
| 请求与响应的任何严格写法，不限于一种序列化 | `ReqOctets strict`、`Wrote` |
| 接收方采用各种宽松读法 | `lenient_req`、`rlenient`；各接收方切分相同 |
| 对同一输入以不同状态码拒绝 | `Refusal` |
| 拒绝后关闭，或读完这条消息继续使用连接 | `ST_close`、`ST_passed`、`ST_drain` |
| 正文未到就拒绝 | `Drain`、`half_post_drain` |
| 对不完整的请求先回错误再关闭，或直接关闭 | `SS_incomplete` |
| 连接在任意字节处中断 | `Trip` 的 `t_up` 与 `t_down` 只要求到达的是前缀 |
| 正文以连接关闭定界 | `W_close`、`ByClose` |
| 任意多个临时响应 | `W_interim`、`A_interim` |
| 101 与 CONNECT 的 2xx 之后不再是 HTTP/1.1 | `Switched`、`CSwitched` |

### 2.3 可组合性：本轮义务与已有协议定义能否同时满足？

- 请求的任何部分到达、连接处于任何状态，服务器都有满足全部 SHOULD 的做法；它写出的任何部分到达，客户端都能继续读，直到读完或必须停下（`trip_exists`）。
- 请求完整到达并被接受时，任何合法的响应序列都能原样到达（`trip_completes`）。这说明存在性不只靠错误响应成立。
- HF-I-D 的直接往返都是 `Trip`（`direct_trip`），所以方法、条件、认证与协商的结论可以与字节执行一起使用。

## 3. 分帧与消费（HF92、HF93、HF95、HF97、HF98）

**分帧决策。** `req_kind` 与 `rsp_kind` 按 RFC 9112 §6.3 的次序，由方法、状态码与头部决定正文长度的来源。`req_kind_reads` 与 `rsp_kind_reads` 证明已有的读取关系恰好按这个决策读取。

| 情形 | 请求 | 响应 |
| --- | --- | --- |
| CONNECT 请求；对 CONNECT 的 2xx；101 | 没有正文 | 没有正文，之后不是 HTTP/1.1 |
| HEAD 的响应、1xx、204、304 | — | 没有正文 |
| Transfer-Encoding 的最后一项是 chunked | 由编码自身结束 | 由编码自身结束 |
| 有 Transfer-Encoding，最后一项不是 chunked | 无法确定，400 并关闭 | 到连接关闭 |
| 只有合法的 Content-Length | 所写的字节数 | 所写的字节数 |
| 两者都没有 | 没有正文 | 到连接关闭 |

**chunked。** 块、扩展、末块与 trailer 都是前缀的一部分（`chunked_cut`）。具体例子见 `chunked_cut_here`，它的每个真前缀都要等待（`chunked_waits`）。

**响应依赖请求的方法。** 同样的字节，对 GET 是带正文的响应，对 HEAD 则留下多余的数据，而多余的数据不是响应（`head_or_get`）。

## 4. 错误、不完整与连接（HF94、HF96）

**服务器。**

| 情形 | 要求 | 位置 |
| --- | --- | --- |
| Host 缺失、重复或不合法；冒号前有空白；长度无法确定 | 只能回答 400，除非服务器因自己的长度上限没有检查到这一步 | `Only400`、`only_400` |
| 长度无法确定 | 回答后必须关闭 | `faulty_closes` |
| 同时有 Transfer-Encoding 与 Content-Length，或 HTTP/1.0 带 Transfer-Encoding | 不论接受还是拒绝，都必须关闭 | `suspect_closes` |
| 被拒绝的消息分帧正常 | 读完它后可以继续使用连接，也可以关闭 | `ST_passed`、`passed_one`、`passed_read` |
| 头部读不出来 | SHOULD 关闭；不关闭时没有已知的消息边界 | `ST_adrift` |
| 连接结束时请求不完整 | 可以先回 4xx，然后关闭 | `SS_incomplete` |

`Spec.Allowed` 在四处比 RFC 宽松，`Refusal` 与 `MayWait` 补上了它们：

- 必须回答 400 时，它还允许 301、411、417 与 501。
- 必须回答 400 的情形没有包括冒号前有空白的请求。
- 请求已经完整时，它还允许 408（回归 `allowed_looser`）。
- chunked 正文已经出错或结束时，它还允许等待。例如块长度行 `zz` 带上 CRLF 之后。`RAllowed` 也是如此（回归 `bad_line_no_wait`）。

**客户端。**

| 情形 | 要求 | 位置 |
| --- | --- | --- |
| Content-Length 不合法 | 不能读出响应；必须关闭；用户代理丢弃，代理回 502 | `client_faulty`、`ClientTells` |
| chunked 解码失败 | 记为不完整并关闭 | `CS_broken`、`bad_chunk_incomplete` |
| 连接在响应中间结束 | 记为不完整并关闭 | `CS_short`、`incomplete_stops` |
| 以关闭定界的正文，连接正常关闭 | 是完整的响应，也是连接上的最后一条 | `byclose_stops` |
| 以关闭定界的正文，连接异常结束 | 不完整，不能当作响应 | `byclose_lost`、`three_ends` |

以关闭定界的正文被截断、连接又正常关闭时，客户端无法察觉（`cut_by_close`）。RFC 9112 §6.3 说明了这一点，这是协议本身的限制。除此以外，客户端读到的响应总是服务器所写响应的前若干条，不会多也不会错（`answers_wrote`、`trip_response`）。请求被截断时，服务器读不出任何请求（`trip_cut_request`）。

## 5. 一次交换（HF99、HF100）

`Trip` 记录两条字节流：客户端写出什么、服务器收到哪个前缀、它怎样判断和回答、客户端收到哪个前缀、读出什么，以及两端之后各处于什么位置。

- 请求完整到达时，服务器读出的就是客户端发送的请求，剩下的恰好是它之后的字节（`trip_request`）。
- 交换结束后，遵守 SHOULD 的两端对连接的判断一致：都继续使用、都关闭，或者都切换（`trip_reuse`）。继续使用时，各自从对方下一条消息的开头读起。
- 拒绝请求时，服务器未必知道方法。请求行读得出时，按它的方法回答（`AnswersFor`）；读不出时没有约束，客户端可能因此把错误响应的正文读成多余的数据。

## 6. HF-R1：Host 不合法的请求

IV-VI-A 发现，Host 的值是 `a%zz` 的请求，nginx 的实现语义接受，而 `Spec.Req` 对任何接收策略都读不出。复核结果是 **HF 的定义在此处一致，不需要修改**：

- RFC 9110 §7.2 的 Host 取 uri-host 的文法，`%` 之后必须是两个十六进制数字，所以 `a%zz` 不合法。
- RFC 9112 §3.2 要求服务器对 Host 不合法的请求回答 400。
- `hf_r1` 证明：以这个请求开头的任何输入，服务器都不能接受，也不能等待；它回答 400，或者因自己的长度上限回答 413、414、431。
- 这条消息的分帧正常，所以 400 之后可以继续使用连接（`bad_host_goes_on`）。

因此，IV 所见的差异是实现语义比 RFC 宽松，不是 `Req` 遗漏了合法行为。真实 C 程序的行为不在 HF 的结论之内。

## 7. 解释决定

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q53 | RFC 要求回答 400 时，同时成立的其他理由（411、417、501、301）能否使用 | 不能，400 是 MUST。服务器因长度上限而没有检查请求时例外 |
| HF-Q54 | 头部读不出来时，服务器或客户端不关闭连接，之后的字节是什么 | 记为 `Adrift`：连接开着，但没有已知的消息边界，HF 不认定其后的任何字节是一条消息。对服务器，关闭是 §2.2 的 SHOULD；对客户端，RFC 9112 没有相应的条文 |
| HF-Q55 | 服务器能否不回答就拒绝 | 请求不完整时可以（§8）。请求已完整而必须回答 400 时，不回答不是对输入的合法判断。§9.5 允许随时关闭连接，这表示为响应方向的截断 |
| HF-Q56 | 带 `close` 的响应怎样影响客户端 | 读完最终响应后停止（`client_after`、`conn_ok`） |

## 8. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9112 的编号。该文件是 S0 基线，由脚本生成，本轮没有改动它的状态栏。

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 1–4、9、14、36–38、42、43、45 | 覆盖 | `Spec`、`Response` 的读取关系；`req_octets`、`rsp_octets` | — |
| 5、6 | 覆盖：请求写成严格文法，之后的字节不属于它 | `ReqOctets strict`、`trip_request` | — |
| 7 | 覆盖 | `Refusal` 的 SHOULD 级 | — |
| 10 | 覆盖 | `ST_adrift`、`ST_close` | — |
| 15–17 | 覆盖：上限由服务器决定 | `limit` | — |
| 18、19 | 覆盖 | `Refusal`、`Spec.BadRequestLine` | — |
| 23、40 | 覆盖 | `Only400`、`only_400`、`hf_r1` | — |
| 41 | 部分：代理必须接受并去掉空白 | `rfloor`、`complete_read` | HF-III-F：转发 |
| 44、66 | 覆盖判断与应答的种类 | `ClientTells` 的 `BadGateway` | HF-III-F：502 接入代理的完整往返 |
| 46、76–80 | 覆盖 | `Chunked`、`chunked_cut`、`HFWaits` | 增量解码归 HF-III-B |
| 47–49、52、53、55、56、60、69、71–73 | 沿用已有的发送方定义 | `ser_ok`、`rser_ok`、`one_ok`、`client_ok` | chunked 的生成与流式发送归 HF-III-B |
| 54 | 覆盖 | `Spec.UnknownCoding`、`Refusal` | — |
| 57–59 | 覆盖 | `suspect_closes` | — |
| 61 | 覆盖 | `rsp_kind`、`rsp_kind_reads` | — |
| 63–65、67、68 | 覆盖 | `faulty_closes`、`client_faulty`、`incomplete_stops`、`ended_settled` | — |
| 70 | 覆盖 | `Spec.LengthRequired`、`Refusal` | — |
| 74、75、95 | 覆盖 | `no_owner`、`Unowned`、`unowned_should` | — |
| 81–83 | HF-II-B 已覆盖 trailer 的使用 | `HFTrailer.TrailerUse` | — |
| 92、93 | 覆盖 | `SS_incomplete`、`CIncomplete` | — |
| 94 | 覆盖读取方；多请求的发送归后续 | `Answers`、`owner_spec` | HF-III-D |
| 100、101 | 覆盖单次交换之后 | `ServerThen`、`ClientThen` | HF-III-C：多次交换 |
| 116–119 | 覆盖单次交换之后 | `SA_serve`、`client_after`、`trip_reuse` | HF-III-C |
| 96–99、102–115、120 及以后 | 未覆盖 | — | HF-III-C 至 HF-III-G |

没有 RFC 2119 关键词的规则也已写出：§8 与 §9.8 关于正常关闭与异常关闭的区别（`ending`），以及 §6.3 决定长度的次序（`rsp_kind`）。

已核对 RFC 9112 的勘误（[RFC Editor](https://www.rfc-editor.org/errata/rfc9112)）：

| 勘误 | 状态 | 影响 |
| --- | --- | --- |
| EID 7744 | Verified，编辑性 | obs-text 的引用位置，不影响定义 |
| EID 8284 | Verified，编辑性 | 源服务器以 absolute-form 的目标优先于 Host，与 `Spec.effective_authority` 一致 |
| EID 7633 | Rejected | 建议允许 chunk 行以单个 LF 结束，被否决；与 `Chunked` 要求 CRLF 一致 |
| EID 7214 | Rejected | 十六进制数字的大小写，不影响定义 |

## 9. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | 没有修改任何已有定义，只新增七个文件。`scripts/hf-imports.py` 的 RFC 层清单增加 `RRole`（响应接收方角色的可靠性定理，只依赖 `Response`） |
| 依赖影响 | HS、SD-II 与 IV 引用的模块都没有变化 |
| 适用范围 | 不变 |
| 回归结果 | 已有定理的陈述没有变化；HF 的全部文件重新编译，`scripts/check-hf.sh` 通过 |

`Allowed` 与 `RAllowed` 的四处宽松之处没有直接改动，因为 HS 与 IV 都引用它们。需要更严格的义务时，引用 `ServerSays` 与 `ClientSays`。是否把补充并回 `Allowed`，留给评审决定。

## 10. HS 的部分恢复条件

依据是 HS-IV-C3-C 登记的依赖 HS-D1 至 HS-D6。

| 依赖 | 本阶段之后 | HS 可以引用的定义 | 仍缺 |
| --- | --- | --- | --- |
| HS-D5 带响应字节的执行语义 | 单次交换与多个未完成请求的客户端读取，已经具备 | `Trip`、`ServerActs`、`Answers`、`RspOctets` | 服务器连续处理多个请求：HF-III-C、HF-III-D |
| HS-D6 请求写方类的对应 | HF 一侧的写方已经具备：严格文法下的任何写法 | `ReqOctets strict`、`Wrote` | 与 `SpecSends`、`qw_ok_ctl` 的对应由 HS 证明 |
| HS-D3 §9.3 的正式语义 | 一次交换之后的义务已经具备 | `ServerThen`、`ClientThen`、`client_after`、`trip_reuse` | 整个连接的生命周期：HF-III-C |
| HS-D4 响应决策语义 | 方法、状态码、条件与目标已由 HF-I、HF-II 给出，现在可以经 `direct_trip` 与字节执行一起使用 | `DirectVia`、`direct_trip` | — |
| HS-D1、HS-D2 Expect | 没有变化 | — | 发送时序：HF-III-E |

HS 现在可以恢复的部分：

- 用带响应字节的执行代替抽象的响应事件，解除 `npi_response_blind` 指出的盲区，范围限于一次交换。
- 每条消息的起止位置是所占字节的长度，因此可以在字节上计算 SD-II-D 的 `H1Integrity` 所用的区间与归属。
- 区分合法终止与语义不一致（HS-O22）：正常关闭、异常结束、拒绝后关闭与切换协议都有各自的情形。

尚不能恢复的部分：涉及多次交换、流水线、早期响应与代理转发的结论。

## 11. 已知限制

- 输入是已到达的字节，没有描述分批到达时的中间状态与流式交付正文；归 HF-III-B。
- 服务器在读完请求之前作出最终响应，以及 100 (Continue) 的时序，不在 `Trip` 中；归 HF-III-E。拒绝可以发生在正文到达之前。
- `Trip` 是一次交换。`y` 与 `z` 是两个方向上之后的字节，没有规定它们的内容。
- `direct_trip` 在 MUST 级陈述；`Sees` 与 `client_ok` 没有要求交换之后按 SHOULD 处理连接。
- `Trip` 不重复客户端与应用的语义义务，那些由 `ClientReq`、`Exchange` 等规定，经 `direct_trip` 组合。
- `SRead` 按最宽松的请求读法定义，某个实现可以更严格。
- 等待的条件覆盖头部与 chunked 正文中已知的情形；没有证明凡是允许等待的输入都还能成为合法消息。
