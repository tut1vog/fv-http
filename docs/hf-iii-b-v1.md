# HTTP 协议形式化 HF-III-B（HF101–HF110）：增量读取与流式传输

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，接在 [`hf-iii-a-v1.md`](hf-iii-a-v1.md) 之后：消息尚未完整时，接收方可以把哪些数据交给应用，发送方可以怎样边生成边发送。

新增六个 Rocq 文件，共 144 条结论。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientRead HFConditional HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLookup HFMedia HFMessage HFMethod HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFProcessing HFProxy HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFServerRead HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 1860 -->共 1860 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFDecode.v` | HF101、HF102 | 部分到达的 chunked 正文；分块写出的 chunked 正文 |
| `theories/HFGiven.v` | HF103–HF106 | 部分到达的请求与响应；分批到达与分批交付 |
| `theories/HFSend.v` | HF107、HF108 | 边生成边发送；提前停止；发送方怎样选择分帧 |
| `theories/HFFlow.v` | HF109、HF110 | 两端之间的关系；与双向交换 `Trip` 的组合 |
| `theories/HFIncr.v` | HF101、HF109、HF110 | 分批读取的接收方，与一次性读取的等价条件，需要保留的状态 |
| `theories/HFFlowEx.v` | HF101–HF110 | 具体字节上的回归用例 |

## 0. 五个问题的答案

### 1. 输入分批到达时，解析器需要保留哪些状态？

保留当前消息已到达的字节就足够，之前的消息不必保留（`feed`、`feed_kept`）。已处理的部分还可以进一步丢弃：

| 已处理到 | 只需保留 | 位置 |
| --- | --- | --- |
| 头部结束 | 请求行、版本与字段（见下面的限定） | `after_head` |
| chunked 正文中若干完整的块之后 | 剩余输入的起点；已用的块可以连同字节一起丢弃 | `past_resume` |
| Content-Length 正文中间 | 还差多少字节 | `count_resume` |

这里说明这些状态足够，没有证明它们最小。`after_head` 是单向的分解性质：一次成功的读取，其正文部分只取决于请求行、版本与字段以及之后的字节。它没有证明反过来，只凭这些信息、丢弃头部原文之后，可以重建全部读取判断（包括拒绝与等待）。

### 2. 哪些判断已经确定，哪些必须等待更多字节？

| 判断 | 之后的字节能否改变它 | 位置 |
| --- | --- | --- |
| 已读出的消息 | 不能，消息与切分位置都不变 | `server_keeps`、`client_keeps` |
| 参考算法的拒绝 | 不能 | `server_early`、`client_early` |
| 任意合法服务器的拒绝 | 有两种例外，见第 5 问 | `refusal_more` |
| 客户端的拒绝，以及单独使用 chunked 时的解码失败 | 不能 | `client_before` |
| 头部是否包含必须回答 400 的错误 | 头部结束时确定 | `header_settles` |
| 严格文法下还不完整、又没有确定错误的输入 | 必须等待，或者在连接结束时判断 | `MayWait`、`RNeedMore` |

### 3. 已经消费的字节与已经交付给上层的内容是什么关系？

两者分开计算。消费的字节恰好是整条消息（`serving_used`），下一条消息从那里开始，提前交付不会移动这个位置。交付的内容是正文的开头（`serving_given`），消息完整时才能确定全部正文。交付之后，消息仍可能被拒绝或不完整，应用必须能够放弃。

### 4. 正常结束、异常结束和主动放弃分别如何处理？

读取的判断只看到 `ending`：仍然打开、对方以传输层提供的方式关闭（`EFin`）、其他方式结束（`ELost`）。`ELost` 抽象了三种从字节上无法区分的原因：连接故障、接收方主动放弃、接收方等到了自己愿意等待的时间。HF-F65 之后，原因由 `HFIncr.halt` 显式给出，超时是外部事件，作为前提出现，不建立时钟模型。

| 情形 | 原因 | 读取看到 | 服务器 | 客户端 | 谁停止 |
| --- | --- | --- | --- | --- | --- |
| 正常结束 | `HPeer` | `EFin` | 完整则接受；没有请求则结束；不完整则回答 400 或直接关闭 | 以关闭定界的正文此时完整；其余不完整的响应记为不完整 | 对方 |
| 外部异常 | `HFault` | `ELost` | 同上 | 以关闭定界的正文也不完整 | 都不是 |
| 本地主动放弃 | `HAbandon` | `ELost` | 同上 | 同外部异常 | 接收方 |
| 超时 | `HTimeout` | `ELost`，或回答时连接仍打开 | 同上，并且可以回答 408 | 同外部异常 | 接收方 |

- 只有超时可以回答 408（`Judged`、`judged_408`、`timeout_judged`），这对应 RFC 9110 §15.5.9：408 说的是服务器没有在愿意等待的时间内收到完整的请求。连接结束本身不说明已经超时。
- 服务器的判断只取决于连接还能不能带来更多字节，所以对方关闭、故障与放弃给出相同的判断（`says_lost`、`peer_fault_read`、`fault_abandon_read`）；客户端不同，以关闭定界的响应只在 `EFin` 时完整（回归 `by_close_by_cause`）。
- 故障与放弃读到的相同，区别在于谁停止（`by_self`）以及接收方是否放弃了之后可能到达的字节（`gives_up`），这是留给 HF-III-C 连接步骤的接口。
- 同一个被截断的请求在四种原因下的对照见回归 `cut_by_cause`。

连接结束后不能继续等待（`serving_ends`、`ended_settled`、`rest_only`）。结束之前已经确定的错误仍按错误处理（`end_keeps_error`）。

### 5. 完整输入下，增量执行与一次性读取在什么条件下等价？

**参考算法：对分批方式与结束方式没有条件。** 不论字节怎样切分，也不论连接怎样结束，每次到达后判断一次的接收方，与拿到全部输入后只判断一次的接收方，给出同样的结果，剩余字节也相同（`feed_once`、`client_feed_once`）。

**任意合法的服务器**，也就是可以在任何时刻判断、可以提前交付的 `Serving`：

| 方向 | 结论 | 条件 | 位置 |
| --- | --- | --- | --- |
| 一次性到增量 | 对全部输入允许的判断，增量服务器也允许 | 判断不是等待（`v ≠ SWait`）：等待不是一个作出的判断 | `once_serving` |
| 增量到一次性，接受 | 读出的请求与切分位置就是一次性读取的结果 | 无 | `serving_reads`、`serving_agree` |
| 增量到一次性，拒绝 | 对全部输入也允许这样拒绝（MUST 级） | 下面两条 | `serving_once` |

拒绝的两个条件都针对全部输入，写成 `serving_once` 的前提就是：对每个 `SRefuse (Some st)`，`st = 408` 时连接已经结束（`e ≠ EOpen`）并且全部输入不含完整的请求（`NoRequest x`）；`Only400 x` 时 `st` 是 400 或长度上限。

- **不是过早的超时。** 服务器放弃等待后回答 408，而后来的字节补全了请求时，两者不同。所以条件要求连接已经结束、输入里没有完整的请求，不只是「不是 408」。
- **没有错过必须回答 400 的错误。** 服务器只看到请求行，就因为不认识方法而回答 501；头部结束后发现没有 Host，一次性读取只允许回答 400（回归 `early_501`）。服务器等头部结束再回答时，这种情形不会出现（`header_settles`）。因触及长度上限而停止时，两者都允许。

RFC 允许这两种提前回答，所以它们是等价的条件，不是增量执行的错误。

**任意合法的客户端**：连接打开时作出的判断，在更多字节到达后、连接以任何方式结束时都仍然允许（`client_before`）。例外是多重编码中 chunked 解码失败而记为不完整的情形，没有证明。

结论限于一条消息。一条连接上连续读取多条消息归 HF-III-C 与 HF-III-D。

## 0.1 其他结论

1. **可以交付什么。** 头部收齐并通过全部检查之后，接收方可以交付正文已到达部分的任意开头（`ReqPart`、`RspPart`）。RFC 没有要求提前交付，所以什么都不交付也合法。
2. **交付的数据不会错。** 不论之后到达什么，不论最终由哪个合法接收方读完，已交付的数据总是最终正文的开头，方法、目标、状态码与字段也不变（`req_part_final`、`rsp_part_final`）。
3. **与字节怎样切分无关。** 分批到达时，交付可以在每次到达后进行，也可以等到最后；结果都是同一正文的开头（`req_course`、`rsp_course`、`course_free`）。
4. **头部的错误不会晚于交付。** 交付过数据的请求，不会再因为 Host、字段名后的空白或长度不合法而必须回答 400（`req_part_not_400`）。chunked 正文自身的错误可以更晚出现（第 3 节）。
5. **发送方不必事先知道长度。** 分块写出的每一步，都可以继续写成一条完整的合法消息（`req_sent_can_end`、`rsp_sent_can_end`）。`ReqSent`、`RspSent` 只说明线上的字节可以是什么；同时遵守分帧义务的发送方是 `ReqStream`、`RspStream`，追加正文保持它（`req_stream_more`、`rsp_stream_more`），结束时得到头部不变、满足同样分帧义务的完整消息（`req_stream_can_end`、`rsp_stream_can_end`）；已写出的数据，接收方可以全部立即使用（`flow_all`），也不会得到尚未写出的数据（`flow_bound`）。
6. **提前停止可以被察觉。** 以 chunked 或 Content-Length 分帧的正文没有写完就停止时，没有接收方会把它读成完整消息（`req_sent_stopped`、`rsp_sent_stopped`）。以关闭定界的正文没有这个保证，这是协议本身的限制。
7. **在一次交换中也成立。** 任一方交付给应用的数据，都是对方所发送的同一条消息的正文开头，连接之后中断也不影响（`flow_request`、`flow_response`）。

关系对 RFC 文字的忠实性不是定理，依据是第 5 节的追溯与评审。

## 1. 盘点

| 内容 | 已有定义 | 本阶段的处理 |
| --- | --- | --- |
| 完整消息的读取 | `Spec.Req`、`Response.Resp`、`Chunked` | 直接使用 |
| 更多输入到达后判断不变 | `Prefix.spec_prefix_accept`、`Prefix.spec_prefix_reject`、`HFServerRead.server_keeps` | 直接使用，并扩展到响应方向（`client_early`） |
| 何时可以等待 | `HFServerRead.MayWait`、`HFWaits.ChunksOver` | 直接使用 |
| 分帧决策 | `HFOctets.req_kind`、`HFOctets.rsp_kind` | 部分到达的数据按同一决策解释 |
| chunked 的写出 | `FwdSer.chunk_enc`、`FwdSer.chunk_roundtrip` | 用于结束正文；`Chunks` 允许任意块长写法与扩展 |
| 部分到达的正文 | RFC 层没有 | 新增 `Decodes`、`Gives`、`ReqPart`、`RspPart` |
| 分批发送 | RFC 层没有 | 新增 `Chunks`、`Puts`、`Ends`、`ReqSent`、`RspSent` |

仓库里 ES 与 P3 两组流式翻译的定义描述的是具体的翻译器，不属于 RFC 层，本阶段没有引用。

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- 分批写出的正文，加上结束部分，就是严格文法下的一条完整消息（`req_sent_ends`、`rsp_sent_ends`）。
- 交付的数据是最终正文的开头（`req_part_final`、`rsp_part_final`）。

### 2.2 充分性：RFC 允许的重要行为是否都能在规约中表达？

| RFC 允许的行为 | 规约中的位置 |
| --- | --- |
| 收到多少交付多少、按块交付、全部收齐后交付 | `Course`、`course_free`、回归 `three_recipients` |
| 任意的分块方式、块长写法与扩展 | `Chunks`、回归 `two_ways` |
| 不知道长度就开始发送 | `Puts`、回归 `stream_request`、`stream_response` |
| 以 Content-Length 分帧时分批发送 | `PU_count` |
| 对 HTTP/1.0 客户端以关闭定界发送 | `PU_closing`、`rsp_sent_ends` |
| 在任意字节处中断 | `flow_response` 对任何已到达的部分成立 |
| 在任意时刻判断，不必等全部输入 | `Serving` |

`decoded_iff` 证明 chunked 正文可以交付的数据恰好是某个最大值的全部开头，所以这里没有遗漏。

### 2.3 可组合性：本轮义务与已有协议定义能否同时满足？

- 对 HTTP/1.1 的客户端，长度未知的响应可以在满足全部分帧规则（含 SHOULD）的同时分批发送（`stream_response`）；请求也是如此，前提是客户端知道服务器支持 HTTP/1.1（`stream_request`）。
- 服务器写到一半的最终响应总是某个完整响应的开头（`sent_in_trip`）。这个定理构造的是响应方向的 `Wrote`；要成为完整的 `Trip`，还要满足 `Trip` 的其余前提（服务器对请求的判断、客户端的读取与关闭）。
- 合规的流式发送是 `ReqSent`、`RspSent` 与 `ReqFraming`、`RspFraming` 的组合 `ReqStream`、`RspStream`，沿用 HF-F60 的分层：读取语义、规范义务、字节执行分开定义，再组合。
- 完整的请求与响应也是部分到达的情形，此时可以交付全部正文（`req_part_whole`、`rsp_part_whole`）。

## 3. 部分到达的正文（HF101–HF106）

| 分帧 | 已到达的部分中可以交付的数据 |
| --- | --- |
| chunked | 完整的块，以及当前块已到达的数据；块长度所在的行必须先结束 |
| Content-Length | 已到达的字节，不超过所写的长度 |
| 以关闭定界 | 已到达的全部字节 |
| 没有正文、隧道 | 没有 |

三个容易出错之处都有回归用例：

- **块长度行没有结束时，长度未知。** 只收到 `1` 时，这一块可能有 1 个字节，也可能有 16 个字节（`half_size`、`size_open`）。
- **数据全部到达不等于消息完整。** 末块之后还有 trailer，此时仍要等待（`data_before_end`）。
- **已交付的数据可能属于一条最终被拒绝的请求。** 后面的块不合法时，整个请求不能被接受（`given_then_refused`）。提前处理数据的应用必须能够放弃已做的工作。RFC 没有禁止提前交付，HF 也不禁止。

响应方向相同：连接在正文中间结束时，已交付的数据属实，但响应必须记为不完整（`broken_off`）。

## 4. 分批发送（HF107、HF108）

`Puts` 描述写到一半的正文，`Ends` 描述怎样结束它。发送方可以随时追加（`req_sent_more`、`rsp_sent_more`），以 Content-Length 分帧时总量不能超过所写的长度。

`RspFraming` 与 `ReqFraming` 写出发送方选择分帧方式的规则：

| 规则 | RFC 9112 | 位置 |
| --- | --- | --- |
| 1xx、204 与对 CONNECT 的 2xx 不带 Transfer-Encoding | §6.1 | `sf_none` |
| Transfer-Encoding 与 Content-Length 不同时出现 | §6.2 | `sf_one`、`qf_one` |
| 对方支持 HTTP/1.1 时才能使用 Transfer-Encoding | §6.1、§6.3 | `sf_peer`、`qf_peer` |
| chunked 至多使用一次 | §6.1 | `sf_once`、`qf_once` |
| 请求的最后一个编码是 chunked | §6.1 | `qf_last` |
| 尽可能不用关闭定界（SHOULD）：客户端是 HTTP/1.1，或者发送方事先知道长度（`ahead`） | §6.3 | `sf_end`、`framing_close_avoided`、`framing_close_free` |
| 事先知道长度的请求使用 Content-Length（SHOULD） | §6.3 | `qf_length` |

## 5. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9112 的编号。

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 46、76–78、80 | 覆盖增量解码；长度是任意大的自然数，扩展被忽略 | `Decodes`、`decoded_iff`、`two_ways` | — |
| 47、48、55、60、71、73 | 覆盖 | `ReqFraming`、`RspFraming` | — |
| 49 | 覆盖：最后一个编码不是 chunked 时，正文以关闭定界 | `HFOctets.rsp_kind`、`Ends` | — |
| 52、53、56 | 覆盖 | `sf_none`、`sf_peer` | — |
| 69 | 覆盖 | `sf_end` | — |
| 72 | 覆盖：请求只在两种分帧下有正文 | `HFOctets.req_kind`、`Puts` | — |
| 64、65 | 覆盖：长度不合法时没有可交付的数据 | `req_part_not_400`、`RspFramed` | — |
| 93 | 覆盖：头部之后的正文没有写完而连接结束时，收到过字节的客户端记为不完整（`Part`），什么都没收到的没有响应；分帧错误另按拒绝处理。多重编码中 chunked 解码失败的情形是部分覆盖 | `rsp_cut_told`、`rsp_cut_recorded`、`end_keeps_error`、`broken_off` | — |
| 50 | 未覆盖 | — | HF-III-F：中间组件改变编码 |

RFC 9112 的勘误在 HF-III-A 核对过，与增量读取有关的是 EID 7633（Rejected）：chunk 行必须以 CRLF 结束，`Decodes` 与此一致。

## 6. 解释决定

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q57 | 接收方能否在消息完整之前使用正文 | 已批准。可以，前提是头部已收齐并通过全部检查。依据是 RFC 9110 §6：消息可以按流的方式逐步处理与转发，同时发送方与接收方都不能依赖对方逐步交付；RFC 9112 §8 要求把不完整的响应记为不完整。保留四个独立概念：正文已到达、正文已交付、消息已完整接收、应用已提交结果。HF 规定前三者之间的协议关系，第四项属于应用，是外部语义 |
| HF-Q58 | §6.3 的「尽可能」不用关闭定界是什么含义 | 按评审修订（HF-F62）：发送方能否采用其他定界是显式条件。HTTP/1.1 的客户端总是可以（chunked）；HTTP/1.0 的客户端在发送方事先知道长度时可以（Content-Length）。这两种情形 SHOULD 级排除关闭定界；只有 HTTP/1.0 且长度未知时允许。不要求服务器为了得到长度而缓存全部正文，`ahead` 是外部事实 |

## 6.1 评审整改（HF-F61–HF-F65）

| 编号 | 整改 | 位置 |
| --- | --- | --- |
| HF-F61 | 头部之后的正文没有写完、连接结束：收到过字节的客户端判断只能是 `CIncomplete`，记录只能是 `Part`；什么都没收到时是 `CNone`；一个发送方写出的字节永远不是应当拒绝的错误 | `sent_not_refused`、`rsp_cut_told`、`rsp_cut_recorded` |
| HF-F62 | `RspFraming` 增加参数 `ahead`（事先知道长度），`sf_end` 的条件改为「客户端是 HTTP/1.1 或 `ahead`」 | `RspFraming`、`framing_close_avoided`、`framing_close_free` |
| HF-F63 | 合规流式发送关系 `ReqStream`、`RspStream`；追加保持；结束时得到满足分帧义务的完整消息；`sent_in_trip` 的范围写明 | `req_stream_more`、`rsp_stream_more`、`req_stream_can_end`、`rsp_stream_can_end` |
| HF-F64 | 第 0 节第 1、5 问的陈述按定理的实际前提收紧；`after_head` 收窄为成功读取的分解性质 | 第 0 节 |
| HF-F65 | 终止原因 `halt`、超时作为前提、只有超时可以回答 408、故障与放弃的区别、对照用例 | `halt`、`Judged`、`judged_408`、`peer_fault_read`、`fault_abandon_read`、`cut_by_cause`、`by_close_by_cause` |

## 7. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | 本阶段新增的 `RspFraming` 增加参数 `ahead`（HF-F62），只有回归用例使用它；HF-III-A 及以前的定义没有修改；HF-III-A 的评审整改（HF-F56 至 HF-F60）已同步，`flow_response` 不再需要“请求完整到达”的前提。`scripts/hf-imports.py` 的 RFC 层清单增加 `FwdSer`（chunked 的写出，只依赖 `Response`、`H1Ser`、`RSer`） |
| 依赖影响 | HS、SD-II 与 IV 引用的模块都没有变化 |
| 适用范围 | 不变 |
| 回归结果 | HF 的全部文件重新编译，`scripts/check-hf.sh` 通过 |

**对 HS 的作用。** 边收边转发的安全性证明可以引用 `ReqPart`、`RspPart` 与 `flow_request`：已转发的数据是所发送消息的正文开头。中间组件怎样把收到的部分改写后转发，仍要等 HF-III-F。

## 8. 已知限制

- 等价定理只涉及一条消息；拒绝方向在 MUST 级陈述。只收到一个 CR 就拒绝的服务器，满足不了 §2.2 关于忽略空行的 SHOULD，而单看这一个字节无法判定，所以 SHOULD 级没有陈述。
- 多重编码中 chunked 解码失败时，“不完整”在更多字节到达后是否仍然允许，没有证明；参考算法在这种情形下选择拒绝，不受影响。
- 没有描述接收窗口、缓冲区大小与超时；到达的快慢不在协议语义之内。
- 服务器在请求正文到达之前就开始回答，归 HF-III-E。`flow_request` 对已到达的部分成立，但 `Trip` 不描述两个方向上字节的先后。
- 交付的是 chunked 解码后的数据；其他传输编码（如 gzip）的增量解码没有描述。
- trailer 在消息完整之后才可用；没有描述 trailer 的逐行交付。
- `ReqFraming` 的「知道服务器支持 HTTP/1.1」「事先知道长度」与 `RspFraming` 的「事先知道长度」是外部事实，由参数给出。
- 超时是外部事件（`HTimeout`），没有时钟模型，也没有描述等待多久。
- `after_head` 只是成功读取的分解性质，没有证明凭请求行与字段可以重建全部读取判断。
- 中间组件的流式转发归 HF-III-F。
