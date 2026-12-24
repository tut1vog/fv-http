# HTTP 协议形式化 HF-III-B（HF101–HF110）：增量读取与流式传输

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，接在 [`hf-iii-a-v1.md`](hf-iii-a-v1.md) 之后：消息尚未完整时，接收方可以把哪些数据交给应用，发送方可以怎样边生成边发送。

新增五个 Rocq 文件，共 97 条结论。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientRead HFConditional HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFField HFFlow HFFlowEx HFGenerate HFGiven HFLookup HFMedia HFMessage HFMethod HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFProcessing HFProxy HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFServerRead HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 1744 -->共 1744 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFDecode.v` | HF101、HF102 | 部分到达的 chunked 正文；分块写出的 chunked 正文 |
| `theories/HFGiven.v` | HF103–HF106 | 部分到达的请求与响应；分批到达与分批交付 |
| `theories/HFSend.v` | HF107、HF108 | 边生成边发送；提前停止；发送方怎样选择分帧 |
| `theories/HFFlow.v` | HF109、HF110 | 两端之间的关系；与双向交换 `Trip` 的组合 |
| `theories/HFFlowEx.v` | HF101–HF110 | 具体字节上的回归用例 |

## 0. 结论

1. **可以交付什么。** 头部收齐并通过全部检查之后，接收方可以交付正文已到达部分的任意开头（`ReqPart`、`RspPart`）。RFC 没有要求提前交付，所以什么都不交付也合法。
2. **交付的数据不会错。** 不论之后到达什么，不论最终由哪个合法接收方读完，已交付的数据总是最终正文的开头，方法、目标、状态码与字段也不变（`req_part_final`、`rsp_part_final`）。
3. **与字节怎样切分无关。** 分批到达时，交付可以在每次到达后进行，也可以等到最后；结果都是同一正文的开头（`req_course`、`rsp_course`、`course_free`）。
4. **头部的错误不会晚于交付。** 交付过数据的请求，不会再因为 Host、字段名后的空白或长度不合法而必须回答 400（`req_part_not_400`）。chunked 正文自身的错误可以更晚出现（第 3 节）。
5. **发送方不必事先知道长度。** 分块写出的每一步，都可以继续写成一条完整的合法消息（`req_sent_can_end`、`rsp_sent_can_end`）；已写出的数据，接收方可以全部立即使用（`flow_all`），也不会得到尚未写出的数据（`flow_bound`）。
6. **提前停止可以被察觉。** 以 chunked 或 Content-Length 分帧的正文没有写完就停止时，没有接收方会把它读成完整消息（`req_sent_stopped`、`rsp_sent_stopped`）。以关闭定界的正文没有这个保证，这是协议本身的限制。
7. **在一次交换中也成立。** 任一方交付给应用的数据，都是对方所发送的同一条消息的正文开头，连接之后中断也不影响（`flow_request`、`flow_response`）。

关系对 RFC 文字的忠实性不是定理，依据是第 5 节的追溯与评审。

## 1. 盘点

| 内容 | 已有定义 | 本阶段的处理 |
| --- | --- | --- |
| 完整消息的读取 | `Spec.Req`、`Response.Resp`、`Chunked` | 直接使用 |
| 更多输入到达后判断不变 | `Prefix.spec_prefix_accept`、`HFServerRead.server_keeps` | 直接使用 |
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

`decoded_iff` 证明 chunked 正文可以交付的数据恰好是某个最大值的全部开头，所以这里没有遗漏。

### 2.3 可组合性：本轮义务与已有协议定义能否同时满足？

- 对 HTTP/1.1 的客户端，长度未知的响应可以在满足全部分帧规则（含 SHOULD）的同时分批发送（`stream_response`）；请求也是如此，前提是客户端知道服务器支持 HTTP/1.1（`stream_request`）。
- 服务器写到一半的最终响应总是某个完整响应的开头，所以在此处中断的执行已经包含在 HF-III-A 的 `Trip` 中（`sent_in_trip`）。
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
| 尽可能不用关闭定界（SHOULD） | §6.3 | `sf_end` |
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
| 93 | 覆盖：交付之后仍须记为不完整 | `rsp_sent_incomplete`、`broken_off` | — |
| 50 | 未覆盖 | — | HF-III-F：中间组件改变编码 |

RFC 9112 的勘误在 HF-III-A 核对过，与增量读取有关的是 EID 7633（Rejected）：chunk 行必须以 CRLF 结束，`Decodes` 与此一致。

## 6. 解释决定

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q57 | 接收方能否在消息完整之前使用正文 | 可以，前提是头部已收齐并通过全部检查。RFC 9112 没有直接写出这一点；§8 只要求把不完整的响应记为不完整。应用能否安全地提前处理，由应用决定 |
| HF-Q58 | §6.3 的「尽可能」不用关闭定界是什么含义 | 对 HTTP/1.1 的客户端总是可能的，因为 chunked 不需要事先知道长度，所以 SHOULD 级排除关闭定界。对 HTTP/1.0 的客户端没有限制 |

## 7. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | 没有修改任何已有定义。`scripts/hf-imports.py` 的 RFC 层清单增加 `FwdSer`（chunked 的写出，只依赖 `Response`、`H1Ser`、`RSer`） |
| 依赖影响 | HS、SD-II 与 IV 引用的模块都没有变化 |
| 适用范围 | 不变 |
| 回归结果 | HF 的全部文件重新编译，`scripts/check-hf.sh` 通过 |

**对 HS 的作用。** 边收边转发的安全性证明可以引用 `ReqPart`、`RspPart` 与 `flow_request`：已转发的数据是所发送消息的正文开头。中间组件怎样把收到的部分改写后转发，仍要等 HF-III-F。

## 8. 已知限制

- 没有描述接收窗口、缓冲区大小与超时；到达的快慢不在协议语义之内。
- 服务器在请求正文到达之前就开始回答，归 HF-III-E。`flow_request` 对已到达的部分成立，但 `Trip` 不描述两个方向上字节的先后。
- 交付的是 chunked 解码后的数据；其他传输编码（如 gzip）的增量解码没有描述。
- trailer 在消息完整之后才可用；没有描述 trailer 的逐行交付。
- `ReqFraming` 的「知道服务器支持 HTTP/1.1」与「事先知道长度」是外部事实，由参数给出。
- 中间组件的流式转发归 HF-III-F。
