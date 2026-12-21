# PS-IV-B：分帧与长度确定性（PS111–PS120）

PS-IV-A 在消息层比较了三种协议。HTTP/2、HTTP/3 的消息层输入已经按帧分开，所以那一层的确定性回答不了「字节流怎样被切成帧、帧怎样归属消息」。PS-IV-B 把比较推进到帧层，并评价 K13 的数学成分（「HTTP/2 对每条消息的长度没有歧义」）。

本阶段遵守三条约束（PS-IV-A 审查时提出）：

- **不把函数确定性当作协议确定性。** 一个固定的函数总与自身一致（`const_coagree`）。每条一致性陈述都写明读方族中变化的参数，以及输入中固定的状态。
- **不把帧边界唯一等同于消息语义唯一。** 单帧长度、帧序列解码、帧与消息的归属、消息内容、消息身份与提交分开评价。后两项涉及连接状态与多路复用，留给 PS-IV-C。
- **不把模型结论提升为规范整体结论。** 每条结论标明形式化范围、可变参数、固定状态、共同接受条件，以及尚未闭合的规范充分性假设。

| 文件 | 内容 |
| --- | --- |
| `theories/PSFrame.v`（新） | PS112–PS119，共 23 条：<br>- 只拒绝的读方族与共同接受一致；<br>- HTTP/1.1 读法都在 `lenient` 之下；<br>- HTTP/1.1 的剩余字节一致；<br>- HTTP/2 帧、单元、单流消息与帧扫描的一致；<br>- HTTP/2 消耗字节与声明长度；<br>- HTTP/3 帧的一致，及结束标志无关；<br>- HTTP/3 消耗字节下界；<br>- 帧层到消息层的组合一致；<br>- 非空实例 |
| `theories/PSCross.v` | 只给 `RealS` 加了说明注释（PS-F25），定义与陈述不变 |

计数（`scripts/check-ps.sh` 的规则）：`PSFrame` <!-- ps-count: PSFrame = 23 --> 23 条，本阶段新增 23 条；PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense PSWlp PSStream PSCross PSFrame = 490 --> 490 条。

- 全部在全局上下文下闭合，没有 `Admitted`、公理或参数，不用函数外延性。
- PS-II、PS-III 的冻结定义与陈述没有改动。

## PS-F25、PS-F26、PS-F27 修正

已写入 [`ps-v11.md`](ps-v11.md) 与入口片段：

- **PS-F25：** `RealS` 只是消息可接受性约束。`h2_stream_unrep` 的载体是流 id 与可接受消息自由组合的扩展载体。连接级可实现性登记为 PS-IV-C 的外部义务。
- **PS-F26：** PS110 的「全称性质更好、送达更差」改为审查建议的表述：
  - 在当前共同消息载体上，HTTP/3 的接受集合严格包含于 HTTP/2 的接受集合；
  - 全称性质由 HTTP/2 迁移到 HTTP/3；
  - 给定输入的接受反向迁移，其逆命题一般不成立；
  - 由此不能推出整体安全性或活性的排序。

  `CDelivery` 分为消息接受、实际交付、执行活性三行，后两行为 `UNKNOWN`。
- **PS-F27：** 三种判定的语义如下：
  - `UNREPRESENTABLE`：指定观察无法精确表达目标性质；
  - `INCOMPARABLE`：当前选定的两个形式命题没有对齐的比较关系；
  - `UNKNOWN`：相应关系尚未建立，也未被否定。

  边界与身份的不可比限定为「在当前观察与位置表示下」。在 SD/DA 共同载体上能否比较为 `UNKNOWN`。

## PS111 帧层已有证明盘点

| 协议 | 定理 | 输入 | 可变参数 | 固定状态 | 输出 |
| --- | --- | --- | --- | --- | --- |
| HTTP/1.1 | `Ambiguity.req_unique` | 连接字节 `x` | profile `p q`（改变读法本身） | 连接起点 | 请求（到 `req_sim`）、剩余字节 |
| HTTP/1.1 | `PSCross.h1_pos_coagree` | 同上 | profile | 同上 | 剩余字节 |
| HTTP/2 | `H2Wire.frames_limit_irrelevant` | 字节（连接前言之后） | 帧大小上限 `ok` | 帧边界从输入起点开始 | 帧序列 |
| HTTP/2 | `H2Wire.glue_verify_irrelevant`、`units_profile_free` | 帧序列 / 字节 | 填充校验 `v`（与上限） | 同上 | 单元序列（字段块、DATA、其他） |
| HTTP/2 | `H2Wire.assemble_profile_free` | 字节、流 id | 上限、填充校验 | 同上 | 单流消息（编码的首部块、DATA 载荷、尾部块） |
| HTTP/2 | `H2Frame.scan_mono`、`scan_contiguous`、`accepted_known` | 帧序列 | `SETTINGS_MAX_FRAME_SIZE` | 续帧状态 `cont_state` | 接受的帧、流错误、连接错误 |
| HTTP/3 | `H3Frame.h3_run_only_rejects`、`h3_run_frames_decision_free` | 一个流的字节 | 角色、流类型（结束标志相同） | 结束标志 | 帧序列 |
| HTTP/3 | `H3Frame.truncation_is_the_only_end_dependence`、`h3_frames_ok_is_scan`、`scan_agrees_with_h3wire` | 同上 | 结束标志；被拒绝的帧类型 | — | 帧序列 |
| HTTP/3 | `H3Wire.h3_front_profile_free` | 同上 | 被拒绝的帧类型 | 结束标志 | 单流消息 |
| HTTP/3 | `H3Msg.h3_read`（组合读方） | 同上 | 被拒绝的帧类型、消息 profile | 结束标志、字段段解码器 `dec` | 请求 |

盘点结论：

- **HTTP/2、HTTP/3 的帧层由长度前缀决定。** 所有接收方参数都只能拒绝。
- **HTTP/1.1 的 profile 改变读法。** 例如容忍哪些空白、行尾与重复字段。共同接受一致不是平凡的，需要 `req_unique` 的证明。

## PS112 分帧确定性的定义

`PSFrame` 复用 `PSCross` 的读方族词汇（`rd : P → I → option M`），把三种不同的性质分开：

| 性质 | 形式 | 说明 |
| --- | --- | --- |
| 唯一解码 | 固定参数的读方是函数 | 平凡：`const_coagree` 对任何函数成立 |
| 共同接受唯一性 | `CoAgree rd o`：参数不同的读方共同接受同一输入时观察相同 | 有内容的前提是参数确实改变读法或拒绝集合 |
| 完整消费 | 接受的输入与读出的结构在长度上精确对应 | HTTP/2：`h2_frames_consumed`；HTTP/3：下界 `h3_frames_consumed`，精确字节分解见 PS-F28（`PSSplit.h3_split_exists`、`h3_split_exact`，[`ps-v13.md`](ps-v13.md)）；HTTP/1.1：剩余字节 |

共同接受唯一性有两种结构性来源：

- **只拒绝（HTTP/2、HTTP/3）。** `OnlyRejects rd base`：读方族的每个成员只接受同一个固定函数 `base` 的结果。`only_rejects_coagree` 推出共同接受一致。这一步证明是即时的，它的内容在于说明：参数能改变的只是拒绝集合。
- **在共同关系之下（HTTP/1.1）。** `h1_below_lenient`：每个 profile 的读法都是 `lenient` 的读法，请求、剩余字节与 close 标志都相同（`Mono.Req_mono`）。`lenient` 是关系，不是函数；它在 `req_sim` 意义下唯一，这是 `req_unique` 的实质部分。这与 PS-I 的 `PSDefs.below_common_coaccept` 是同一结构。

两种结构都给出共同接受一致（PS-F30 修订）。三种协议都通过共同基础行为建立共同接受一致性：HTTP/1.1 是 `Req lenient`，HTTP/2 是 `H2Wire.frames no_limit`，HTTP/3 是 `PSFrame.h3_scan_base`。HTTP/1.1 的证明使用请求语义关系的覆盖与唯一性；HTTP/2、HTTP/3 的帧层证明使用参数化读方向固定扫描函数的接受精化。三者的证明结构不同，当前尚未建立协议稳健性的严格强弱关系。三者都可以看作「共同上界」结构的实例，本文不为此另立元理论。

## PS113 长度概念分类

| 长度 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| 声明长度（字段） | Content-Length；chunk 大小 | content-length 字段（可选） | 同 HTTP/2 |
| 帧长度前缀 | 无 | 9 字节帧头中的 24 位长度 | 变长整数长度 |
| 帧载荷长度 | 无 | `length (f_payload f)` | `length (h3_payload f)` |
| 消息内容长度 | `length body` | DATA 载荷总长 | 同 HTTP/2 |
| 已消费字节 | `x` 减去剩余字节 | 全部输入 | 全部输入 |

HTTP/1.1 的声明长度直接决定分帧：

- 规范关系 `Spec.Body` 的 `B_length` 构造子要求 `x = body ++ x'` 且 `length body = n`。所以「声明长度与内容一致」在 HTTP/1.1 中是分帧本身，不是独立的检查。
- 这是 S1 的定义性质，本阶段不另立定理。

HTTP/2、HTTP/3 的声明长度是帧之上的冗余信息，需要单独检查一致性。

## PS114 HTTP/1.1 分帧

| 定理 | 结论 | 可变参数 | 固定状态 |
| --- | --- | --- | --- |
| `h1_rest_coagree` | 两个 profile 共同接受时剩余字节相同，已消费长度 `length x − length rest` 相同 | 任意两个 profile | 连接起点（输入 `x` 从请求开始） |
| `h1_below_lenient` | 每个 profile 的读法都是 `lenient` 的读法 | profile | 同上 |

范围限定如下：

- 这只针对一个请求。流水线上后续请求的边界依次由剩余字节给出（PS-I 的 `stream_eq_not_coaccept` 说明，请求序列相等不推出边界相同）。
- 读法覆盖：只针对已形式化的 profile。
- 规范充分性：`Allowed` 到 MUST 级需要 PS-II-B 的桥梁（`must_framing_if_bridge`），本阶段没有闭合。

## PS115 HTTP/2 帧层

| 定理 | 结论 | 可变参数 | 固定状态 |
| --- | --- | --- | --- |
| `h2_frames_only_rejects`、`h2_frames_coagree` | 接受的帧序列就是无上限读方的结果，因而共同接受时相同 | 帧大小上限 | 输入从帧边界开始（连接前言之后） |
| `h2_units_coagree` | 单元序列相同 | 上限、填充校验 | 同上 |
| `h2_stream_coagree` | 一个流的消息（编码的首部块、DATA 载荷、尾部块）相同 | 上限、填充校验 | 同上；流 id 是输入的一部分 |
| `h2_scan_coagree` | 干净扫描（无流错误、无连接错误）接受的帧相同 | `SETTINGS_MAX_FRAME_SIZE` | 续帧状态 `cont_state` 是输入的一部分 |

`h2_scan_coagree` 由 `scan_mono` 与自然数的全序得到，只覆盖干净扫描。有流错误时被丢弃的帧集合依赖上限，不在结论内。

## PS116 HTTP/3 帧层

| 定理 | 结论 | 可变参数 | 固定状态 |
| --- | --- | --- | --- |
| `h3_scan_end_free` | 接受的扫描与结束标志无关 | 结束标志 | — |
| `h3_frames_only_rejects`、`h3_frames_coagree` | `h3_run` 接受的帧就是纯扫描的结果，共同接受时相同 | 角色、流类型、结束标志 | 一个流的字节 |

与 `h3_run_frames_decision_free` 相比，本阶段把结束标志也放进可变参数。依据是 `h3_scan_end_free`：结束标志只决定截断的含义。

## PS117 帧层与消息层的连接

| 定理 | 读方 | 可变参数 | 固定 |
| --- | --- | --- | --- |
| `h2_full_coagree` | `h2_full dec`：单流消息 → 字段段解码 → `H2Msg.accept` | 上限、填充校验、消息 profile | 字段段解码器 `dec`、流 id |
| `h3_full_coagree` | `h3_full dec ended`，即 `H3Msg.h3_read` | 被拒绝的帧类型、消息 profile | 解码器 `dec`、结束标志 |

两条结论都是：共同接受时整个请求相同。

连接中的缺口在字段段解码器：

- 这里的 `dec` 是同一个固定函数，代表 HPACK/QPACK。
- 真实的 HPACK/QPACK 带连接级动态表状态。两个接收方的解码状态是否一致，需要连接级证明，登记为 PS-IV-C 的外部义务。
- 如果两个接收方用不同的解码器，本结论不适用。

## PS118 长度保证关系

| 关系 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| 帧长度前缀 = 帧载荷长度 | 无帧层 | `h2_frames_declared`（且通过接收方上限） | 由扫描定义（`take len`） |
| 已消费字节 = 帧结构 | 剩余字节一致（`h1_rest_coagree`） | `h2_frames_consumed`：`length x = Σ (9 + 载荷长)` | `h3_frames_consumed`：`Σ (2 + 载荷长) ≤ length x`（变长整数至少 1 字节） |
| 声明长度 = 内容长度 | 分帧的定义（`B_length`） | `PSCross.h2_length`（`accept_cl_consistent`） | `PSCross.h3_length` |
| 帧层到内容 | 同一层 | DATA 载荷经 `assemble` 进入消息；接受时由 `h2_full_coagree` 唯一 | 同 HTTP/2（`h3_full_coagree`） |

HTTP/2 与 HTTP/3 在「声明长度 = 内容长度」上可比，结论相同。它们与 HTTP/1.1 在这一行判为 `INCOMPARABLE`：前两者检查冗余信息，后者用声明长度分帧。

## PS119 非空实例与证据边界

| 定理 | 实例 |
| --- | --- |
| `h2_demo_ok` | `H2Wire.demo_get`（HEADERS，流 1，END_HEADERS 与 END_STREAM）：帧层接受；单流消息为 `mkH2Msg [x41] [] None`；组合读方接受，共同观察 `(GET, /, ε)` |
| `h3_demo_ok` | 一个 HEADERS 帧 `[x01; x01; x00]`，流已结束：帧层接受；组合读方接受，共同观察 `(GET, /, ε)` |
| `PSCross.h1_get_ok` | HTTP/1.1 实例（PS-IV-A） |

两个组合实例里的解码器 `dec_get` 是占位函数：

- 它对任何首部块都返回 `fl_get`。
- 它只用来说明组合读方非空，不代表 HPACK/QPACK 的行为。

尚未闭合的连接义务：

- HPACK/QPACK 的连接级状态（见 PS117）。
- HTTP/2 连接前言之后的帧边界起点（`conn_start` 在模型内给出；与传输层的对应不在本分支）。
- HTTP/3 流与 QUIC 传输的对应。
- 流 id 与消息的连接级可实现性（PS-F25）。

## PS120 第二版跨协议矩阵

层次分为四层：

- **字节层：** 连接或流上的原始字节怎样被切开。
- **帧层：** 帧序列与帧载荷。
- **消息层：** 字段段与内容。
- **连接层：** 多路复用、身份、交付与活性。

| 性质 | 层 | HTTP/1.1 | HTTP/2 | HTTP/3 | 比较 |
| --- | --- | --- | --- | --- | --- |
| 单帧（单请求）长度确定 | 字节层 | 已证（S2）：`h1_rest_coagree`，profile 改变读法，依赖 `req_unique` | 已证（S2）：`h2_frames_coagree`，只拒绝 | 已证（S2）：`h3_frames_coagree`，只拒绝 | 三者在「共同接受时边界相同」上一致。证明结构不同：HTTP/1.1 用请求语义关系的覆盖与唯一性，HTTP/2、HTTP/3 用向固定扫描函数的接受精化；稳健性强弱未建立（PS-F30）。HTTP/3 的帧列表一致不直接给出字节切分一致，字节切分一致见 `PSSplit.h3_bytes_coagree`（PS-F29） |
| 完整消费 | 字节层 | 剩余字节一致 | 已证：`h2_frames_consumed`（等式） | 本阶段为下界 `h3_frames_consumed`；精确字节分解由 PS-F28 补证（`PSSplit.h3_split_exact`）；仅由解码后的帧恢复编码长度信息不足（`PSSplit.h3_width_unrep`） | 结构不同。HTTP/1.1 只消费一个请求；HTTP/2、HTTP/3 的接受输入全部是帧。按 PS-F27 判为 `INCOMPARABLE` |
| 帧序列解码一致 | 帧层 | 无帧层 | 已证：`h2_units_coagree`、`h2_scan_coagree`（干净扫描） | 已证：`h3_frames_coagree` | HTTP/2 与 HTTP/3 可比；HTTP/1.1 无对应 |
| 帧与消息归属 | 帧层 → 消息层 | 无 | 已证（单流，流 id 固定）：`h2_stream_coagree` | 已证（单流）：`H3Wire.h3_front_profile_free` | 跨流归属与流 id 分配属于连接层，`UNKNOWN`（PS-IV-C） |
| 消息内容一致 | 消息层 | 已证：`PSCross.h1_cobs_coagree` | 已证（解码器固定）：`h2_full_coagree` | 已证（解码器固定）：`h3_full_coagree` | 共同观察上三者一致；解码器状态一致性 `UNKNOWN` |
| 声明长度 = 内容长度 | 消息层 | 分帧的定义（S1） | 已证：`h2_length` | 已证：`h3_length` | HTTP/2 与 HTTP/3 可比；与 HTTP/1.1 `INCOMPARABLE` |
| 身份与提交唯一 | 连接层 | 引用 DA | 引用 DA | 引用 DA | PS-IV-C |
| 交付与活性 | 连接层 | `UNKNOWN` | `UNKNOWN` | `UNKNOWN` | PS-Open-16 |

### K13 的数学成分

原文是：「HTTP/2 is a binary protocol … with zero ambiguity about the length of each message.」

评价：

- **帧层与单流消息层：条件一致。** 在已形式化的 HTTP/2 帧模型中，接收方的可变参数（帧大小上限、填充校验、`SETTINGS_MAX_FRAME_SIZE`）只能拒绝，不能改变帧边界或单流消息内容：
  - `h2_frames_only_rejects`、`h2_frames_coagree`；
  - `h2_units_coagree`、`h2_stream_coagree`、`h2_scan_coagree`。

  声明的 content-length 与 DATA 总长不一致时，消息被拒绝（`h2_length`）。在字段段解码器固定的前提下，共同接受时整个请求相同（`h2_full_coagree`）。

  前提如下：
  - 输入从帧边界开始；
  - 流 id 固定；
  - 扫描是干净的；
  - 解码器相同。
- **与 HTTP/1.1 的区别不是「有无确定性」。** 在已形式化的 HTTP/1.1 读法内，共同接受时边界也唯一（PS-I）。三种协议都通过共同基础行为建立共同接受一致性（PS-F30）：
  - HTTP/2 的帧层证明是参数化读方向固定扫描函数的接受精化，接收方参数只改变拒绝集合；
  - HTTP/1.1 的证明使用请求语义关系 `Req lenient` 的覆盖与唯一性，profile 改变的是读法本身。

  两者证明结构不同，当前没有建立协议稳健性的严格强弱关系。因此「zero ambiguity」作为与 HTTP/1.1 的对比，在模型内应读作「分帧不依赖接收方的读法选择」。这一读法有定理支持；「HTTP/1.1 在已形式化规则内存在共同接受下的边界歧义」这一读法没有定理支持。
- **仍为 `UNKNOWN` 或 `OUT_OF_SCOPE` 的部分：**
  - HPACK 连接状态（PS-IV-C）；
  - 多路复用下的身份与交付（PS-IV-C）；
  - 降级到 HTTP/1.1 时的长度（K15，PS-IV-D/E）；
  - 「solves this threat」：G，`OUT_OF_SCOPE`；
  - 实现偏离帧模型的情形（S5/S6）。

K13 的总评由 PS-IV-E 给出。本阶段的结论都是模型内的正面保证与可比性评价，不构成攻击，也不针对任何真实部署。
