# HS-I：HTTP/1.1 标准安全性命题与首轮证明（HS01–HS10）

HS（HTTP Standard Safety）只回答一个问题：所有参与者都严格遵守 HTTP 标准时，是否仍可能发生 SD 1.0 意义下的请求走私？

设 $\mathcal H_{\mathrm{RFC}}$ 为标准允许的执行集合，$\pi$ 为执行到 SD 1.0 观察载体的映射，$S$ 为 `SDCore.ChainSmuggling`。

- YES：$\exists \tau\in\mathcal H_{\mathrm{RFC}},\ S(\pi(\tau))$。
- NO：$\forall \tau\in\mathcal H_{\mathrm{RFC}},\ \neg S(\pi(\tau))$。

本文是第一轮（HS-I）的报告，已按交叉评审整改（HS-F01–F04，第 12 节）。Rocq 文件为 `theories/HSDomain.v` 与 `theories/HSMain.v`，<!-- hs-count: HSDomain HSMain = 36 --> 共 36 条定理、引理与推论，全部在全局上下文下闭合（`scripts/check-hs.sh`）。HS 不使用 Profile v1–v3、TD、PC 或任何实现模型；`check-hs.sh` 调用 `scripts/hs-imports.py`，按完整的（可以跨行的）导入语句检查 HS 文件不直接导入这些模块。

## 0. 结论

| 项目 | 结论 |
| --- | --- |
| 本轮证明的性质 | 在 HTTP/1.1 的 H1-v1 域上，答案是 **NO**：每条合规执行的每一跳都满足 `HopSI` 与 `Exclusive`（`ChainBoundary`），所以没有 `ChainSmuggling`（`HSMain.hs_h1_no`、`HSMain.hs_h1_not_yes`）。域非空，含两跳、每跳两条请求（一条无内容、一条 chunked）的执行（`HSMain.hs_h1_nonvacuous`） |
| 对一般 RFC 发送方的充分条件 | 对任意发送方输出类，只要它满足 RFC 层引理 `SelfDelim`（任何 `Allowed` 接受在写入末尾停下）并且写入非空，答案就是 NO（`HSMain.hs_h1_reduction`）。H1-v1 的写方满足它（`HSMain.qw_selfdelim`）。`SelfDelim` 只是充分条件，逆命题没有证明，见第 8.1 节 |
| 最终结论的状态 | HTTP/1.1 全标准：**OPEN**。剩余义务见第 9 节，核心是 HS-O1（完整 RFC 9112 发送方关系满足 `SelfDelim`）与 HS-O2（RFC MUST 级读方在合规写方的字节流上的接受都落在 `Allowed` 内） |
| SD 1.0 | 未修改，未提出修订候选 |

H1-v1 的 NO 不是“HTTP/1.1 安全”的全称结论。它是一个加了明确建模限制的子域上的定理，限制逐条列在第 4 节，哪一条属于哪一类也写明了。

## 1. HS01：现有 HTTP/1.1 形式化语义与依赖

HS 只依赖下面几层，全部是已有成果：

| 层 | 文件 | HS 用到的内容 |
| --- | --- | --- |
| RFC 9112 读方关系 | `Spec.v`（`Allowed`、`Req`、`spec`）、`Main.v`（`spec_sound`、`spec_complete`） | 合规读方的接受集合 |
| 读方选择的完备性与唯一性 | `Ambiguity.v`（`allowed_accept_iff`、`req_unique`） | `Allowed` 的接受恰是某个 RFC 读法选择的接受；同一输入上两个接受的剩余字节相同 |
| RFC 写方 | `H1Ser.v`（`ser`、`ser_ok`、`ser_roundtrip`）、`ReqFwd.v`（`qser`、`qser_ok`、`qfr_ok`、`qser_roundtrip`、`faithful`、`be_spec`） | 合规写入的字节，以及严格读法把它原样读回 |
| SD 1.0（冻结） | `SDGeneric`、`SDTrans`、`SDGenericH1`（`h1_w`、`h1_r`）、`SDConsolidate.h1_exclusive`、`SDCore` | 观察载体与目标谓词 |

说明：`Spec.Profile` 是 RFC 9112 读方的选择参数（是否接受裸 LF、obs-fold 等），属于 `Allowed` 的定义，不是 Profile v1–v3 研究线。`ReqFwd.v` 本身导入了 nginx、HAProxy 的函数模型，用于它自己的配对定理；HS 只使用其中的 `qser`、`qwrite`、`backend`、`faithful`、`be_spec`，没有任何 HS 定理用到实现模型。

## 2. HS02：形式化语义与 RFC 9110、9112 的对应

| HS 中的条件 | RFC 依据 | 类别 |
| --- | --- | --- |
| 请求行、字段行在严格文法内，HTTP/1.1 | RFC 9112 §3、§5 的 ABNF；发送方 MUST 按文法生成 | RFC 义务 |
| 恰好一个 Host | RFC 9110 §7.2（客户端 MUST 发送 Host）；RFC 9112 §3.2 | RFC 义务 |
| Content-Length 等于内容长度 | RFC 9110 §8.6；RFC 9112 §6.2 | RFC 义务 |
| 使用 chunked 时带 `Transfer-Encoding: chunked` 且不带 Content-Length | RFC 9112 §6.1、§6.2（含 TE 的消息 MUST NOT 带 Content-Length）、§7.1 | RFC 义务 |
| 不带内容时不发 Content-Length 或发 0 | RFC 9112 §6.3（无 CL、无 TE 的请求内容长度为 0） | RFC 允许的选择（两种都在域内） |
| 单个 SP、无 OWS、`name:value`、无 chunk 扩展、无 trailer 之外的变体 | RFC 允许多种写法（OWS、大小写、chunk-ext 等） | **建模限制**（发送方只取规范写法） |
| 不含 CONNECT | CONNECT 之后是隧道数据，不是请求 | **建模限制** |
| 读方的每个接受都在 `Allowed` 内 | RFC 9112 §2–§7 的读方规则，经 `Allowed` 形式化 | 读方义务；`Allowed` 与原文的对应是“概念”边（`docs/architecture.md`），与 MUST 级的关系见 PS-Open-01 |
| 读方可以拒绝、等待或关闭 | RFC 9112 §9.6（随时可关闭）、各处的拒绝条款 | RFC 允许的选择（都在域内，不产生读方报文） |

## 3. HS03：PS 分支的已有结论

PS 已经证明的内容与 HS 的关系：

| PS 结论 | 内容 | HS 中的位置 |
| --- | --- | --- |
| `Ambiguity.req_unique`、`PSH1Conform.h1_intrinsic_framing` | 同一输入上两个合规读方共同接受时边界相同 | HS 直接复用 `req_unique`，不重新证明 |
| `PSH1Chain.http_chain_integrity` | 已建模中继满足局部义务时，链上视图层面边界完整 | 依赖中继模型与 `qw_ok` 写出类；HS 不使用中继模型 |
| PS-Open-01 | `Allowed` 与 RFC MUST 级符合性之间需要桥梁 | 即 HS-O2；HS 把它缩小到“合规写方字节流上的接受” |
| `PSH1Adequacy.expect_full_not_intrinsic_rfc82` 等 | 按 RFC 原文，Expect 场景的保证不是内在的，证明实际需要“截断后不复用” | 在 H1-v1 之外：涉及读方在请求中途停止读取并复用连接的执行，H1-v1 的执行模型不含这类步骤。列为 HS-O3 的首要待查项 |

PS 的“共同接受唯一”是两个读方之间的比较，不涉及写方。HS 的问题是写方与读方之间的边界是否一致，SD 1.0 的 `BoundaryViolation` 正是这个关系。两者由 `req_unique` 连起来：写方的规范写入被严格读法读回（`qser_roundtrip`），任何 `Allowed` 接受与它的剩余字节相同。

## 4. HS04：标准合规执行的定义与量化范围

**一跳（`HSDomain`）。**

- `WriterCompliant ws`：发送方在连接上依次写出 `ws` 中的请求，每条都是 `ReqFwd.qser` 的输出，并满足 `qw_ok`（第 2 节的写方条件）。
- `ReaderCompliant be`：接收方在空输入上什么也不取；它取出的每条请求都是面前字节的一个 `Allowed` 接受，方法、目标、内容与剩余字节都取自那个接受。
- 读方按取出的剩余字节继续读，最多观察 `fuel` 次。

**链（`HSMain`）。** `h1exec` 给出最后一跳的编号 `n` 与每一跳的写方、读方。`H1Compliant t`：每一跳 `k ≤ n` 都是合规的一跳。

**量化范围。** 定理对所有 `n`、所有满足条件的写入序列与所有合规读方成立。读方是一个任意函数，只要求接受落在 `Allowed` 内；所以 RFC 读方在 `Allowed` 内的每一种选择（包括随时拒绝或停止）都被覆盖。

**各跳相互独立。** 链上各跳的写入没有要求来自上一跳的读取。真实链中中间节点写出的是它转发的请求；只要这些输出满足 `qw_ok`，它就是这里的一个特例，NO 结论直接适用。中间节点的转发输出是否落在写出类内是中间节点自己的发送方义务（例如 `H1Ser.no_smuggling_through_proxy` 的前提 `ser_ok (fwd ps r)`），见 HS-O4。

**四类条件。**

| 类别 | 条目 |
| --- | --- |
| RFC 明确的义务 | 写方文法、Host、Content-Length 与 Transfer-Encoding 的规则；读方按 RFC 9112 分帧 |
| RFC 明确允许的选择 | 无内容时 CL 的有无；Content-Length 与 chunked 两种分帧；读方拒绝、等待、关闭；`Allowed` 中的各项读法选择 |
| 形式化引入的建模假设 | 规范写法（单 SP、无 OWS 等）；不含 CONNECT；一跳一条连接，写方写完整请求；读方的报文结束等于消费结束（`ce = me`）；`Allowed` 作为读方关系 |
| 为完成证明额外要求的条件 | 无。证明只用上面三类；`SelfDelim` 是对 H1-v1 写方证明出来的，不是假设 |

## 5. HS05：观察映射 π

`HSDomain.pi ws be fuel` 是一跳 `hop nat`，载体是连接上的字节位置，与 SD 1.0 的 HTTP/1.1 实例（`SDGenericH1`）一致：

- 写方报文 `i`：第 `i` 次写入，区间 `[prev cs i, cs_i)`，`cs = cums 0 ws` 是写入的累计结束位置。
- 读方报文 `j`：读方第 `j` 次取出的请求，锚点是它开始读这条请求的位置，足迹是它为这条请求消费的字节（`rends`）。

`ce = me` 的理由：HTTP/1.1 读方取出一条请求时，消费的正好是这条请求的字节，没有单独的“报文结束”与“消费结束”。这是第 4 节列出的建模假设。

## 6. HS06：π 的忠实性

- `pi_writer_is_writes`：写方报文就是写入本身。
- `pi_reader_is_run`：读方报文的个数等于读方实际取出的次数，每个报文的结束位置等于开始位置加上那次取出消费的字节数。π 只读执行本身（写入与读方自己留下的剩余字节），没有把边界结论放进定义。
- `pi_can_violate`：同一个 π 在不合规的读方上会报告 `BoundaryViolation`。读方 `be_byte` 每次只取一个字节当作一条请求；面对一条合规写入时，π 给出一个从写入中间开始的读方报文，`HopSI` 不成立。所以 π 不预设目标性质。

### 6.1 覆盖声明的范围（HS-F03）

四件事分开说：

| 声明 | 状态 |
| --- | --- |
| 函数式读方的覆盖 | 已证。`backend` 是从剩余字节到读取结果的函数；定理对每个接受落在 `Allowed` 内的这种函数成立，包括随时拒绝、等待或停止的函数 |
| 完整协议执行中带状态读方的覆盖 | 开放。真实接收方的读取结果可以依赖连接上的历史（例如是否已发出提前响应、是否在等待 100-continue）。函数式读方只能用剩余字节表达这些依赖，覆盖不了一般的带状态读方；这属于 HS-O3 |
| `pi_can_violate` 证明的内容 | 只是非平凡性：同一个 π 在不合规读方上会报告违反，所以 π 没有把结论放进定义。它不证明 π 忠实 |
| π 相对于完整 HTTP 语义的忠实性 | 开放。`ce = me` 与“锚点取在取出开始处”是建模选择，在当前函数式执行模型中可以接受；在含提前响应、中途停止等步骤的执行中是否仍然恰当，随 HS-O3、HS-O5 审查 |

## 7. HS07：Rocq 中的目标命题

`HSMain` 的 `Goal` 一节对任意研究域写出命题：

| 定义或定理 | 内容 |
| --- | --- |
| `HSYes Compliant len obs` | 存在合规执行 `t`，`ChainSmuggling (obs t) (len t)` |
| `HSNo Compliant len obs` | 每个合规执行都没有 `ChainSmuggling` |
| `hs_no_iff` | `HSNo ⇔ ¬HSYes`（构造性） |
| `hs_no_of_boundary` | 每个合规执行都有 `ChainBoundary` ⇒ `HSNo` |

`HSYes ∨ HSNo` 需要排中律，没有在 Rocq 中陈述；两者互斥由 `hs_no_iff` 给出。

## 8. HS08–HS09：非空性与证明

| 定理 | 内容 |
| --- | --- |
| `HSDomain.allowed_on_write` | 合规写入后面接任何字节，`Allowed` 的任何接受都在写入末尾停下，取出的就是写入的请求（只差字段值中 SP 的长度） |
| `HSDomain.reader_faithful` | 合规读方是 `ReqFwd.faithful` 的读方 |
| `HSDomain.spec_reader_compliant` | 每个 `ws_colon = false` 的 RFC 读法选择都是合规读方（`ws_colon` 只用于响应方向） |
| `HSDomain.rends_prefix` | 读方的结束位置是写方结束位置的前缀：读方依次取出前 `k` 条写入，每次一条，然后停下 |
| `HSDomain.pi_boundary`、`pi_no_violation` | 合规的一跳满足 `HopSI` 与 `Exclusive`，没有 `BoundaryViolation` |
| `HSMain.hs_h1_boundary`、`hs_h1_no`、`hs_h1_not_yes` | H1-v1 域上每个合规执行有 `ChainBoundary`，答案为 NO |
| `HSMain.hs_h1_nonvacuous` | 两跳执行，每跳写入一条无内容 GET 与一条 chunked POST，严格读法把两条都取出；该执行合规且没有走私 |
| `HSMain.hs_h1_reduction` | 任意写方类满足 `SelfDelim` 与非空时，答案为 NO（充分条件） |
| `HSMain.qw_selfdelim`、`qw_nonempty`、`hs_h1_no_gen` | H1-v1 写方满足充分条件的前提 |

### 8.1 `SelfDelim` 的逻辑地位（HS-F01）

`hs_h1_reduction` 证明的是单向蕴含：

$$\mathrm{SelfDelim}(W)\land\mathrm{NonEmptyW}(W)\Longrightarrow\mathrm{HSNo}(W)$$

逆命题没有证明，HS 也不打算专门研究它。两者的量化范围不同：`SelfDelim` 对写入之后的**任意**字节量化，而 `HSNo` 只涉及研究域中能产生的执行，也就是写入之后跟着的是同一发送方的其他合规写入。所以，即使将来某个发送方类上 `SelfDelim` 证不出来，甚至被反例否定，也不能据此判定 HSYes：反例中的后缀未必能由合规执行产生，那时仍要在研究域内单独判定。

证明没有用到方法、目标、内容是否保持，只用到剩余字节相同。这与 SD 1.0 的 `ChainSmuggling` 只看边界一致；内容层面的完整性（`RequestIntegrity`）不在目标谓词 S 中。

## 9. 剩余证明义务

| 编号 | 义务 | 为什么需要 | 下一步 |
| --- | --- | --- | --- |
| HS-O1（P0） | 完整 RFC 9112 请求发送方关系满足 `SelfDelim`，或直接在扩展域上证明 `HSNo` | H1-v1 只取规范写法；RFC 允许而尚未覆盖的写法见第 9.1 节的 PERMITTED 与 PARTIAL 项 | HS-II-A：形式化发送方关系 `RfcSends` |
| HS-O2（P0） | RFC MUST 级的读方在合规写方的字节流上，接受都落在 `Allowed` 内 | `Allowed` 比 MUST 级更严（PS29 的文本证据），一般读方未必在其中；但 HS 只需要合规写方字节流上的接受，比 PS-Open-01 窄 | HS-II：在 `RfcSends` 的输出上证明“MUST 级读法的接受唯一确定剩余字节” |
| HS-O3（P0） | 执行模型：Expect 与提前响应、读方中途停止并复用连接、101 与 CONNECT、关闭与重开 | H1-v1 中读方只能整条取出或停下；PS 已表明 Expect 场景下按原文 #82 的保证不是内在的 | HS-III：把这些步骤加入执行模型，逐项判断标准是否排除边界不一致 |
| HS-O4（P1） | 链上各跳的衔接：中间节点的转发输出落在合规写出类内 | SD 1.0 的 `ChainSmuggling` 是逐跳的：只要每一跳都在证明域内，有限链上的 NO 自然成立。全体参与者合规时，中间节点作为发送方也受 HS-O1 的发送方关系约束，所以这一项很可能不是独立前提。来源保持、内容保持、转发单射等更强的性质属于 `RequestIntegrity`，不在 HS 的目标谓词内，不扩大 HS 的任务 | 先在 HS-O1 完成后确认中间节点的输出落在 `RfcSends` 内；不单独开展转发链研究 |
| HS-O5（P0） | 观察映射中 `ce = me`、锚点取在取出开始处，以及函数式读方对带状态读方的覆盖（第 6.1 节） | RFC 9112 §2.2 禁止 HTTP/1.1 用户代理在请求前后多发 CRLF，所以合规发送方不产生空行；读方跳过空行是接收方容错，只在不合规输入上起作用，不影响 H1-v1。π 相对完整 HTTP 语义的忠实性仍然开放 | HS-II-A 与发送方关系同步审查 |

### 9.1 RFC 9112 请求发送方覆盖清单（HS-F02）

类别：COVERED（当前语义完整覆盖）、PARTIAL（覆盖部分情况）、PERMITTED（RFC 允许但尚未覆盖）、FORBIDDEN（对该发送角色明确禁止）、RECEIVER_ONLY（只是接收方容错）、OUT_OF_SCOPE（不属于本阶段的版本或角色）。这是 HS-I 的初步分类，HS11、HS12 逐条核对。

| 项目 | RFC 依据 | 类别 | 说明 |
| --- | --- | --- | --- |
| 请求行各部分之间恰好一个 SP | RFC 9112 §3 的 ABNF | COVERED | 文法只允许单个 SP；多个空白是接收方容错（§3），属于 RECEIVER_ONLY |
| 方法为任意 token | RFC 9112 §3.1、RFC 9110 §9 | COVERED | `qser_ok` 检查 `method_r` |
| origin-form、absolute-form、asterisk-form | RFC 9112 §3.2 | PARTIAL | `qser_ok` 检查 `request_target` 与 `target_ok strict`，具体覆盖哪些形式留给 HS12 核对 |
| authority-form 与 CONNECT | RFC 9112 §3.2.3、RFC 9110 §9.3.6 | OUT_OF_SCOPE | CONNECT 之后是隧道数据，归入执行模型（HS-O3） |
| 版本 HTTP/1.1 | RFC 9112 §2.3 | COVERED | |
| HTTP/1.0 发送方 | RFC 9112 附录 C 等 | OUT_OF_SCOPE | 单独登记为 HS-O1b，不改变 HTTP/1.1 主命题的范围 |
| 字段名任意大小写 | RFC 9110 §5.1 | COVERED | `field_ok` 只检查 `field_name` 文法 |
| 字段值两侧的 OWS | RFC 9112 §5.1、RFC 9110 §5.6.3 | PERMITTED | `field_ok` 要求值两侧无空白 |
| 字段值内部的字符 | RFC 9110 §5.5 | PARTIAL | `field_line_rest` 的文法范围，HS12 核对与 `field-value` 的差别 |
| 字段名与冒号之间的空白 | RFC 9112 §5.1 | FORBIDDEN | 文法不允许 |
| obs-fold | RFC 9112 §5.2 | FORBIDDEN | 发送方 MUST NOT 生成；接收方的展开是 RECEIVER_ONLY |
| 裸 CR、裸 LF 作行结束 | RFC 9112 §2.2 | FORBIDDEN | 接收方可以把 LF 认作行结束，属于 RECEIVER_ONLY |
| 请求前后多发 CRLF | RFC 9112 §2.2 | FORBIDDEN | HTTP/1.1 用户代理 MUST NOT 生成；服务器忽略请求行前的空行是 RECEIVER_ONLY。HS-I 报告曾把它误列为 RFC 允许的写法，已更正 |
| Content-Length 分帧，值等于内容长度 | RFC 9110 §8.6、RFC 9112 §6.2 | COVERED | 字段列表任意，只要恰好一个值且等于长度；文法允许的前导零也在内 |
| 无内容时不发 Content-Length | RFC 9112 §6.3 | COVERED | |
| 同时发送 Content-Length 与 Transfer-Encoding | RFC 9112 §6.2 | FORBIDDEN | |
| chunked 分帧，块长度的写法 | RFC 9112 §7.1 | COVERED | 块长度写法是参数 `hx`，任何满足 `hx_ok` 的写法（含前导零）都在内 |
| chunk 扩展 | RFC 9112 §7.1.1 | PERMITTED | `chunk_enc` 不写扩展 |
| trailer 字段 | RFC 9112 §7.1.2 | PARTIAL | `QChunk cs tr` 已允许满足 `field_ok` 的 trailer；trailer 中的 OWS 等与普通字段相同，未覆盖。HS-I 报告曾把 trailer 整体列为未覆盖，已更正 |
| chunked 之外的传输编码（如 gzip, chunked） | RFC 9112 §6.1、§7 | PERMITTED | `qfr_ok` 只允许恰好 `chunked` |
| 一条连接上连续发送多条请求（流水线） | RFC 9112 §9.3.2 | COVERED | 一跳的写入是任意有限列表 |
| Expect、Upgrade、提前响应后的行为、关闭与重开 | RFC 9110 §10.1.1、§7.8；RFC 9112 §9 | OUT_OF_SCOPE | 执行模型，HS-O3 |

HS-IV 到 HS-VI（HTTP/2、HTTP/3、跨版本转换）没有开始，H1 的结论不推广到它们。

## 10. 每轮必答的三个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在 HTTP/1.1 的 H1-v1 域（第 4 节：规范写法的合规发送方、接受落在 `Allowed` 内的任意接收方、一跳一条连接、任意有限条请求与任意有限跳数）上，每一跳满足请求边界完整性（`HopSI ∧ Exclusive`），因此 SD 1.0 意义下没有请求走私（`hs_h1_no`）。域非空，包含多请求、两种分帧的执行（`hs_h1_nonvacuous`）。另外证明了一个充分条件：对任何更大的发送方类，只要它满足 RFC 层引理 `SelfDelim` 且写入非空，答案就是 NO（`hs_h1_reduction`）。逆命题没有证明，`SelfDelim` 不成立也不推出 HSYes（第 8.1 节）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 9 节的 HS-O1 到 HS-O5。HS-O1、HS-O2 决定单条连接上的字节流层面能否把 H1-v1 的 NO 推广到完整 HTTP/1.1；HS-O3、HS-O4 决定完整执行与有限链。PS 留下的 Expect 线索（HS-O3）是目前已知最可能改变结论方向的地方，需要在模型中判定。
3. **是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** SD 1.0 不需要修订，本轮没有提出修订候选。HTTP 形式化语义方面，缺少一个完整的 RFC 9112 请求发送方关系：现有写方（`ser`、`qser`）都是规范写法，足以作为实例，但不足以代表全部合规发送方（HS-O1）。观察映射在空行处的锚点约定需要在 HS-II 复核（HS-O5）。

## 11. 复现

```sh
nix develop
dune build theories/HSMain.vo
scripts/check-hs.sh
```

## 12. 交叉评审与整改

评审结论：有条件通过，四项整改后合并，批准进入 HS-II-A（HS11–HS20）。

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| HS-F01 | 报告把 `SelfDelim` 写成与 NO 等价 | 改为充分条件；说明量化范围的差别，以及 `SelfDelim` 不成立不推出 HSYes（第 0、8.1、10 节） |
| HS-F02 | 发送方覆盖清单分类不准：请求前后的空行对 HTTP/1.1 用户代理是禁止的；trailer 已部分覆盖 | 按六类重新分类，HTTP/1.0 单独登记为 HS-O1b（第 9.1 节）；HS-O5 相应改写 |
| HS-F03 | `ce = me` 是建模选择；函数式读方不能直接代表带状态参与者 | 第 6.1 节分开函数式读方的覆盖、带状态读方的覆盖、非平凡性与忠实性 |
| HS-F04 | `check-hs.sh` 只看导入语句的第一行 | 改由 `scripts/hs-imports.py` 解析完整导入语句（去掉注释），`--self-test` 检查跨行与注释的用例，加入 `pr-check.py` 的 `static` 组 |

另据评审，HS-O4 降为 P1：SD 1.0 的 `ChainSmuggling` 是逐跳定义的，HS 围绕原始命题工作，不因 `RequestIntegrity` 需要的性质扩大任务。

