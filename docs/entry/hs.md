<!-- HTTP 标准安全性 HS：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1240 -->
- **HTTP 标准安全性 HS-I（HS01–HS10）。** HS 只问一件事：所有参与者都严格遵守 HTTP 标准时，是否仍可能发生 SD 1.0 意义下的请求走私（YES：∃τ∈H_RFC，ChainSmuggling(π(τ))；NO：对所有 τ 都不发生）。命题对任意研究域与观察映射写成 `HSMain.HSYes`、`HSMain.HSNo`，两者互斥（`HSMain.hs_no_iff`）。第一轮在 HTTP/1.1 的 H1-v1 域上得到 NO：发送方按规范写法写出合规请求（Content-Length 或 chunked 分帧），接收方的每个接受都落在 RFC 读方关系 `Allowed` 内，任意有限条请求、任意有限跳数，每一跳都满足 `HopSI` 与 `Exclusive`，所以没有 `ChainSmuggling`（`HSMain.hs_h1_no`）；域非空（`HSMain.hs_h1_nonvacuous`），观察映射不预设结论（`HSDomain.pi_can_violate`）。对任何更大的发送方类，RFC 层引理 `SelfDelim` 是 NO 的充分条件（`HSMain.hs_h1_reduction`），逆命题没有证明。完整 HTTP/1.1 的结论仍是 OPEN：规范写法之外的 RFC 发送方写法、MUST 级读方与 `Allowed` 的关系、Expect 与提前响应等执行步骤、链上各跳的衔接是剩余义务。不使用 Profile、TD 或实现模型，SD 1.0 未修改。见 [`hs-v1.md`](hs-v1.md)。

<!-- entry results-main 1241 -->
- **HTTP 标准安全性 HS-II-A（HS11–HS20）。** NO 推广到 H1-v2 域：发送方 `HSSend.RfcSends` 直接按 RFC 9112 文法定义，字段值与 trailer 两侧的 OWS、obs-text、每个 chunk 不同的块长写法与 chunk 扩展、任意 last-chunk、以 chunked 结尾的任意传输编码列表（如 `gzip, chunked`）与参数都在域内；读方仍是接受落在 `Allowed` 内的任意函数（`HSSend.hs_h1v2_no`）。`Allowed` 接受每个 H1-v2 写入，且每个接受都停在写入末尾（`HSSend.rfc_sends_allowed`、`HSSend.rfc_sends_accept_unique`）；H1-v1 嵌入 H1-v2，字节不变，H1-v2 的字节语言严格更大（`HSSend.of_qw_bytes`、`HSSend.h1v2_bytes_strictly_larger`）。闭合的是 `RfcSends` 域上的安全性；完整 HTTP/1.1 仍是 OPEN，剩下 RFC 合规发送方被 `RfcSends` 覆盖（HS-O1c）、`theories/Grammar.v` 与 RFC ABNF 的对应（HS-O6）、RFC 合规接收方在合规报文流上的接受边界正确（HS-O2）、执行步骤（HS-O3）。见 [`hs-ii-a-v1.md`](hs-ii-a-v1.md)。

<!-- entry results-main 1242 -->
- **HTTP 标准安全性 HS-II-B（HS21–HS30）。** 规范覆盖与接收方义务两侧都有了可证的陈述。发送方：`HSSpec.SpecSends` 在字节上按 RFC 9112 §2.1、§5.1、§6.3、§7.1 写出规范发送方（字段行是整行一条文法规则，chunked 正文是逐行的字节关系），并证明每条这样的报文都是 H1-v2 的写入（`HSSpec.spec_sends_covered`），于是 H1-v2 的 NO 适用于它（HS-O1c 在这套描述上闭合）。接收方：`HSSpec.RfcFramesOn` 把 §2.1、§2.2、§5.1、§6.3 的分帧义务写成字节层条件，不提 `Allowed` 也不提 Profile，不约束接收方上交的正文表示，也只在规范发送方产生的报文流上要求（较强的 `HSSpec.RfcReads` 蕴含它）；满足义务的接收方在规范报文流上的每次完整接受都在报文末尾停下（`HSSpec.spec_end_framed`、`HSSpec.spec_end`，HS-O2 在这套义务上闭合）。由此得到 H1-v3 域（规范发送方 × 义务接收方）上的 NO（`HSSpec.hs_h1v3_no`），证明路径不经过 `Allowed`，域非空（`hs_h1v3_nonvacuous`）。`theories/Grammar.v` 对 RFC ABNF 的逐条审计没有发现模型比标准窄的地方（HS-O6 部分闭合，仍是人工对照）。新增两项义务：容错解析在合规报文流上是否改变分帧（HS-O7），profile 接收方满足义务的桥接（HS-O8）。见 [`hs-ii-b-v1.md`](hs-ii-b-v1.md)。

<!-- entry results-proved 1400 -->
- HS04–HS09（HS-I）：合规 HTTP/1.1 一跳的定义与到 SD 1.0 载体的观察映射；`Allowed` 接受在合规写入末尾停下；合规一跳的边界完整性；H1-v1 域上的 NO 与非空性；任意发送方类上 NO 的充分条件 `SelfDelim`。全部不含公理。

<!-- entry results-proved 1401 -->
- HS13–HS19（HS-II-A）：按 RFC 9112 文法定义的请求发送方关系 `RfcSends`；它的写入被一个 RFC profile 读回、被 `Allowed` 接受且所有接受停在写入末尾；`SelfDelim` 与 H1-v2 域上的 NO；H1-v1 嵌入 H1-v2。全部不含公理。

<!-- entry results-proved 1402 -->
- HS21–HS29（HS-II-B）：字节层的规范发送方 `SpecSends` 与它被 `RfcSends` 覆盖；RFC 接收方分帧义务 `RfcReads` 与只在规范报文流上要求的较弱义务 `RfcFramesOn`；头部各行与报文结束位置的唯一性；H1-v3 域上的 NO 与非空性；块长行切分与 chunked 正文前缀唯一性。全部不含公理。

<!-- entry roadmap-done 2040 -->
| HTTP 标准安全性 HS-I（HS01–HS10） | 交叉评审有条件通过，HS-F01–F04 已整改：现有语义盘点、RFC 对应、PS 审计、合规执行定义、观察映射与忠实性、Rocq 目标命题、非空性、H1-v1 上的 NO 与充分条件、发送方覆盖清单、剩余义务 HS-O1–HS-O5；`scripts/check-hs.sh` | [`hs-v1.md`](hs-v1.md) |

<!-- entry roadmap-done 2041 -->
| HTTP 标准安全性 HS-II-A（HS11–HS20） | RFC 9112 发送方覆盖清单（含规范强度与“超集”项）、H1-v1 写方的覆盖审计、`RfcSends`、H1-v1 与 H1-v2 的对应、`Allowed` 在扩展域上的接受与唯一性、π 的忠实性、H1-v2 上的 `SelfDelim` 与 NO、剩余义务 HS-O1–HS-O6；交叉评审有条件通过，HS-F05–F09 已整改 | [`hs-ii-a-v1.md`](hs-ii-a-v1.md) |

<!-- entry roadmap-done 2042 -->
| HTTP 标准安全性 HS-II-B（HS21–HS30） | RFC 9110/9112 分帧条款清单（发送方与接收方两侧）、`theories/Grammar.v` 对 RFC ABNF 的逐条审计与四类区分、字节层规范发送方 `SpecSends`、覆盖定理、接收方分帧义务 `RfcReads` 与 `RfcFramesOn`、头部与报文结束位置的边界正确性、H1-v3 上的 NO 与非空性、新增义务 HS-O7–HS-O8；`scripts/check-hs.sh` | [`hs-ii-b-v1.md`](hs-ii-b-v1.md) |

<!-- entry limitations-scope 3430 -->
- **HTTP 标准安全性（HS-I、HS-II-A、HS-II-B）**：NO 在 H1-v2 域与 H1-v3 域上成立。H1-v3 的发送方是字节层的规范发送方 `SpecSends`，它被 `RfcSends` 覆盖已证明；接收方是在规范报文流上满足 RFC 9112 §2.1、§2.2、§5.1、§6.3 分帧义务（`HSSpec.RfcFramesOn`）的任意函数，它上交的正文表示与它在研究域之外的行为都不受约束，边界正确性已证明。仍然信任的是：`theories/Grammar.v` 的规则就是 RFC 的 ABNF（HS-O6，人工审计，没有发现模型比标准窄之处）、条款清单没有漏掉与边界有关的 MUST、π 的约定忠实。已知比标准窄的地方（人工审计识别出的清单，未证明穷尽）：合规报文流上的分帧义务要求 CRLF 分解，容错解析（§2.2 的裸 LF、请求行内多余空白、obs-fold、CTL）在域内是否读出别的分帧还没有判断（HS-O7）；发送方一侧的 target 判定取 `Spec.strict`；基于 profile 的接收方是否满足这些义务还没有证明（HS-O8），所以非空性见证用的是只认识一条报文的接收方。发送方不含 CONNECT 与 HTTP/1.0；执行模型是一跳一条连接、读方整条取出或停下，不含 Expect、提前响应、中途停止后复用、协议升级与重开；链上各跳相互独立。读方是函数式的，带状态读方的覆盖与 π 对完整 HTTP 语义的忠实性开放。HTTP/2、HTTP/3 与跨版本转换没有开始。见 [`hs-ii-b-v1.md`](hs-ii-b-v1.md) 第 9 节。

<!-- entry architecture-relations 7060 -->
| RFC 读方关系 `Allowed` + RFC 写方 → SD 1.0 边界（HS-I） | 已证（H1-v2 域）：`HSDomain.allowed_on_write`、`HSDomain.pi_boundary`、`HSMain.hs_h1_reduction`、`HSSend.rfc_sends_selfdelim`、`HSSend.hs_h1v2_no` | `theories/HSDomain.v`、`theories/HSMain.v`、`theories/HSSend.v` | MUST 级读方（HS-O2）、文法与 RFC ABNF 的对应（HS-O6）、执行步骤（HS-O3） |
| RFC 文法（字节层规范发送方与接收方义务）→ SD 1.0 边界（HS-II-B） | 已证（H1-v3 域）：`HSSpec.spec_sends_covered`、`HSSpec.spec_end_framed`、`HSSpec.spec_end`、`HSSpec.hs_reduction_reader`、`HSSpec.hs_h1v3_no` | `theories/HSSpec.v` | 容错解析在合规报文流上是否改变分帧（HS-O7）、profile 接收方满足义务（HS-O8）、文法与 RFC ABNF 的对应（HS-O6） |

<!-- entry architecture-graph 2500 -->
    HS["HTTP 标准安全性 HS<br/>H_RFC、π、HSYes/HSNo"] -->|已证：hs_h1v2_no（H1-v2 域）、hs_h1_reduction| H
    A -->|复用：Allowed、req_unique、qser_roundtrip| HS

<!-- entry guide-paths 8400 -->

### HTTP 标准安全性 HS

<!-- entry guide-paths 8410 -->

1. [`hs-v1.md`](hs-v1.md)：HS-I 报告。第 0 节是结论，第 4 节是合规执行的定义与四类条件的区分，第 9 节是剩余义务，第 10 节回答每轮的三个问题。定理从 `theories/HSDomain.v` 的 `WriterCompliant`、`ReaderCompliant`、`pi` 读起，再读 `theories/HSMain.v` 的 `HSNo`、`hs_h1_no` 与 `hs_h1_reduction`。
2. [`hs-ii-a-v1.md`](hs-ii-a-v1.md)：HS-II-A 报告。第 1 节是 RFC 9112 发送方覆盖清单，第 3 节是 `RfcSends` 的四类条件，第 9 节是剩余义务。定理从 `theories/HSSend.v` 的 `RfcSends`、`selfdelim_of_req`、`hs_h1v2_no` 读起。
3. [`hs-ii-b-v1.md`](hs-ii-b-v1.md)：HS-II-B 报告。第 2 节是 `theories/Grammar.v` 对 RFC ABNF 的逐条审计，第 4、6 节是字节层的规范发送方与接收方义务，第 9 节是剩余义务与可信假设清单。定理从 `theories/HSSpec.v` 的 `SpecSends`、`RfcFramesOn`、`spec_sends_covered`、`spec_end`、`hs_h1v3_no` 读起；第 12 节是交叉评审 HS-F10–F13 的整改。

<!-- entry theorems-lines 3520 -->

## HTTP 标准安全性 HS-I（HS01–HS10）

见 [`hs-v1.md`](hs-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSMain.hs_no_iff`、`HSMain.hs_no_of_boundary` | 对任意研究域与观察映射，NO 等价于非 YES；每个合规执行有 `ChainBoundary` 时为 NO | — |
| `HSDomain.allowed_on_write`、`HSDomain.reader_faithful` | 合规写入后接任意字节，`Allowed` 的任何接受在写入末尾停下并取出写入的请求；合规读方是忠实读方 | 写入满足 `qw_ok` |
| `HSDomain.spec_reader_compliant` | RFC 读法选择都是合规读方 | `ws_colon = false` |
| `HSDomain.pi_reader_is_run`、`HSDomain.pi_can_violate` | 观察映射只读执行本身；对不合规读方会报告 `BoundaryViolation` | 反例为具体实例 |
| `HSDomain.pi_boundary`、`HSDomain.pi_no_violation` | 合规一跳满足 `HopSI` 与 `Exclusive`，没有 `BoundaryViolation` | 写方 `qw_ok`，读方接受在 `Allowed` 内 |
| `HSMain.hs_h1_boundary`、`HSMain.hs_h1_no`、`HSMain.hs_h1_not_yes` | H1-v1 域上每个合规执行有 `ChainBoundary`，答案为 NO | H1-v1 域 |
| `HSMain.hs_h1_nonvacuous` | 两跳、每跳两条请求（一条 chunked）的合规执行，读方取出两条且无走私 | 具体实例 |
| `HSMain.hs_h1_reduction`、`HSMain.qw_selfdelim`、`HSMain.hs_h1_no_gen` | 任意发送方类满足 `SelfDelim` 与非空时为 NO（充分条件，逆命题未证）；H1-v1 写方满足 | `SelfDelim`、非空 |

## HTTP 标准安全性 HS-II-A（HS11–HS20）

见 [`hs-ii-a-v1.md`](hs-ii-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSSend.selfdelim_of_req` | 某个 RFC profile 以正确的剩余字节读回每个写入时，写方类满足 `SelfDelim` | — |
| `HSSend.xchunks_roundtrip`、`HSSend.rfc_sends_roundtrip` | 按 RFC 文法写出的 chunked 内容与整个 H1-v2 写入被读回，剩余字节恰好是后缀 | `RfcSends` |
| `HSSend.rfc_sends_allowed`、`HSSend.rfc_sends_accept_unique` | `Allowed` 接受每个 H1-v2 写入；每个接受读出写入的请求并停在写入末尾 | `RfcSends` |
| `HSSend.xw_ext_strict_rejects` | 严格读法对 `gzip, chunked` 的写入回复 501 | 具体实例 |
| `HSSend.rfc_sends_selfdelim`、`HSSend.rfc_sends_nonempty`、`HSSend.hs_h1v2_no`、`HSSend.hs_h1v2_not_yes` | H1-v2 域上的 `SelfDelim`、非空与 NO | H1-v2 域 |
| `HSSend.of_qw_bytes`、`HSSend.of_xw_sends`、`HSSend.of_qw_sends`、`HSSend.h1v1_bytes_in_h1v2` | H1-v1 与 OWS 中间层在 H1-v2 内，字节不变 | — |
| `HSSend.h1v2_strictly_larger`、`HSSend.h1v2_bytes_strictly_larger` | H1-v2 作为结构化发送方域、也作为字节语言严格更大 | 具体实例 |
| `HSSend.hs_h1v2c_nonvacuous` | 只用 chunked、含块长 `002`、扩展、last-chunk `00`、带 OWS 的 Host 与 trailer 的两跳合规执行，严格读法取出两条且无走私 | 具体实例 |
| `HSSend.hs_h1v2x_nonvacuous` | 同上但声明 `gzip, chunked`：分帧层见证，内容不是 gzip 数据 | 具体实例 |

## HTTP 标准安全性 HS-II-B（HS21–HS30）

见 [`hs-ii-b-v1.md`](hs-ii-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HSSpec.field_line_split`、`HSSpec.lines_fields` | 字段行在首个冒号处切开，得到的字段对满足 `xfield_ok`，重新序列化就是原行 | 行匹配 `field_line` |
| `HSSpec.hdline_inj`、`HSSpec.hdlines_inj` | 不含 LF、以 CRLF 结束的行终点唯一；到第一个空行为止的各行唯一确定 | 各行非空且不含 LF |
| `HSSpec.size_ext_split`、`HSSpec.cbody_unique` | 块长行的切分唯一；chunked 正文的内容、trailer 与终点唯一 | `CBody` |
| `HSSpec.spec_sends_covered` | 每个规范发送方报文都是 H1-v2（`RfcSends`）的写入，字节相同 | `SpecSends` |
| `HSSpec.rfc_reads_frames` | 强义务 `RfcReads` 蕴含只在给定输入集上要求、且不绑定正文表示的弱义务 `RfcFramesOn` | `RfcReads` |
| `HSSpec.spec_end_framed`、`HSSpec.spec_end` | 满足 RFC 分帧义务的接收方在规范报文后接任意字节时，每次接受都在报文末尾停下 | `SpecSends`、`RfcFramesOn` |
| `HSSpec.hs_reduction_reader` | 写入非空、接收方空输入不取请求且在写入末尾停下时，该域上为 NO（不经过 `Allowed`） | 三条前提 |
| `HSSpec.hs_h1v3_no`、`hs_h1v3_not_yes` | H1-v3 域（规范发送方 × 义务接收方）上的 NO | H1-v3 域 |
| `HSSpec.hs_h1v3_nonvacuous` | 两跳、每跳两条 GET 的合规执行，接收方取出两条且无走私 | 具体实例 |
