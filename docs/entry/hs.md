<!-- HTTP 标准安全性 HS：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1240 -->
- **HTTP 标准安全性 HS-I（HS01–HS10）。** HS 只问一件事：所有参与者都严格遵守 HTTP 标准时，是否仍可能发生 SD 1.0 意义下的请求走私（YES：∃τ∈H_RFC，ChainSmuggling(π(τ))；NO：对所有 τ 都不发生）。命题对任意研究域与观察映射写成 `HSMain.HSYes`、`HSMain.HSNo`，两者互斥（`HSMain.hs_no_iff`）。第一轮在 HTTP/1.1 的 H1-v1 域上得到 NO：发送方按规范写法写出合规请求（Content-Length 或 chunked 分帧），接收方的每个接受都落在 RFC 读方关系 `Allowed` 内，任意有限条请求、任意有限跳数，每一跳都满足 `HopSI` 与 `Exclusive`，所以没有 `ChainSmuggling`（`HSMain.hs_h1_no`）；域非空（`HSMain.hs_h1_nonvacuous`），观察映射不预设结论（`HSDomain.pi_can_violate`）。对任何更大的发送方类，RFC 层引理 `SelfDelim` 是 NO 的充分条件（`HSMain.hs_h1_reduction`），逆命题没有证明。完整 HTTP/1.1 的结论仍是 OPEN：规范写法之外的 RFC 发送方写法、MUST 级读方与 `Allowed` 的关系、Expect 与提前响应等执行步骤、链上各跳的衔接是剩余义务。不使用 Profile、TD 或实现模型，SD 1.0 未修改。见 [`hs-v1.md`](hs-v1.md)。

<!-- entry results-main 1241 -->
- **HTTP 标准安全性 HS-II-A（HS11–HS20）。** NO 推广到 H1-v2 域：发送方 `HSSend.RfcSends` 直接按 RFC 9112 文法定义，字段值与 trailer 两侧的 OWS、obs-text、每个 chunk 不同的块长写法与 chunk 扩展、任意 last-chunk、以 chunked 结尾的任意传输编码列表（如 `gzip, chunked`）与参数都在域内；读方仍是接受落在 `Allowed` 内的任意函数（`HSSend.hs_h1v2_no`）。`Allowed` 接受每个 H1-v2 写入，且每个接受都停在写入末尾（`HSSend.rfc_sends_allowed`、`HSSend.rfc_sends_accept_unique`）；H1-v1 嵌入 H1-v2，字节不变，H1-v2 的字节语言严格更大（`HSSend.of_qw_bytes`、`HSSend.h1v2_bytes_strictly_larger`）。闭合的是 `RfcSends` 域上的安全性；完整 HTTP/1.1 仍是 OPEN，剩下 RFC 合规发送方被 `RfcSends` 覆盖（HS-O1c）、`theories/Grammar.v` 与 RFC ABNF 的对应（HS-O6）、RFC 合规接收方在合规报文流上的接受边界正确（HS-O2）、执行步骤（HS-O3）。见 [`hs-ii-a-v1.md`](hs-ii-a-v1.md)。

<!-- entry results-proved 1400 -->
- HS04–HS09（HS-I）：合规 HTTP/1.1 一跳的定义与到 SD 1.0 载体的观察映射；`Allowed` 接受在合规写入末尾停下；合规一跳的边界完整性；H1-v1 域上的 NO 与非空性；任意发送方类上 NO 的充分条件 `SelfDelim`。全部不含公理。

<!-- entry results-proved 1401 -->
- HS13–HS19（HS-II-A）：按 RFC 9112 文法定义的请求发送方关系 `RfcSends`；它的写入被一个 RFC profile 读回、被 `Allowed` 接受且所有接受停在写入末尾；`SelfDelim` 与 H1-v2 域上的 NO；H1-v1 嵌入 H1-v2。全部不含公理。

<!-- entry roadmap-done 2040 -->
| HTTP 标准安全性 HS-I（HS01–HS10） | 交叉评审有条件通过，HS-F01–F04 已整改：现有语义盘点、RFC 对应、PS 审计、合规执行定义、观察映射与忠实性、Rocq 目标命题、非空性、H1-v1 上的 NO 与充分条件、发送方覆盖清单、剩余义务 HS-O1–HS-O5；`scripts/check-hs.sh` | [`hs-v1.md`](hs-v1.md) |

<!-- entry roadmap-done 2041 -->
| HTTP 标准安全性 HS-II-A（HS11–HS20） | RFC 9112 发送方覆盖清单（含规范强度与“超集”项）、H1-v1 写方的覆盖审计、`RfcSends`、H1-v1 与 H1-v2 的对应、`Allowed` 在扩展域上的接受与唯一性、π 的忠实性、H1-v2 上的 `SelfDelim` 与 NO、剩余义务 HS-O1–HS-O6；交叉评审有条件通过，HS-F05–F09 已整改 | [`hs-ii-a-v1.md`](hs-ii-a-v1.md) |

<!-- entry limitations-scope 3430 -->
- **HTTP 标准安全性（HS-I、HS-II-A）**：NO 在 H1-v2 域上成立。发送方 `RfcSends` 按 RFC 文法定义，不含 CONNECT 与 HTTP/1.0；RFC 合规发送方是否都被它覆盖没有证明（HS-O1c），它所依据的 `theories/Grammar.v` 规则与 RFC ABNF 的对应是信任基础（HS-O6）；读方关系是 `Allowed`，RFC 合规接收方在合规报文流上的每次完整接受是否边界正确没有证明（HS-O2）；执行模型是一跳一条连接、读方整条取出或停下，不含 Expect、提前响应、中途停止后复用、协议升级与重开；链上各跳相互独立。读方是函数式的，带状态读方的覆盖与 π 对完整 HTTP 语义的忠实性开放。HTTP/2、HTTP/3 与跨版本转换没有开始。见 [`hs-ii-a-v1.md`](hs-ii-a-v1.md) 第 9 节。

<!-- entry architecture-relations 7060 -->
| RFC 读方关系 `Allowed` + RFC 写方 → SD 1.0 边界（HS-I） | 已证（H1-v2 域）：`HSDomain.allowed_on_write`、`HSDomain.pi_boundary`、`HSMain.hs_h1_reduction`、`HSSend.rfc_sends_selfdelim`、`HSSend.hs_h1v2_no` | `theories/HSDomain.v`、`theories/HSMain.v`、`theories/HSSend.v` | MUST 级读方（HS-O2）、文法与 RFC ABNF 的对应（HS-O6）、执行步骤（HS-O3） |

<!-- entry architecture-graph 2500 -->
    HS["HTTP 标准安全性 HS<br/>H_RFC、π、HSYes/HSNo"] -->|已证：hs_h1v2_no（H1-v2 域）、hs_h1_reduction| H
    A -->|复用：Allowed、req_unique、qser_roundtrip| HS

<!-- entry guide-paths 8400 -->

### HTTP 标准安全性 HS

<!-- entry guide-paths 8410 -->

1. [`hs-v1.md`](hs-v1.md)：HS-I 报告。第 0 节是结论，第 4 节是合规执行的定义与四类条件的区分，第 9 节是剩余义务，第 10 节回答每轮的三个问题。定理从 `theories/HSDomain.v` 的 `WriterCompliant`、`ReaderCompliant`、`pi` 读起，再读 `theories/HSMain.v` 的 `HSNo`、`hs_h1_no` 与 `hs_h1_reduction`。
2. [`hs-ii-a-v1.md`](hs-ii-a-v1.md)：HS-II-A 报告。第 1 节是 RFC 9112 发送方覆盖清单，第 3 节是 `RfcSends` 的四类条件，第 9 节是剩余义务。定理从 `theories/HSSend.v` 的 `RfcSends`、`selfdelim_of_req`、`hs_h1v2_no` 读起。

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
