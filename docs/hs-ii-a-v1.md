# HS-II-A：H1-v2，按 RFC 9112 定义的发送方关系与扩展域上的 NO（HS11–HS20）

本轮问题：H1-v1 已经证明的 NO（`docs/hs-v1.md`），能否推广到更完整的 RFC 9112 合规请求报文域？

Rocq 文件是 `theories/HSSend.v`。HS 三个文件<!-- hs-count: HSDomain HSMain HSSend = 80 -->共有 80 条定理、引理与推论，其中 `HSSend` 有 44 条。全部在全局上下文下闭合（`scripts/check-hs.sh`）。`HSSend` 只导入 RFC 层、RFC 写方、冻结的 SD 载体和 `HSDomain`、`HSMain`，没有 Profile v1–v3、TD、PC 或实现模型（`scripts/hs-imports.py`）。SD 1.0 没有修改。

## 0. 结论

| 项目 | 结论 |
| --- | --- |
| 本轮证明的性质 | 在 H1-v2 域上答案是 **NO**（`HSSend.hs_h1v2_no`、`hs_h1v2_not_yes`）。H1-v2 的发送方 `RfcSends` 直接取自 RFC 9112 的文法：字段行两侧可以有 OWS，trailer 行也可以；每个 chunk 的块长写法可以不同，可以带前导零和 chunk 扩展；last-chunk 可以是任意个 `0` 加扩展；Transfer-Encoding 可以是以 chunked 结尾的任意传输编码列表（例如 `gzip, chunked`），可以带参数。读方仍是接受落在 `Allowed` 内的任意函数。请求条数与跳数都任意 |
| 与 H1-v1 的关系 | H1-v1 的写入都在 H1-v2 里，字节不变（`of_qw_bytes`、`of_qw_sends`）。H1-v2 严格更大（`h1v2_strictly_larger`）。域非空，包含 `gzip, chunked`、块长 `002`、扩展、last-chunk `00` 和带 OWS 的 trailer 的执行（`hs_h1v2x_nonvacuous`） |
| 读方一侧（HS16） | `Allowed` 接受每个 H1-v2 写入（`rfc_sends_allowed`）。`Allowed` 的每个接受都读出写入的请求，并在写入末尾停下（`rfc_sends_accept_unique`）。严格读法会拒绝其中一些写入（501，`xw_ext_strict_rejects`），这也是 RFC 允许的选择，不取出请求 |
| HTTP/1.1 全标准 | 仍是 **OPEN**。在本轮范围（HTTP/1.1 请求报文的字节层面，不含 CONNECT）内，HS-O1 基本闭合，剩下的是 `Grammar.v` 与 RFC ABNF 的对应（HS-O6）。HS-O2（MUST 级读方）范围缩小了，但仍然开放。HS-O3（执行步骤）没有动。见第 9 节 |
| SD 1.0 | 未修改，没有提出修订候选 |

## 1. HS11：RFC 9112 请求发送方的规范覆盖清单

角色是 HTTP/1.1 客户端，也包括转发请求的中间节点，它们在下一跳上同样是发送方。强度按 RFC 原文给出。类别沿用 HS-I（第 9.1 节）的六类，另加一类“超集”：RFC 禁止，但 `RfcSends` 没有排除。这类写法在 `RfcSends` 里，所以 NO 对它们同样成立；这样做是放宽，不是强化。

| 项目 | RFC 依据 | 强度 | 类别（H1-v1 → H1-v2） | 形式化 |
| --- | --- | --- | --- | --- |
| 生成的协议元素都符合 ABNF | RFC 9110 §2.2 | MUST | COVERED → COVERED | 每一部分都用 `Grammar.v` 的规则判定 |
| 请求行 `method SP request-target SP HTTP-version` | RFC 9112 §3 | 文法 | COVERED → COVERED | `method_r`、`request_target`，版本是 `HTTP/1.1` |
| 请求行内多余的空白 | RFC 9112 §3 | 只是读方可以容忍 | RECEIVER_ONLY | — |
| origin-form；向代理发送时用 absolute-form；只有 OPTIONS 用 asterisk-form | RFC 9112 §3.2.1、§3.2.2、§3.2.4 | MUST | PARTIAL → COVERED | `target_ok strict`：origin-form、absolute-form（http/https 的 host 非空、不带 userinfo）、OPTIONS 的 asterisk-form |
| http(s) URI 里的 userinfo；空 host | RFC 9110 §4.2.4、§4.2.1 | MUST NOT | FORBIDDEN | `target_ok strict` 排除 |
| authority-form 与 CONNECT | RFC 9112 §3.2.3 | — | OUT_OF_SCOPE | 隧道数据，属于 HS-O3 |
| 恰好一个 Host，值是 `uri-host [":" port]` | RFC 9112 §3.2 | MUST | COVERED → COVERED | `host_ok 1`；空值（target 没有 authority 时 MUST 发空值）也接受，已经用 `vm_compute` 核对 |
| Host 的值与 target 的 authority 相同 | RFC 9112 §3.2 | MUST | 超集 | 不影响分帧，`RfcSends` 没有要求 |
| 请求行与第一个字段之间的空白 | RFC 9112 §2.2 | MUST NOT | FORBIDDEN | 文法排除 |
| 请求前后多发 CRLF | RFC 9112 §2.2 | MUST NOT（HTTP/1.1 用户代理） | FORBIDDEN | 写入从方法开始 |
| 裸 CR，以裸 LF 作行结束 | RFC 9112 §2.2 | MUST NOT | FORBIDDEN | 文法排除 |
| 字段名任意大小写 | RFC 9110 §5.1 | 允许 | COVERED → COVERED | `field_name` |
| 字段名与冒号之间的空白 | RFC 9112 §5.1 | 文法不允许 | FORBIDDEN | — |
| 字段值两侧的 OWS（包括 HTAB、多个空白） | RFC 9112 §5.1、RFC 9110 §5.6.3 | 允许（SHOULD 只用单个 SP 或不用） | PERMITTED → **COVERED** | `xfield_ok`：冒号后面的原文匹配 `field_line_rest`，也就是 `OWS *field-content OWS` |
| 字段值里的 obs-text（0x80–0xFF） | RFC 9110 §5.5 | 文法允许 | PARTIAL → **COVERED** | `field_vchar` 包含 obs-text，已经用 `vm_compute` 核对 |
| 字段值里的 CR、LF、NUL 和其他 CTL | RFC 9110 §5.5 | 文法不允许 | FORBIDDEN | — |
| obs-fold | RFC 9112 §5.2 | MUST NOT | FORBIDDEN | 读方的展开是 RECEIVER_ONLY |
| 同名字段行的重复（只限列表字段） | RFC 9110 §5.3 | MUST NOT（非列表字段） | COVERED | 字段列表任意；Host 与 Content-Length 单独约束 |
| 列表中的空元素 | RFC 9110 §5.6.1.1 | MUST NOT | 超集 | `te_frames` 允许（`list_elems` 会丢掉空元素） |
| Content-Length：一个字段行，值是 `1*DIGIT`，等于内容长度 | RFC 9110 §8.6、§5.3，RFC 9112 §6.2 | MUST | COVERED → COVERED | `cl_ok`，包括前导零 |
| 没有内容时不发 Content-Length，或者发 0 | RFC 9112 §6.2、§6.3 | SHOULD NOT / 允许 | COVERED → COVERED | `XLen` 的两种情况 |
| Transfer-Encoding 与 Content-Length 同时出现 | RFC 9112 §6.2 | MUST NOT | FORBIDDEN | `te_frames` 要求没有 Content-Length |
| Transfer-Encoding 是 `#transfer-coding`，最后一个是 chunked | RFC 9112 §6.1 | MUST（有其他编码时以 chunked 收尾） | PARTIAL（只有 `chunked`）→ **COVERED** | `te_frames`：元素都匹配 `transfer_coding`，最后的编码名是 chunked |
| chunked 之外的传输编码（gzip、deflate、扩展编码），以及传输编码参数 | RFC 9112 §6.1、§7、§7.2；RFC 9110 §10.1.4 | 允许（读方遇到 chunked 的参数、压缩编码的参数时 SHOULD 当作错误） | PERMITTED → **COVERED** | `te_frames`；读回用的 profile 是 `p_tc` |
| chunked 只用一次 | RFC 9112 §6.1 | MUST NOT 多次使用 | COVERED（新） | `te_once`，留在关系里，证明没有用到它 |
| 不确定服务器支持 HTTP/1.1 时不发 Transfer-Encoding | RFC 9112 §6.1 | MUST NOT | 超集 | 这依赖发送方知道什么，`RfcSends` 没有要求 |
| 块长写法（每个 chunk 可以不同，可以带前导零） | RFC 9112 §7.1 | 文法 | PARTIAL（每个大小只有一种写法）→ **COVERED** | `chunk3` 中的 `hs`：任何满足 `chunk_size`、值等于数据长度的写法 |
| chunk 扩展 | RFC 9112 §7.1.1 | 允许 | PERMITTED → **COVERED** | 每个 chunk 和 last-chunk 都可以带满足 `chunk_ext` 的扩展 |
| chunk 扩展里的 BWS | RFC 9110 §5.6.3 | MUST NOT | 超集 | `chunk_ext` 包含 BWS |
| last-chunk `1*("0")` | RFC 9112 §7.1 | 文法 | PARTIAL（只有 `0`）→ **COVERED** | `zs` 是任意 `zeros` |
| trailer 字段行（包括 OWS） | RFC 9112 §7.1.2 | 允许 | PARTIAL → **COVERED** | 与头部字段行用同一套文法，读出的值是 `trimf` |
| 只发定义允许出现在 trailer 中的字段 | RFC 9110 §6.5.1 | MUST NOT（否则） | 超集 | trailer 字段名任意 |
| 一条连接上连续发多条请求（流水线） | RFC 9112 §9.3.2 | MAY | COVERED | 一跳的写入是任意有限列表 |
| 发出 `Connection: close` 之后不再发请求；非幂等请求之后不流水线 | RFC 9112 §9.6、§9.3.2 | MUST NOT / SHOULD NOT | 超集 | 写入列表不受这条约束 |
| HTTP/1.0 发送方 | RFC 9112 附录 C | — | OUT_OF_SCOPE（HS-O1b） | 不改变 HTTP/1.1 主命题的范围 |
| Expect、Upgrade、提前响应之后的行为、关闭与重开 | RFC 9110 §10.1.1、§7.8；RFC 9112 §9 | — | OUT_OF_SCOPE（HS-O3） | 这些字段本身可以出现在写入里；对执行的影响不在字节层面的域内 |

所以在 HTTP/1.1 请求报文的字节层面，`RfcSends` 比 RFC 合规发送方关系窄的地方只有两处：HTTP/1.0 发送方和 CONNECT。它比 RFC 宽的地方，就是表中标为“超集”的几项。

## 2. HS12：`qw_ok`、`qser_ok`、`qfr_ok` 的实际覆盖

| 条件 | 实际要求 | 与 RFC 的差别 |
| --- | --- | --- |
| `qser_ok` | `method_r`、`request_target`、`target_ok strict`；每个字段 `field_ok`；`host_ok 1`；不是 CONNECT | `field_ok` 要求 `trim v = v`，所以排除了 OWS |
| `qfr_ok QLen` | 没有 Transfer-Encoding；`cl_ok` | 与 RFC 一致 |
| `qfr_ok (QChunk cs tr)` | Transfer-Encoding 的值恰好是 `[chunked]`；没有 Content-Length；trailer 满足 `field_ok` | 不允许其他编码、参数，也不允许把 `chunked` 写在多行里或写成 `Chunked` |
| `qser` 与 `chunk_enc` 的写法 | 块长取自函数 `hx`；不写扩展；last-chunk 是 `0` | 每个大小只有一种写法；空数据的 chunk 不写出 |

H1-v1 写方的语义覆盖在 HS-I 中已经核对过，这里核对的是它比 RFC 窄在哪里，结果就是第 1 节中由 PARTIAL 或 PERMITTED 改成 COVERED 的那几行。

## 3. HS13：扩展发送方关系 `RfcSends`

一次写入 `xwrite` 由方法、target、原文字段行 `fs`、分帧 `xfr` 和内容组成。`XLen` 按 Content-Length 分帧，或者没有内容。`XChunk cs zs le tr` 是 chunk 序列 `cs`（每个 chunk 是块长原文、扩展原文和数据组成的三元组）、last-chunk 的零串 `zs` 与扩展 `le`，以及原文 trailer 行 `tr`。写出的字节是

    method SP target SP "HTTP/1.1" CRLF *(name ":" raw CRLF) CRLF payload

字段行携带的字段是 `(name, trim raw)`，Host、Content-Length、Transfer-Encoding 的规则都按携带的字段判断，与 RFC 对字段值的定义一致，不看原文。

四类条件的区分：

| 类别 | 条目 |
| --- | --- |
| RFC 明确的义务 | 文法（请求行、字段行、chunk、last-chunk、trailer）；HTTP/1.1；`target_ok strict`；恰好一个合法 Host；Content-Length 的形式与值；Transfer-Encoding 以 chunked 结尾，且不与 Content-Length 同时出现；chunked 只用一次 |
| RFC 明确允许的选择 | OWS；obs-text；块长写法；chunk 扩展；last-chunk 的零的个数；其他传输编码与参数；字段顺序与列表字段的重复；没有内容时 Content-Length 的有无；流水线 |
| 形式化引入的建模假设 | 不含 CONNECT；不含 HTTP/1.0；一跳一条连接，写方写出完整请求；`Grammar.v` 的规则就是 RFC 的 ABNF（HS-O6） |
| 为完成证明额外要求的条件 | 没有。`te_once` 是 RFC 的义务，证明没有用到它。第 1 节的“超集”项是对 RFC 的放宽，不是额外要求 |

## 4. HS14：H1-v1 与 H1-v2 的对应

- `of_qw` 把 H1-v1 的写入翻译成 H1-v2 的写入：每个非空 chunk 的块长写成 `qw_hx` 给出的写法，扩展为空，last-chunk 是 `0`。
- `of_qw_bytes`：翻译前后字节完全相同。前提只有一个：`qser` 不写空数据的 chunk，翻译时把它们滤掉（`of_chunks`）。
- `of_xw_sends`：中间层 `xw_ok`（只放宽 OWS，交接时完成的第一步）的写入都在 `RfcSends` 中，读出的请求相同。`of_qw_sends`：H1-v1 的写入都在 `RfcSends` 中（经过 `h1v1_in_h1v2`）。
- `h1v2_strictly_larger`：`xw_ext`（`gzip, chunked`，带 OWS 的 Host）在 `RfcSends` 中，但不是任何 `xw_ok` 写入的翻译。

## 5. HS15：报文非空

`rfc_sends_nonempty`：每个 H1-v2 写入的长度都大于 0（请求行里至少有一个 SP）。`hs_h1_reduction` 需要它。

## 6. HS16：`Allowed` 与 RFC 接收方在扩展域上的对应

- `rfc_sends_roundtrip`：读回用的 profile 是 `p_tc`。它就是 `strict`，只是在三个选择点（`other_codings`、`chunked_params`、`comp_params`）上都选择接受。在写入后面接任何字节，`p_tc` 都能读出写入的请求，剩余字节恰好是后面接的部分。
- `rfc_sends_allowed`：所以 `Allowed` 接受每个 H1-v2 写入。`Allowed` 没有把任何 RFC 合规请求整体排除在外。
- `rfc_sends_accept_unique`：`Allowed` 的任何接受，读出的请求都与写入的请求相同（只差字段值中 SP 串的长度），并且停在写入末尾（`req_unique`）。
- `xw_ext_strict_rejects`：同一个写入，严格读法回复 501。这是 RFC 允许的读方选择（RFC 9112 §6.1，不认识的传输编码 SHOULD 回 501），不会取出请求。所以“合规写入”与“每个合规读方都接受”是两回事，NO 的证明也不需要后者。
- `Allowed` 不自动等同于完整的 RFC 合规性。在 H1-v2 的字节上，`Spec.Profile` 的选择点大多不会起作用：写入中没有裸 LF、裸 CR、obs-fold、请求前的空行、请求行内多余的空白、冒号前的空白，也没有 NUL 和其他 CTL。真正会被触发的只有传输编码那三个选择点，它们决定的是接受还是拒绝，不改变边界。RFC 9112 §6.3 对报文体长度的规则（第 4、6、7 条）是 MUST 级的，按照这些规则，H1-v2 写入的长度只有一种读法。这是按原文的论证，没有形式化。MUST 级读方是否都落在 `Allowed` 内，仍然是 HS-O2，只是范围缩小到这一点。

## 7. HS17：扩展域上 π 的忠实性

π 仍是 `HSMain.gpi`，与 HS-I 相同：写方报文就是写入，读方报文是读方实际取出的区间。chunk 扩展、last-chunk 与 trailer 都在写入的字节之内，读方取出一条请求时消费的正好是这些字节，所以 `ce = me` 在 H1-v2 上同样成立。π 的非平凡性（`pi_can_violate`）不依赖写方类。HS-I 第 6.1 节的两项开放问题没有变化：带状态读方的覆盖，以及 π 相对于完整 HTTP 语义（含提前响应、中途停止）的忠实性。

## 8. HS18–HS19：证明

| 定理 | 内容 |
| --- | --- |
| `selfdelim_of_req` | 如果对每个写入和任意后缀，某个 RFC profile 都能以正确的剩余字节把写入读回，这个写方类就满足 `SelfDelim`（经过 `allowed_accept_iff` 与 `req_unique`） |
| `xchunks_roundtrip` | 按 RFC 文法写出的 chunked 内容（任意块长写法、扩展、last-chunk、trailer），严格读法能读回，剩余字节恰好是后缀 |
| `rfc_sends_roundtrip` | `p_tc` 读回整个 H1-v2 写入 |
| `rfc_sends_selfdelim`（HS18） | `SelfDelim xwrite xw_bytes RfcSends` |
| `hs_h1v2_no`、`hs_h1v2_not_yes`（HS19） | H1-v2 域上的 NO：每个合规执行（每一跳的写方是 `RfcSends`，读方的接受在 `Allowed` 内）都没有 `ChainSmuggling` |
| `hs_h1v2x_nonvacuous` | 两跳，每跳写入 `xw_ext` 和一条 GET，读方 `be_spec p_tc` 两条都取出；这个执行合规，没有走私 |
| `xw_roundtrip`、`xw_selfdelim`、`hs_h1ows_no`、`hs_h1v2_nonvacuous` | 中间层（只放宽 OWS，读方是 `strict`）上的同一组结论 |

证明中用到的唯一一个新的读方对象是 `p_tc`，它只作为读回的见证。`selfdelim_of_req` 只需要有一个 profile 能读回，定理并不假设读方选择 `p_tc`。

## 9. 剩余证明义务

| 编号 | 义务 | 本轮之后的状态 | 下一步 |
| --- | --- | --- | --- |
| HS-O1（P0） | 完整的 RFC 9112 发送方关系满足 `SelfDelim` | 在 HTTP/1.1 请求报文的字节层面（不含 CONNECT）**基本闭合**：第 1 节中除 OUT_OF_SCOPE 外的各项都已覆盖。剩下的只是 HS-O6 | — |
| HS-O1b（P2） | HTTP/1.0 发送方 | 未开始，不改变 HTTP/1.1 主命题的范围 | 在 HS-III 或单独一轮处理 |
| HS-O2（P0） | MUST 级读方在合规写方的字节流上的接受都落在 `Allowed` 内 | 开放，但范围缩小到 RFC 9112 §6.3 的长度规则与 chunked 文法（第 6 节）。`Allowed` 接受每个 H1-v2 写入，这已经证明 | HS-II-B：把 §6.3 的 MUST 级长度规则单独写成一个读方关系，证明它在 `RfcSends` 的字节上与 `Allowed` 给出同一个终点 |
| HS-O3（P0） | 执行模型：Expect 与提前响应、中途停止并复用连接、101 与 CONNECT、关闭与重开 | 未开始。PS 的 Expect 线索仍然是最可能改变结论方向的地方 | HS-III |
| HS-O4（P1） | 中间节点的转发输出落在合规写出类内 | 全体参与者都合规时，中间节点作为下一跳的发送方受 `RfcSends` 约束，所以 H1-v2 的 NO 已经适用于每一跳。剩下的问题只是来源保持之类，属于 `RequestIntegrity`，不在 HS 的目标谓词内 | 不单独研究 |
| HS-O5（P0） | π 中 `ce = me`、锚点的约定，以及带状态读方的覆盖 | 扩展域没有带来新问题（第 7 节）；带状态读方仍然开放 | 与 HS-O3 一起处理 |
| HS-O6（P1，新） | `Grammar.v` 的规则与 RFC 9110、9112 的 ABNF 一致 | H1-v2 的发送方完全由这些规则定义，所以它们与 RFC 原文的对应是这一层的信任基础。这对应 `docs/architecture.md` 中的“概念”边，以前已经存在，只是在 HS 中第一次直接决定研究域 | 逐条对照 ABNF，可以与 HS-II-B 合并进行 |

## 10. 每轮必答的三个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在 H1-v2 域上，每一跳都满足请求边界完整性，所以 SD 1.0 意义下没有请求走私（`hs_h1v2_no`）。H1-v2 的发送方是直接按 RFC 9112 文法定义的 `RfcSends`：OWS、obs-text、任意块长写法、chunk 扩展、任意 last-chunk、带 OWS 的 trailer、以 chunked 结尾的任意传输编码列表与参数，都在域内。读方是接受落在 `Allowed` 内的任意函数。另外证明了 `Allowed` 接受每个 H1-v2 写入，并且每个接受都停在写入末尾（`rfc_sends_allowed`、`rfc_sends_accept_unique`）。H1-v1 是 H1-v2 的真子集，字节不变（`of_qw_bytes`、`h1v2_strictly_larger`）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 9 节。在单条连接的字节层面，HS-O1 基本闭合，剩下 HS-O2（范围已缩小到 §6.3 的 MUST 级长度规则）和 HS-O6（文法与 RFC 的对应）。完整执行一侧还剩 HS-O3、HS-O5，以及 HTTP/1.0（HS-O1b）。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** SD 1.0 不需要修订。HTTP 形式化语义也不需要修订：`Spec.v` 没有改动，H1-v2 完全建立在已有的 `Grammar.v`、`Spec.v` 之上。有两点需要记录：一是严格读法 `strict` 会拒绝 RFC 允许的 `gzip, chunked`（501），这是 RFC 允许的选择，不是缺陷；二是 `Grammar.v` 与 RFC ABNF 的对应现在直接决定研究域，登记为 HS-O6。

## 11. 复现

```sh
nix develop
dune build theories/HSSend.vo
scripts/check-hs.sh
```
