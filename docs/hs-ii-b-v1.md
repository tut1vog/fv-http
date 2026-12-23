# HS-II-B：RFC 规范覆盖与请求边界安全性（HS21–HS30）

本轮问题两条：H1-v2 的发送方关系 `RfcSends` 是否覆盖研究范围内的 RFC 合规发送方（HS-O1c）？能否直接从 RFC 接收方的规范义务推出请求边界完整性，而不经过 `Allowed`（HS-O2）？

Rocq 文件是新增的 `theories/HSSpec.v`。HS 四个文件<!-- hs-count: HSDomain HSMain HSSend HSSpec = 133 -->共有 133 条定理、引理与推论，其中 `HSSpec` 有 48 条。全部在全局上下文下闭合（`scripts/check-hs.sh`）。`HSSpec` 只导入 RFC 层、RFC 写方、冻结的 SD 载体和 `HSDomain`、`HSMain`、`HSSend`，没有 Profile v1–v3、TD、PC 或实现模型（`scripts/hs-imports.py`）。SD 1.0 没有修改。本轮没有引入任何描述实现行为的 Profile。接收方一侧完全写成字节层义务，不提 `Allowed` 也不提 `Spec.Profile`；发送方一侧用到了 `Spec.Profile` 的一个具体值：`SpecSends` 里的 `target_ok strict m t`，它是 RFC 层对 target 形式的判定（HS-F12）。本报告已按交叉评审整改（HS-F10–F13，第 12 节）。

## 0. 结论

| 项目 | 结论 |
| --- | --- |
| 规范发送方（HS24） | `HSSpec.SpecSends` 是在**字节**上写出的规范发送方：一条请求行与若干字段行，每行是一个落在 `Grammar.v` 规则里的字节串（字段行是整行一条规则 `field_line`，不是 (name, value) 二元组），然后是结束头部的空行，然后是按 RFC 9112 §6.3 分帧的正文；chunked 正文是按 §7.1 ABNF 逐行定义的字节关系 `CBody`，不是 chunk 列表 |
| 覆盖（HS25） | **已证明**：每个 `SpecSends` 报文都是某个 `RfcSends` 写入的字节（`HSSpec.spec_sends_covered`）。就本文这套规范发送方描述而言，$S_{\mathrm{RFC}}\subseteq S_{\mathrm{HS}}$ 成立，于是 H1-v2 上的 NO 适用于它 |
| 接收方义务（HS26） | 两个关系。强的 `HSSpec.RfcReads`：接受时消费的字节必须是「头部各行 + 空行 + §6.3 规定的正文」，头部各行非空且不含 LF，请求的字段是各字段行在首个冒号处的解码，返回的正文就是分帧得到的正文。弱的 `HSSpec.RfcFramesOn P`（本轮安全定理实际使用的那个）：分帧得到的正文独立存在量化（接收方可以按 §6.1 解码传输编码后再上交，HS-F10），且义务只在「规范发送方产生的流」上要求（域外的容错不把接收方排除在外，HS-F11）。`rfc_reads_frames`：前者蕴含后者。两个关系都不提 `Allowed`，也不提 `Spec.Profile` |
| 边界正确性（HS27、HS28） | **已证明**：在任何 `SpecSends` 报文后面接任意字节，满足弱义务的接收方每次完整接受都在报文末尾停下（`HSSpec.spec_end_framed`、`spec_end`，强义务版本是 `spec_end_reads`）。即 $\mathrm{RFCReaderAccept}(x,r)\Rightarrow\mathrm{CorrectBoundary}(x,r)$，不要求接收方的行为能用 `Allowed` 表达，也不对它上交的正文表示作任何要求 |
| H1-v3（HS29） | **已证明** `HSSpec.hs_h1v3_no`、`hs_h1v3_not_yes`：发送方是 `SpecSends`、接收方是满足弱义务 `RfcFramesOn SpecSends` 的任意函数时，答案是 NO。这条结论的证明路径里没有 `Allowed`，也没有 `HSMain.SelfDelim`：归约 `hs_reduction_reader` 把 HS-II-A 的接收方前提从「接受落在 `Allowed` 内」换成了「在合规写入末尾停下」。域非空（`hs_h1v3_nonvacuous`） |
| 文法审计（HS22、HS23） | 第 2、3 节：`Grammar.v` 的每条规则与 RFC 原文逐条对照，分成直接文法翻译、语义约束、建模放宽、额外限制四类；机器核对的部分是 `token_not_lf`、`flr_not_lf`、`size_hexdig`、`colon_not_tchar` 等（第 2.3 节） |
| 完整 HTTP/1.1 | 仍是 **OPEN**。本轮把 HS-O1c 与 HS-O2 从「没有可证的陈述」变成「在一套明确的规范描述上已证」，但这套描述与自然语言 RFC 的对应仍是人工审计（HS-O6）；接收方一侧还剩「容错解析是否会改变合规报文流上的分帧」与「基于 profile 的接收方是否满足义务」两项（HS-O7、HS-O8），见第 9 节 |

## 1. HS21：与分帧有关的规范条款清单

范围是 HTTP/1.1 的请求方向、一条连接、一跳。条款按「谁的义务」分两张表。HS-II-A 第 1 节已经按发送方逐条列过一次，本节不重复那张表，而是列出**本轮形式化用到或有意不用的条款**，并标出它在 `HSSpec` 里的位置。

### 1.1 发送方（RFC 9112 客户端与转发请求的中间节点）

| 条款 | 内容 | 强度 | 在 `SpecSends` 中 |
| --- | --- | --- | --- |
| RFC 9112 §2.1 | `HTTP-message = start-line CRLF *( field-line CRLF ) CRLF [ message-body ]` | 文法 | 报文的整体形状：`SpecHead` 是请求行与字段行，各以 CRLF 结束，再加结束头部的空行 |
| RFC 9112 §2.2 | 行以 CRLF 结束；不得发送裸 CR、以裸 LF 作行结束；请求行与第一个字段行之间不得有空白 | MUST NOT | 每行的内容落在文法里，文法不含 CR、LF；行之间没有别的字节 |
| RFC 9112 §3 | `request-line = method SP request-target SP HTTP-version` | 文法 | 头部第一行就是 `m ++ SP :: t ++ SP :: "HTTP/1.1"` |
| RFC 9112 §3.2 | 恰好一个 Host 字段行，值是 `uri-host [":" port]` | MUST | `host_ok 1 gs` |
| RFC 9112 §3.2.1–§3.2.4 | origin-form / absolute-form / asterisk-form 的使用条件 | MUST | `target_ok strict m t` |
| RFC 9110 §4.2.1、§4.2.4 | http(s) URI 的 host 非空；不发 userinfo | MUST / MUST NOT | `target_ok strict` 排除 |
| RFC 9112 §5.1 | `field-line = field-name ":" OWS field-value OWS`；字段名与冒号之间不得有空白 | 文法 | 每个字段行整行匹配 `field_line`；名字是首个冒号之前的部分 |
| RFC 9110 §5.5 | 字段值不含 CR、LF、NUL 与其他 CTL；两侧 OWS 不属于值 | 文法 / 定义 | `field_line_rest` 的字符集；解码时 `trim` |
| RFC 9110 §5.3 | 非列表字段不得出现多个字段行 | MUST NOT | Content-Length 至多一个字段行（`length (field_values s_content_length gs) <= 1`）；Host 由 `host_ok 1` 限制 |
| RFC 9110 §8.6、RFC 9112 §6.2 | Content-Length 是 `1*DIGIT`，等于内容长度；与 Transfer-Encoding 不同时出现 | MUST | 字段值匹配 `content_length`；长度由 `BodyBytes` 的 §6.3 分支给出；有 Transfer-Encoding 时要求没有 Content-Length |
| RFC 9112 §6.1 | Transfer-Encoding 是 `#transfer-coding`，以 chunked 收尾；chunked 只用一次 | MUST / MUST NOT | `te_chunked_last`、`te_once` |
| RFC 9112 §7.1 | chunked-body 的三条规则（chunk、last-chunk、trailer-section） | 文法 | `CBody` 逐行定义 |
| RFC 9112 §7.1.1、§7.1.2 | chunk 扩展；trailer 字段行与字段行同文法 | 允许 | `CBody` 的扩展原文与 trailer 行 |
| RFC 9112 §3.2.3、RFC 9110 §9.3.6 | CONNECT 与 authority-form | — | 排除（`bytes_eqb m s_CONNECT = false`），属 HS-O3 |
| RFC 9112 附录 C | HTTP/1.0 | — | 排除（版本固定为 HTTP/1.1），属 HS-O1b |

### 1.2 接收方（RFC 9112 服务器）

| 条款 | 内容 | 强度 | 在 `RfcReads` 中 |
| --- | --- | --- | --- |
| RFC 9112 §2.1 | 报文由 start-line、字段行、空行、正文组成 | 文法 | 接受时消费的字节必须能写成 `hdlines (rl :: ls) ++ CRLF ++ z`，正文从 `z` 读 |
| RFC 9112 §2.2 | 一行到第一个 LF 为止；头部在第一个空行结束 | MUST | 头部各行非空（`LineOk` 的第一半）且不含 LF（第二半） |
| RFC 9112 §5.1、RFC 9110 §5.5 | 字段名是冒号之前的部分，值是冒号之后去掉两侧 OWS | 定义 | `decode_line`；请求的字段就是各字段行的解码 |
| RFC 9112 §6.3 | 报文体长度的判定规则（本文只用到请求方向的第 3、4、5、7 条） | MUST | `BodyBytes`：Transfer-Encoding 以 chunked 收尾时按 chunked 读，否则按 Content-Length 读，两者都没有时正文为空 |
| RFC 9112 §7.1 | chunked 的读法 | MUST | `BodyBytes` 的 chunked 分支用的是同一个 `CBody` |
| RFC 9112 §2.2、§3、§5.2、RFC 9110 §5.5 | 接收方可以容忍的写法（裸 LF、请求行内多余空白、obs-fold、CTL 等） | MAY | **不在本轮的接收方类内**：`RfcReads` 要求行以 CRLF 结束。见第 9 节 HS-O7 |
| RFC 9110 §15.5 等 | 拒绝、等待、关闭 | — | 不受约束：义务只约束「接受」这一种结果 |

## 2. HS22：`Grammar.v` 对 RFC ABNF 的翻译审计

审计方向只有一个：$\mathcal E_{\mathrm{RFC}}\subseteq\mathcal E_{\mathrm{HS}}$。模型多容纳的写法对全称安全结论无害，遗漏 RFC 允许的写法才会让结论变弱。所以每条规则的判定只有三种：**一致**、**超集**（模型更宽）、**漏**（模型更窄，必须解决）。

### 2.1 核心规则与 RFC 9110 的词法

| RFC 规则 | 出处 | `Grammar.v` | 判定 |
| --- | --- | --- | --- |
| `ALPHA`、`DIGIT`、`SP`、`HTAB`、`DQUOTE`、`VCHAR`、`CRLF`、`WSP` | RFC 5234 附录 B.1 | 同名定义 | 一致 |
| `HEXDIG = DIGIT / "A" / … / "F"` | RFC 5234 附录 B.1 | `HEXDIG`，含 `%x41-46` 与 `%x61-66` | 一致（ABNF 字符串大小写不敏感，RFC 5234 §2.3） |
| `OWS`、`RWS`、`BWS` | RFC 9110 §5.6.3 | 同名定义 | 一致 |
| `tchar`、`token` | RFC 9110 §5.6.2 | `tchar` 的九个区间逐字对应 `! # $ % & ' * + - . ^ _ \` \| ~ DIGIT ALPHA` | 一致 |
| `obs-text`、`qdtext`、`quoted-pair`、`quoted-string` | RFC 9110 §5.6.4、§5.5 | 同名定义 | 一致 |
| `field-name`、`field-vchar`、`field-content`、`field-value` | RFC 9110 §5.1、§5.5 | 同名定义 | 一致 |
| 字段行冒号之后的部分 `OWS field-value OWS` | RFC 9112 §5.1 | `field_line_rest = RSeq OWS (RSeq (RStar field_content) OWS)` | 一致（`field-value = *field-content`） |

### 2.2 请求行、target、分帧

| RFC 规则 | 出处 | `Grammar.v` | 判定 |
| --- | --- | --- | --- |
| `HTTP-name = %s"HTTP"`、`HTTP-version` | RFC 9112 §2.3 | `HTTP_name` 用大小写敏感的 `RStr` | 一致 |
| `method = token` | RFC 9112 §3 | `method_r` | 一致 |
| RFC 3986 的 `unreserved`、`pct-encoded`、`sub-delims`、`pchar`、`segment`、`query`、`scheme`、`userinfo` | RFC 3986 §2、§3 | 同名定义，区间逐字对应 | 一致 |
| `dec-octet`、`IPv4address` | RFC 3986 §3.2.2 | 五个分支与三次重复 | 一致 |
| `h16`、`ls32`、`IPv6address`（九个分支）、`IPvFuture`、`IP-literal` | RFC 3986 §3.2.2 | `RRepN`、`RRepMax` 编码 `n(a)` 与 `*n(a)` | 一致 |
| `reg-name`、`host`、`port`、`authority` | RFC 3986 §3.2 | `reg_name`、`uri_host`、`port = *DIGIT`、`authority` | 一致（`port` 可空是 RFC 3986 的写法） |
| `path-abempty`、`path-absolute`、`path-rootless`、`hier-part`、`absolute-URI` | RFC 3986 §3.3、§4.3 | 同名定义，`path-empty` 写成 `REps` | 一致 |
| `absolute-path`、`origin-form`、`absolute-form`、`authority-form`、`asterisk-form`、`request-target` | RFC 9110 §4.1、RFC 9112 §3.2 | 同名定义 | 一致，但不把形式绑定到方法（见 2.4） |
| `Host = uri-host [ ":" port ]` | RFC 9110 §7.2 | `host_value` | 一致 |
| `chunk-size = 1*HEXDIG` | RFC 9112 §7.1 | `chunk_size` | 一致 |
| `chunk-ext`、`chunk-ext-name`、`chunk-ext-val` | RFC 9112 §7.1.1 | `chunk_ext`，含 BWS | 一致（BWS 在 RFC 的规则里，发送方 SHOULD NOT 产生，属超集，HS-II-A 第 1 节已登记） |
| `last-chunk` 的 `1*("0")` | RFC 9112 §7.1 | `zeros` | 一致 |
| `transfer-coding`、`transfer-parameter` | RFC 9112 §6.1、RFC 9110 §10.1.4 | 同名定义 | 一致 |
| `Content-Length = 1*DIGIT` | RFC 9110 §8.6 | `content_length` | 一致 |

### 2.3 机器核对的部分

逐行审计是人工的，但审计用到的字符集性质都由计算判定，不靠人读：

| 事实 | 内容 |
| --- | --- |
| `HSSpec.token_not_lf`、`target_not_lf`、`version_not_lf`、`flr_not_lf`、`zeros_not_lf`、`size_not_lf`、`ext_not_lf` | 请求行与字段行里的每个元素、块长行的每个元素都不含 LF，所以它们写出的行就是 RFC 9112 §2.2 意义下的「一行」 |
| `Facts.token_not_colon`（本轮用于 `HSSpec.token_no_colon`） | 字段名不含冒号，所以「首个冒号」就是字段名与值的分界 |
| `HSSpec.size_hexdig`、`Facts.chunk_ext_first` | 块长是 HEXDIG 串，非空 chunk 扩展的首字节不是 HEXDIG，所以块长行的切分唯一（`HSSpec.size_ext_split`） |
| `Facts.zeros_hexdig`、`zeros_zero`、`Bytes.hex_value_zeros`（本轮用于 `HSSpec.zeros_chunk_size`、`zeros_value`） | last-chunk 的零串也是合法块长，且值为 0，所以它不会与数据块混淆 |
| `Abnf.alpha_ok_sound`、`first_ok_sound` | 这两个判定给出的都是「任何匹配的字节都满足 P」方向，只会缩小模型接受的集合在证明中的用途，不会放宽结论 |

### 2.4 已知的近似

| 项目 | 说明 | 判定 |
| --- | --- | --- |
| `request_target` 不把形式绑定到方法 | RFC 9112 §3.2 规定 authority-form 只用于 CONNECT、asterisk-form 只用于 OPTIONS。文法里四种形式都在，这个约束由 `Spec.target_ok` 承担（`docs/traceability.md` 已登记） | 超集（文法层），语义约束（`target_ok` 层） |
| `host_ne`、`http_rest`、`connect_authority` | 不是 RFC 的 ABNF 规则，是把 RFC 9110 §4.2.1（host 非空）、§4.2.4（userinfo）、§9.3.6（CONNECT 的端口）的 MUST 写成判定 | 语义约束，不是文法翻译 |
| `ctl_other`、`field_vchar_ctl`、`lenient_ws` | 不是 RFC 的规则，描述的是接收方可以选择的容忍行为（RFC 9110 §5.5 的 MAY、RFC 9112 §3 的 MAY） | 只用于接收方一侧；本轮的 `RfcReads` 没有用到 |
| 深嵌入没有字符类取补 | `alpha_ok`、`first_ok` 是过近似判定 | 见 2.3，只在安全方向使用 |

本节是人工对照，不是机器证明。它把「模型与 RFC 是否一致」这个问题从整条研究线收窄到了一张表：表里每一行都能被第三方按 RFC 原文独立核对，而核对的对象是定义，不是证明。

## 3. HS23：四类条件的区分

| 类别 | `SpecSends`（发送方） | `RfcFramesOn SpecSends`（接收方，安全定理实际使用的义务） |
| --- | --- | --- |
| 直接文法翻译 | 请求行、字段行、chunk、last-chunk、trailer 行都由 `Grammar.v` 的规则判定；报文的整体形状来自 RFC 9112 §2.1 | 头部的「行 + 空行」形状来自 §2.1、§2.2；chunked 正文的读法与发送方同一个 `CBody` |
| 语义约束（RFC 明确的义务） | 恰好一个合法 Host；target 形式与方法匹配；Content-Length 至多一个字段行、形式为 `1*DIGIT`、等于内容长度；Transfer-Encoding 以 chunked 收尾、不与 Content-Length 同时出现、chunked 只用一次 | §6.3 的长度判定；字段按首个冒号解码并去掉两侧 OWS（§5.1、RFC 9110 §5.5） |
| 建模放宽（模型比 RFC 宽） | 继承 HS-II-A 第 1 节的「超集」项：Host 值与 target 的 authority 不要求一致、trailer 字段名任意、列表中的空元素、chunk 扩展里的 BWS、流水线不受 `Connection: close` 之后的限制 | 接受时只要求消费的字节有上述结构，不要求接收方按某个 profile 工作；上交的正文表示不受约束（HS-F10）；研究域之外的输入上的行为完全不受约束，拒绝、等待、关闭也不受约束（HS-F11） |
| 额外限制（模型比 RFC 窄） | 不含 CONNECT（HS-O3）、不含 HTTP/1.0（HS-O1b）、版本固定为 HTTP/1.1；`target_ok strict` 取的是 RFC 读方选择里最严的一组（HS-F12） | 义务要求在合规报文流上存在 CRLF 分帧；按 §2.2 容忍裸 LF 的接收方本身在类内，但「它在合规报文流上会不会读出别的分帧」还没有判断（HS-O7）。接收方是函数式的，带状态接收方不在类内（HS-O5） |
| 对内容语义的抽象 | 与 HS-II-A 相同：chunked 之外的传输编码只按名字出现，模型不解释它们对内容的变换 | 同左；`BodyBytes` 的 chunked 分支只看编码名是否以 chunked 收尾 |

这张表是人工审计识别出的条件，**不能证明它穷尽了所有限制**（HS-F12）。已经识别的「窄」处除上表外还包括：观察映射把读方报文取成实际消费区间（HS-O5）、一跳一条连接且读方整条取出或停下的执行模型（HS-O3）。

## 4. HS24：规范发送方 `SpecSends`

一条报文是一个字节串，满足

$$x = \underbrace{\mathrm{rl}\;\mathrm{CRLF}\;l_1\,\mathrm{CRLF}\cdots l_k\,\mathrm{CRLF}}_{\texttt{hdlines}}\;\mathrm{CRLF}\;\mathrm{bb}$$

其中 `rl = m SP t SP "HTTP/1.1"`，每个 $l_i$ 整行匹配 `field_line = field-name ":" OWS field-value OWS`，`bb` 满足 `BodyBytes gs bb c tr []`，`gs` 是各字段行按 `decode_line` 解码出的字段表。

与 HS-II-A 的 `RfcSends` 相比，这里有三处是**结构上独立**的，不是把 `RfcSends` 改写一遍：

1. 字段行是**一个字节串**，不是 `(name, raw)` 二元组。把它切成名字与值要用「字段名不含冒号」这条文法事实（`HSSpec.token_no_colon`、`field_line_split`、`decode_line_split`）。
2. chunked 正文是**字节上的归纳关系** `CBody`，不是 `chunk3` 的列表：每一步只说「这一行是块长加扩展，后面是这么多字节的数据」。
3. 分帧义务写在**解码出的字段**上，按 RFC 9112 §6.3 的条目分三种情况（`BodyBytes`），发送方与接收方共用同一个关系——这正是 §6.3 的内容：同一条规则同时约束两边。

`SpecSends` 的其余条件就是第 1.1 节表格里的 MUST。

## 5. HS25：规范发送方被 `RfcSends` 覆盖

$$\textbf{定理}\quad \mathrm{SpecSends}(x)\;\Longrightarrow\;\exists w,\;\mathrm{RfcSends}(w)\wedge \mathrm{bytes}(w)=x$$

（`HSSpec.spec_sends_covered`）。证明分三步：

| 步骤 | 引理 | 内容 |
| --- | --- | --- |
| 字段行 → 字段对 | `field_line_split`、`decode_line_split`、`field_line_xfield`、`lines_fields` | 每个字段行在首个冒号处切开，得到的 `(name, raw)` 满足 `HSSend.xfield_ok`，解码出的字段就是 `trimf`，重新序列化得到的字节就是原来的行 |
| chunked 正文 → chunk 列表 | `cbody_chunks` | 对 `CBody` 归纳，把逐行的推导变成 `HSSend.xchunks` 的 chunk 三元组列表、零串、扩展与 trailer |
| 分帧 → `xfr_ok` | `cl_ok_of`、`body_bytes_write` | §6.3 的三种情况对应 `XChunk` 与 `XLen`；Content-Length 的「至多一个字段行 + `1*DIGIT`」这两条发送方 MUST 正是把 §6.3 的列表写法收回到 `cl_ok` 所需要的 |

于是 H1-v2 上已经证明的 NO（`HSSend.hs_h1v2_no`）适用于每个 `SpecSends` 报文。按评审给出的推理：

$$\Big(\forall s\in S_{\mathrm{HS}},\ P(s)\Big)\wedge S_{\mathrm{RFC}}\subseteq S_{\mathrm{HS}}\Longrightarrow \forall s\in S_{\mathrm{RFC}},\ P(s)$$

**这条定理证明的是什么，不是什么。** 它证明的是：本文这套用 `Grammar.v` 的规则在字节上写出的规范发送方描述，整个落在 `RfcSends` 里。它没有证明自然语言 RFC 与 `SpecSends` 等价——那是 HS-O6，仍是人工审计（第 2 节）。本轮的进展是审计面积变小了：原来要审计的是 `RfcSends` 这个结构化关系的每一条，现在要审计的是「`SpecSends` 的行结构与 `Grammar.v` 的规则是不是 RFC 的」，而结构化写入与它的字节化已经由机器连起来了。

## 6. HS26：接收方的分帧义务

### 6.1 强义务 `RfcReads`

`RfcReads be` 只有两条：

1. `be [] = None`：没有输入就不取出请求。
2. 任何一次接受 `be x = Some (m, t, b, rest)`，都存在头部各行 `rl :: ls`、字段表 `gs`、正文起点 `z` 与 trailer `tr`，使得
   - `x = hdlines (rl :: ls) ++ CRLF ++ z`（§2.1：start-line、字段行、空行、正文）；
   - `rl` 与每个 `ls` 都非空且不含 LF（§2.2：行到第一个 LF 为止，头部在第一个空行结束）；
   - 请求的字段是 `map decode_line ls`（§5.1、RFC 9110 §5.5）；
   - `BodyBytes gs z b tr rest`（§6.3：正文由字段决定，`rest` 是正文之后剩下的字节）。

### 6.2 弱义务 `RfcFramesOn`（HS-F10、HS-F11）

评审指出 `RfcReads` 在两处比目标性质要求得多，本轮都已放宽，安全定理用的是放宽后的版本：

| 放宽 | 原来 | 现在 |
| --- | --- | --- |
| HS-F10：正文表示 | `BodyBytes` 得到的正文必须就是接收方上交的 `b` | 分帧得到的正文独立存在量化（`FramedAccept` 里的 `wire_body`）。RFC 9112 §6.1 允许接收方解码传输编码后再上交，这样的接收方照样满足义务；边界结论 `rest = y` 本来就与正文内容无关 |
| HS-F11：量化范围 | 对**所有**输入上的接受都要求分帧结构 | 只对「规范发送方写出的报文后接任意字节」这种输入要求（`RfcFramesOn P`：`P x -> be (x ++ y) = Some … -> FramedAccept (x ++ y) rest`）。HS 的前提就是所有参与者都遵守标准，接收方在域外多认识几种写法（例如 §2.2 允许的裸 LF 行终止）不应把它排除在安全定理之外 |

`rfc_reads_frames`：`RfcReads be -> RfcFramesOn P be`，即强义务蕴含弱义务，对任何 `P` 成立。

两条关系都没有 `Allowed`，没有 `Spec.Profile`，也没有任何关于拒绝、等待、关闭的要求。一个只认识一条报文的接收方满足它们（`be_one_reads`），一个什么都不接受的接收方也满足。

## 7. HS27、HS28：头部边界一致与报文结束位置

$$\textbf{定理}\quad \mathrm{SpecSends}(x)\wedge \mathrm{RfcReads}(be)\wedge be(x\cdot y)=\mathrm{Some}(m,t,b,r)\;\Longrightarrow\;r=y$$

（`HSSpec.spec_end_framed` 是纯粹关于字节的版本，`spec_end` 是它在 `RfcFramesOn SpecSends` 接收方上的形式，`spec_end_reads` 是强义务 `RfcReads` 的版本）。两个支撑引理各自对应评审分出的两步：

| 引理 | 内容 |
| --- | --- |
| `hdline_inj`、`hdlines_inj`（HS27） | 一行若不含 LF、以 CRLF 结束，它在字节串里的终点唯一；于是「到第一个空行为止的各行」唯一确定，发送方写的头部与接收方读的头部逐行相同，正文起点也相同。这一步只用到行的性质，不用文法的其余部分 |
| `cbody_unique`、`body_bytes_unique`（HS28） | 头部决定的字段表相同之后，§6.3 的三种情况互斥（Transfer-Encoding 有无、Content-Length 有无），每种情况下正文的终点都唯一：chunked 由块长行与数据长度逐块决定（`cbody_unique`，用到 `size_ext_split`），Content-Length 由长度决定，两者都没有时正文为空 |

所以接收方消费的字节恰好是发送方写出的报文，剩余字节恰好是后面接的部分。按评审给的记法，这就是 $\mathrm{RFCReaderAccept}(x,r)\Rightarrow\mathrm{CorrectBoundary}(x,r)$，并且不需要「每个 RFC 接收方的行为都能用 `Allowed` 表达」。证明里没有用到接收方上交的方法、target 与正文（HS-F10）：`body_bytes_unique` 的结论只有终点一项。

## 8. HS29：H1-v3 的安全结论

H1-v3 的域：每一跳的发送方写出的每条报文满足 `SpecSends`，接收方满足弱义务 `RfcFramesOn SpecSends`，请求条数与跳数任意（`HSSpec.H1v3`）。

$$\boxed{\mathrm{HSNo}(\text{H1-v3})}$$

`HSSpec.hs_h1v3_no`、`hs_h1v3_not_yes`。

归约 `hs_reduction_reader` 与 HS-II-A 的 `HSMain.hs_h1_reduction` 结构相同（SD 1.0 载体上的 `HopSI` 与 `Exclusive`），但前提换了：

| | HS-II-A（H1-v2） | HS-II-B（H1-v3） |
| --- | --- | --- |
| 发送方前提 | `SelfDelim`：`Allowed` 的每个接受都在写入末尾停下 | 无（写入非空即可） |
| 接收方前提 | `ReaderCompliant`：每个接受都是 `Allowed` 的接受 | `RfcFramesOn SpecSends`：空输入不取请求，且在域内的输入上按 §2.1、§2.2、§5.1、§6.3 分帧 |
| 关键桥梁 | `Ambiguity.req_unique`（RFC 读法之间的唯一性） | `spec_end`（头部与正文的边界唯一性） |

也就是说，H1-v3 的 NO 不依赖 `Allowed` 是否忠实地表达了 RFC 接收方：它只依赖第 6.2 节那两条义务，而这两条义务既不约束接收方上交的正文表示，也不约束它在研究域之外的行为。

域非空：`hs_h1v3_nonvacuous` 给出两跳、每跳两条 `GET / HTTP/1.1`（带 `Host`）的合规执行，接收方把两条都取出，没有走私。**这个见证的接收方 `be_one` 只认识这一条报文**；它满足义务，因为义务只约束接受。更有说服力的非空性见证需要把一个基于 profile 的接收方证明进 `RfcReads`，那是 HS-O8（第 9 节）。

## 9. 剩余证明义务与可信假设

| 编号 | 义务 | 本轮之后的状态 | 下一步 |
| --- | --- | --- | --- |
| HS-O1a | `RfcSends` 满足 `SelfDelim` | CLOSED（HS-II-A） | — |
| HS-O1b | HTTP/1.0 发送方 | OUT_OF_SCOPE | 单独登记 |
| HS-O1c（P0） | RFC 合规发送方被 `RfcSends` 覆盖 | **本轮已证**（`spec_sends_covered`），范围是本文的规范发送方描述 `SpecSends`；它与自然语言 RFC 的对应落到 HS-O6 | 随 HS-O6 |
| HS-O2（P0） | RFC 合规接收方在合规报文流上每次完整接受都边界正确 | **本轮已证**（`spec_end_framed`、`spec_end`），范围是满足弱义务 `RfcFramesOn SpecSends` 的接收方：正文表示不受约束，域外行为不受约束 | 判断容错解析会不会改变域内分帧（HS-O7） |
| HS-O3（P0） | 执行模型：Expect 与提前响应、中途停止并复用、101 与 CONNECT、关闭与重开 | 未开始 | HS-III |
| HS-O4（P1） | 中间节点的转发输出落在合规写出类内 | 不变：全体合规时中间节点也是 `SpecSends` 发送方，于是逐跳适用 | 随 HS-O1c |
| HS-O5（P0） | π 的约定与带状态读方 | 不变（HS-II-A 第 7 节）；H1-v3 的 π 与 H1-v2 相同，写入是字节串本身 | 与 HS-O3 一起 |
| HS-O6（P0） | `Grammar.v` 的规则与 RFC ABNF 一致 | **部分闭合**：第 2 节逐条审计，没有发现「漏」，字符集性质由计算判定；仍是人工对照，不是机器证明 | 第三方按第 2 节的表独立核对；新规则进入模型时同步扩表 |
| HS-O7（**新，P0**） | 容错解析（§2.2 的裸 LF、请求行内多余空白、obs-fold、RFC 9110 §5.5 的 CTL）是否会改变合规报文流上的分帧 | **OPEN，但范围已缩小**（HS-F11）：这类接收方本身在 `RfcFramesOn` 的类内，因为义务只在合规报文流上要求；要回答的是「在合规报文流上，容错选择会不会读出别的头部或别的正文终点」 | 先按 HS-II-C 的 HS36 判断：合规报文里没有裸 LF、没有 obs-fold、没有请求行内多余空白，容错开关在这样的输入上是否根本不触发。若是，就不需要重写行解析关系 |
| HS-O8（**新，P1**） | 基于 profile 的接收方（`Spec.be_spec p`）在合规报文流上满足弱义务 | **OPEN**。需要把 `Spec.Req` 的推导反演成头部与正文的字节分解。它不是 H1-v3 结论的前提，但它决定非空性见证的说服力，也是 `Allowed` 与分帧义务两套描述互相印证的桥 | HS-II-C 的 HS37 |

**本轮之后的可信假设清单**（把 H1-v3 的定理解释成标准层面的保证时，需要相信的东西）：

1. `Grammar.v` 的规则就是 RFC 9110、9112、3986 的 ABNF（第 2 节的人工审计，HS-O6）。
2. 第 1 节的条款清单没有漏掉与请求边界有关的发送方 MUST（人工阅读）。
3. `RfcFramesOn` 的两条义务是 RFC 接收方在合规报文流上必须满足的（人工阅读；容错解析在域内是否改变分帧仍待判断，HS-O7）。
4. π 的约定（`HSMain.gpi`：写方报文是写入，读方报文是实际消费区间）忠实（HS-O5）。
5. SD 1.0 的走私定义（冻结，未修改）。

6. 机器证明本身的可信基础：Rocq 内核及其逻辑系统的一致性，以及形式化定义与它们想表达的数学意义之间的对应。

本轮证明没有引入额外公理，也没有未完成的证明：四个 HS 文件的 133 条结果都在上述现有可信基础与形式化定义下成立（`Print Assumptions` 逐条检查，没有 `Admitted`）（HS-F13）。

## 10. 每轮必答的三个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 两条新定理。第一，`spec_sends_covered`：按 RFC 文法在字节上写出的规范发送方报文，全都是 H1-v2 写入，所以 H1-v2 上的 NO 适用于它们（HS-O1c 在这套描述上闭合）。第二，`spec_end_framed`、`spec_end` 与 `hs_h1v3_no`：只要接收方在规范发送方生成的报文流上满足 RFC 9112 §2.1、§2.2、§5.1、§6.3 写成的分帧义务，它的每次完整接受都在报文末尾停下，于是在 H1-v3 域（规范发送方 × 义务接收方、任意请求条数与跳数）上答案是 NO。这条结论的证明不经过 `Allowed`，不约束接收方上交的正文表示，也不约束它在研究域之外的行为。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 9 节。字节层单连接一侧：HS-O6（文法与 ABNF 的对应，人工审计，没有发现漏）、HS-O7（容错解析在合规报文流上是否改变分帧）、HS-O8（profile 接收方满足义务，用于互相印证）。完整执行一侧：HS-O3（Expect、提前响应、中途停止、CONNECT、升级）、HS-O5（带状态读方与 π 的忠实性）。HTTP/1.0（HS-O1b）在范围之外。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订。`Spec.v`、`Grammar.v` 与 SD 1.0 一个字节都没有改；`HSSpec` 只在它们之上新增定义。两点记录：一是 `Grammar.v` 的审计没有发现模型比 RFC 窄的地方（第 2 节），其中 `request_target` 不绑定方法这一处由 `Spec.target_ok` 承担，属已登记的近似；二是接收方一侧的义务一度比目标性质要求得多（绑定正文表示、约束域外行为），本轮已按 HS-F10、HS-F11 放宽；剩下的是容错解析在域内是否改变分帧（HS-O7），这是下一轮的起点。第 3 节的限制清单是人工识别的结果，没有证明它穷尽。

## 11. 复现

```sh
nix develop
dune build theories/HSSpec.vo
scripts/check-hs.sh
```

`scripts/check-hs.sh` 会检查四个 HS 文件没有 `Admitted`、没有公理、没有被禁的导入，并逐条 `Print Assumptions`。

## 12. 交叉评审与整改

评审结论：有条件通过，完成 HS-F10–F13 后可合并，批准进入 HS-II-C（HS31–HS40）。

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| HS-F10 | `RfcReads` 把分帧得到的正文与接收方上交的正文绑在一起，而 RFC 9112 §6.1 允许接收方解码传输编码后再上交；边界结论根本不需要正文相同 | 新增 `FramedAccept`，正文独立存在量化；安全定理改用它（第 6.2、7、8 节）。原 `RfcReads` 保留为较强关系，`rfc_reads_frames` 证明它蕴含弱义务 |
| HS-F11 | 接收方义务对所有输入量化，把「域外还能处理别的写法」的接收方排除在安全定理之外 | 新增 `RfcFramesOn P`：只在 `P` 的报文后接任意字节这种输入上要求分帧义务。H1-v3 的接收方类改成 `RfcFramesOn SpecSends`，`spec_end`、`hs_h1v3_no` 重新证明。HS-O7 的问题随之改写成「容错解析在合规报文流上是否改变分帧」，不再预设要重写行解析关系（第 6.2、9 节） |
| HS-F12 | 「行终止符是唯一一处模型收窄」证据不足；PR 描述说没有用到 `Spec.Profile` 的具体值，但 `SpecSends` 里有 `target_ok strict` | 第 3 节改为「人工审计识别出的限制，未证明穷尽」，并补上正文表示、域外义务、`target_ok strict`、函数式接收方四项；开头说明 `target_ok strict` 用到了 `Spec.Profile` 的一个值，它是 RFC 层的解析选择参数，不是实现行为 Profile |
| HS-F13 | 「Rocq 这边不需要相信任何东西」的说法不成立 | 第 9 节改为：可信基础还包括 Rocq 内核与逻辑系统的一致性、形式化定义与其数学意义的对应；本轮证明没有引入额外公理或未完成证明，所有结果在现有可信基础与形式化定义下成立 |

交付给 TD 的成果（评审建议从本轮开始记录）：

| HS 成果 | TD 可以利用的理论知识 |
| --- | --- |
| `spec_sends_covered` | 同一发送行为可以有不同但相容的形式化表示，覆盖关系可以机器证明 |
| `spec_end_framed` | 局部请求边界正确性可以独立于完整实现 Profile 建立，且不需要正文表示 |
| `hs_reduction_reader` | 局部边界正确性足以推出当前执行模型下的链级无走私：候选 Profile 未必要精确表达实现的全部 HTTP 语义 |
