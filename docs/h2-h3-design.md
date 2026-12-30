# HTTP/2 与 HTTP/3 的分帧与翻译语义（设计稿）

本文是 [`docs/profile-design.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-design.md) 里「跨版本分层」一节的展开：把 H2（RFC 9113 + HPACK RFC 7541）和 H3（RFC 9114 + QPACK RFC 9204）接到现有的决策点目录和分帧一致查询上，并把代理的 **H2/H3 → HTTP/1.1 翻译**作为单独一层形式化。它只定义形状、决策点和要证的定理，不含实现；`theories/Downgrade.v` 是与本文配套的、能编译的 schema 骨架。

读本文前的前提：H1 片段里 `Ambiguity.req_unique` 已经证明「任何两个 RFC 内 profile 接受时切出同一个请求」，也就是**当前片段内 RFC 没有留下分帧歧义**。所以走私要么来自实现偏差，要么来自还没形式化的部分。本文的结论是：**翻译层（T 层）里确实存在 RFC 内的自由度组合会导致后端重新分帧**，并给出两个分帧候选见证加一个路由候选见证（§7）。RFC 留下的自由点凡有读法之争的，都按 nginx、nghttp2、Go 的实际做法定（§10、§12），不靠猜。

## 1. 范围

做：

- H2 的帧层（W）、H3 的帧层（W），到「一条流上的一个报文」为止。
- H2/H3 的报文合法性判定（M，RFC 9113 §8.1–8.3 / RFC 9114 §4.1–4.3），即 malformed 的定义。
- H2/H3 → H1 的翻译（T），代理重新序列化给后端。
- 这三层上的决策点，以及它们在现有 profile schema 里的位置。

不做（本设计稿只标出接口）。下面是写这份设计稿时的范围；其中划掉的几项在 §14、§15 的语义补全里已经做了，删除线后注明位置：

- ~~HPACK/QPACK 的解码正确性证明（F 层）~~：已完成，`theories/Hpack.v`（§13 末）、`theories/Qpack.v`（§15 H3-S7）。见 §5：**无走私定理不需要 HPACK/QPACK 的任何性质**，它们在走私查询里仍只作为参数出现。
- ~~响应方向、服务器推送、CONNECT 隧道~~：已完成，响应方向与 CONNECT 在 `theories/H2Resp.v`（§14 H2-S5）、`theories/H3Msg.v`（§15 H3-S3），服务器推送在 `theories/H2Push.v`（H2-S6）、`theories/H3Push.v`（H3-S6）。**仍然不做**：扩展 CONNECT（RFC 8441 / RFC 9220，WebSocket over H2/H3），见 `docs/modeling-gaps.md` 第 16 条。
- QUIC 传输层。H3 的 W 层以「一条 QUIC 双向流上的有序字节流 + 一个干净/异常结束标记」为输入，QUIC 的可靠性和加密是可信基。这一条不变。
- ~~流控、SETTINGS 协商过程~~：已完成，`theories/H2Flow.v`（H2-S3）、`theories/H2Settings.v`（H2-S4）、`theories/H3Settings.v`（H3-S4）。优先级（RFC 9218）仍不在范围内。

## 2. 分层与 Rocq 中的形状

抽象报文沿用现有的 `Spec.request`（方法、目标、版本、字段表、内容、trailer）。这一点是设计上的运气：这个记录本来就是 RFC 9110 的语义对象，H2/H3 不需要改它，只需要把 `req_version` 填成 `(2,0)` / `(3,0)`，并约定目标字段怎么由伪头合成（§7）。**因此 H1 的文件一个都不用动**，另一条线在扩 H1 规约时不会和本设计冲突。

| 层 | H2 | H3 | Rocq |
| --- | --- | --- | --- |
| W | 9 字节定长帧头，24 位长度；HEADERS + CONTINUATION 拼成字段块；按流号分组 | varint 类型 + varint 长度；一条 QUIC 流一个请求 | `h2_frames : bytes -> option (list frame)`，`h2_stream : sid -> list frame -> option (fieldblock * list bytes * option fieldblock)` |
| F | HPACK | QPACK | 参数 `decode : bytes -> option (list (name * value))` |
| M | RFC 9113 §8 | RFC 9114 §4 | `h2_msg : XProfile -> list (name*value) -> list bytes -> option request`，`None` = malformed |
| T | §8.2.2/§8.3.1 要求 + 大量未规定之处 | §4.2/§4.3.1 同 | `to_h1 : XProfile -> request -> bytes` |

关键点：**W 层和 M 层之间的接口是「字段表 + DATA 载荷长度序列」，而不是字节流**。H2/H3 的分帧完全由长度前缀决定，所以 W 层是确定性函数，没有 profile 参与（除 `MAX_FRAME_SIZE` 这类上限）。这要作为定理证出来，而不是当成假设：

```coq
(* W 层无歧义：帧序列由字节串唯一决定，不依赖 profile *)
Theorem h2_frames_deterministic : forall x y1 y2,
  h2_frames x = Some y1 -> h2_frames x = Some y2 -> y1 = y2.   (* 函数，平凡 *)

(* 真正要证的：帧边界不受任何 profile 自由度影响 *)
Theorem h2_boundary_profile_free : forall p q x,
  h2_accepts p x -> h2_accepts q x -> h2_frames x = h2_frames x /\ ...
```

第二条的内容是：W 层的决策点（§6 里的 `H2FrameSizeLimit`、`H2PadVerify`）只能把「接受」变成「拒绝」，不能改变已接受输入的帧切分。这是 H1 里 `req_unique` 的类比，但在 H2 里它应该是容易证的（长度前缀），正因为容易，它也正是「H2 内部没有走私」这句话的全部内容——风险全在 T 层。

## 3. H2 的 W 层

输入是 TCP 字节流（连接前言 `PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n` 之后的部分）。帧头固定 9 字节：24 位 Length、8 位 Type、8 位 Flags、1 位保留 + 31 位 Stream Identifier（RFC 9113 §4.1）。要建模的：

- **长度上限**：Length > `SETTINGS_MAX_FRAME_SIZE`（默认 16384，取值范围 16384–16777215，§4.2）必须报 `FRAME_SIZE_ERROR`。上限值是 profile 参数，不是偏差。
- **CONTINUATION 拼接**：HEADERS 之后到 END_HEADERS 为止的 CONTINUATION 帧必须连续，期间不得有任何其他帧（§8.1，MUST）。字段块是这些帧载荷的拼接。CONTINUATION 的数量 RFC 没有上限（CONTINUATION flood 的根源），实现上限作为参数，与 `traceability.md` 已知近似第 6 条同类。
- **填充**：DATA/HEADERS/PUSH_PROMISE 的 Pad Length 与填充字节。RFC：「Padding octets MUST be set to zero when sending. A receiver is not obligated to verify padding but MAY treat non-zero padding as a connection error」——这是一个 RFC 内 MAY，进目录（`H2PadVerify`）。它只影响接受/拒绝，不影响边界。
- **报文形状**：一个 HEADERS（+CONTINUATION）承载头部节，零或多个 DATA 承载内容，可选一个带 END_STREAM 的 HEADERS 承载 trailer（§8.1）。trailer 里出现伪头 → malformed（MUST）。头部之后又收到不带 END_STREAM 的 HEADERS → malformed（MUST）。
- **不认识的帧类型**必须忽略（§4.1），没有自由度。

W 层**没有**需要 profile 的边界决策，这是 H2 和 H1 最大的结构差别：H1 的行结束、obs-fold、chunk 行三处自由度都直接动边界，H2 一处都没有。

## 4. H3 的 W 层

输入是一条 QUIC 双向流上的字节序列，加一个结束标记（干净结束 / 被 reset）。帧是 `Type (i)` + `Length (i)` + 载荷，两个都是 QUIC 变长整数（1/2/4/8 字节，RFC 9114 §7.1）。与 H2 的差别，每一条都影响建模：

1. **一条流只有一个请求**（§4.1，MUST）。所以 H3 没有「连接上的报文序列」这个概念，`stream`（`theories/Stream.v`）在 H3 这一侧退化为单个报文。走私在 H3 的前端一侧结构上不可能——这是一个可以证出来的正面结论，也是本设计里 H3 相对简单的原因。
2. **头部节是单个 HEADERS 帧**，没有 CONTINUATION。
3. **未知帧类型（含保留的 grease 帧）可以出现在报文帧之前、之后或之间**（§4.1，MAY 发送 / MUST 忽略）。这意味着 H3 的「报文 = 帧序列」要定义成「去掉未知帧之后的序列」，而未知帧的识别依赖该实现认识哪些类型——**这是一个 RFC 内自由度：实现认识的帧类型集合**。它不影响边界（长度前缀仍然确定），但影响一个扩展帧是否被当作 DATA 之后的非法帧。进目录为 `H3KnownFrameTypes`。
4. **截断**：流干净结束时最后一帧不完整 → `H3_FRAME_ERROR`（连接错误）。被 reset 时允许任意位置截断。所以 H3 的 W 层输出要带一个三值结果（完整 / 截断且干净结束（错误）/ 截断但被 reset（无错）），这是 H1 里 `ONeedMore` 的对应物，但语义更清楚：H3 这里没有 `traceability.md` 第 7 条那种活性漏洞。
5. **Transfer-Encoding 在 H3 里 MUST NOT 使用**（§4.1），与 H2 的 §8.2.2 一致。

## 5. F 层：HPACK/QPACK 只作为参数

这是本设计里最省力的一步，也要说清楚为什么省得掉。

无走私查询问的是：**前端按 H2 规则接受的那个报文，经翻译后，后端切出的是不是同一个报文**。前端看到的字段表是 HPACK 解码的输出；后端是 H1，不解 HPACK。所以查询的两侧没有任何一处需要「两个 HPACK 解码器对同一字节串给出相同结果」。HPACK/QPACK 因此可以是一个参数：

```coq
Variable decode : bytes -> option (list (name * value)).
```

需要 HPACK/QPACK 自身性质的，只有另一类问题（H2 前端 + H2 后端的两跳部署，或 HPACK 动态表状态不一致导致的分歧）。那类问题留到 M6 之后，单独证解码器正确性。

要注意的两件事：

- **字段长度与计数**：`SETTINGS_MAX_FIELD_SECTION_SIZE`（H2 §6.5.2 / H3 §4.2.2）是解压后的大小，RFC 明确说实现 MAY 施加上限、可回 431。这是 profile 参数，不在 F 层证明里。
- **解码失败的后果**：HPACK 解码错误是连接错误（COMPRESSION_ERROR），QPACK 是 `QPACK_DECOMPRESSION_FAILED`。所以 `decode = None` 的分支在 M 层统一映射到「连接错误」，不是 malformed（stream error）。这个区分在查询里有意义：连接错误会终止后续所有流，stream error 不会。

## 6. M 层：合法性判定与决策点

M 层把「字段表 + DATA 长度序列」判成一个 `request` 或 malformed。RFC 9113 §8 和 RFC 9114 §4 绝大多数是 MUST，自由度集中在下面几处。完整目录见 §8 的表，这里只讲有争议的四条。

### 6.1 字段名/值的验证：H2 是两档，H3 是一档

RFC 9113 §8.2.1 的结构是：

- SHOULD：按 RFC 9110 §5.1/§5.5 完整验证（即字段名是 token、值是 field-content）。
- MUST（最小集）：字段名不得含 0x00–0x20、0x41–0x5A、0x7F–0xFF，不得含冒号（伪头除外）；字段值不得含 NUL、LF、CR，不得以 SP/HTAB 开头或结尾。

两档之间有实打实的缝隙：最小集允许字段名含 `0x21–0x40`（除冒号）和 `0x5B–0x7E`，其中 `"`、`(`、`)`、`,`、`/`、`;`、`<`、`=`、`>`、`?`、`@`、`[`、`\`、`]`、`{`、`}` 都不是 tchar。也就是说，**一个只做 MUST 最小验证的 H2 实现是合规的，并且会把 `a,b: x` 这样的字段名原样转成 H1**。它不影响 H1 的行边界（没有 CR/LF），但影响后端对列表型字段的切分。所以：

- `H2FieldNameValidation` 的 RFC 取值是两档（`Minimal | Full`），不是 bool 语义上的严/宽——这两档之间差的是一组具体字节类，查询时要用得上，所以取值类型写成枚举而不是布尔。
- RFC 9114 **没有**这个两档结构。H3 只在 §4.2 要求小写、在 §10.3 要求「含非法字段名/值的报文 MUST 视为 malformed，合法字符由 field-content ABNF 定义」。按字面，**H3 只有「完整验证」一档**。于是：一个把 H2 的最小验证器复用到 H3 的实现，在 H3 上是不合规的。

**实现证据**（§12 有完整出处）：nginx 的 `ngx_http_v3_validate_header` 与 `ngx_http_v2_validate_header` 是逐字节同一套策略，也就是说**实现确实共用一个验证器**，所以这个不合规模式不是假想的。由此得到一条 schema 结论：H2 与 H3 的这个决策点必须用**同一个取值类型**（才能表达「两版共用一档」），再用一个谓词说明哪些取值在该版本内合规。`theories/Downgrade.v` 里写成 `h2_level_rfc` / `h3_level_rfc`，并证了 `h3_level_rfc` 严格更强。这比原先「H3 这个点取值类型是 `unit`」的写法更贴近现实——`unit` 根本表达不了 nginx 的实际做法。

另外，nginx 的字段名策略还暴露出 schema 缺的一个维度：它只把 `<=0x20`、`0x7f`、`:`、`A-Z` 判为错误，其余非 `[a-z0-9-]` 的名字置 `r->invalid_header = 1`，默认（`ignore_invalid_headers on`）**丢掉这个字段而保留报文**。所以验证决策点不只有「严格度」，还有「动作」：判报文 malformed，还是丢字段。RFC 9113 §8.2.1 只给了前者，所以「丢字段」是偏差（`NameDev` 的 `DropInvalid`），而且是一个配置项而非 bug。H1 那边 `Deviation.name_kept` 已经是同一件事的对应物。

### 6.2 伪头字段值的验证：RFC 9113 的一处空白

这是本设计稿里最可能构成 **RFC 层歧义**的一条。链条如下：

1. §8.3：「Pseudo-header fields are not HTTP header fields.」
2. §8.2.1 的最小验证通篇说的是 "field names and values"。
3. §8.1.1 列举 malformed 的原因时，写的是 "invalid field names and/or values (**in certain circumstances; see Section 8.2**)"——没有提伪头值。
4. §8.3.1 只说请求「MUST include exactly one **valid** value for `:method`、`:scheme`、`:path`」，而 "valid" 在这里没有操作化定义，也没有指向任何 ABNF。

按字面组合起来：**一个 H2 接收端是否必须拒绝 `:method` 值里含 SP、或 `:path` 值里含 CR LF 的请求，RFC 9113 没有给出判定。** 对照 RFC 9114 §4.1.2，它把 "invalid values for pseudo-header fields" 明确列进了 malformed 的原因清单——H3 补上了这个空白。

公开的降级走私向量正是落在这里：`:method` 里塞空格以注入一整条请求行、`:path` 里塞 `HTTP/1.1\r\n` 以注入新请求行（PortSwigger, *HTTP/2: The Sequel is Always Worse*）。

**这一条本来要请人定，改为按实现定（§12）。三个实现给出三种不同的严格度，全都不是「不验证」：**

| 实现 | `:path` 的验证 | 落在哪一档 |
| --- | --- | --- |
| Go `x/net/http2` | 必须以 `/` 开头或为 `*`，再过 `url.ParseRequestURI`（只拒 ASCII 控制字符，SP 能过） | 只按字段值规则（`PlFieldValue`） |
| nghttp2 | 字节表 `VALID_PATH_CHARS`：拒 SP、CTL、DEL，但放过 0x80–0xFF 和 `"`、`<`、`>`、`{`、`}`、`` ` `` 等非 URI 字节 | 字节类（`PlByteClass`） |
| nginx | `ngx_http_v2_parse_path` → `ngx_http_parse_uri`；`:method` 只允许已知方法或 `[A-Z_-]+`（比 token 还严） | 完整语法（`PlSyntax`） |

于是定下来的建模是：**`H2PseudoValueValidation` 的 RFC 取值是三档**（`PlFieldValue | PlByteClass | PlSyntax`），而「完全不验证、CR LF 原样放过」**不在 RFC 内，是偏差**。理由：三家实现都做了某种验证，没有一家把伪头值当裸字节转发；§8.2.1 的最小验证虽然字面上只说 "field names and values"，但没有任何实现把伪头排除在外（nginx 的验证循环对伪头只跳过开头那个冒号，值的 NUL/CR/LF 检查照做）。

这个决定有一个直接后果，必须说清楚：**CR LF 注入因此是实现偏差，不是 RFC 层歧义**，和现有文献的判断一致。RFC 内还剩下的分歧是 **SP**：按 `PlFieldValue` 一档，`:path` 或 `:method` 里的空格合规地穿过前端，翻译后落进 H1 请求行，后端若取 `lenient_request_line`（RFC 9112 §3 的 MAY，nginx 就是这么做的）就会按空白切词，于是前后端对**目标**的理解不同。这是**路由分歧**而不是分帧分歧（没有 CR LF 就切不出第二个请求），所以它归到 §6.4 的 `RouteAgree`，而不是 `TransAgree`。§7 的候选见证 3 按此改写。

### 6.3 Content-Length 与 DATA 总长

§8.1.1（H2）/ §4.1.2（H3）：CL 值不等于 DATA 载荷长度之和 → malformed；定义为无内容的报文 MAY 带非零 CL。中间件 MUST NOT 转发 malformed 报文。

结论是正面的：**H2.CL 型走私在 RFC 内不可能构造**，它必须违反一条 MUST，所以它是实现偏差而不是 RFC 漏洞。进目录的只有一处自由度：这个检查是在收齐 DATA 之后做（只能如此，因为要知道总长），还是流式处理时提前转发了一部分——RFC 明确承认「中间件可能在发现错误之前就转发了不完整的报文」（§8.1.1）。所以决策点是 `H2ClCheckTiming`，取值 `AtEnd | Progressive`，**影响面是下游边界**：`Progressive` 的前端在发现 CL 不一致之前已经把带错 CL 的头部发给后端了。这一条是 RFC 内的，而且影响下游分帧——它是 §7 的三个候选见证之一。

### 6.4 Host 与 `:authority`

- H2 §8.3.1：接收端 MUST NOT 用 Host 决定目标 URI（当 `:authority` 存在）；服务器 **SHOULD** 把 Host 与 `:authority` 指向不同实体的请求视为 malformed；转发到 H2 的中间件 **MAY** 保留任何 Host 字段；需要生成 Host（例如构造 H1 请求）时 MUST 用 `:authority` 的值，并替换已有的 Host。
- H3 §4.3.1：两者都在时 **MUST** 相同；转成 H1 时 MUST 由 `:authority` 复制出 Host（若无）。

H2 这里的 SHOULD + MAY 组合允许一个 RFC 内部署：前端不检查两者一致，后端按 Host 路由。这造成的是**路由分歧**而不是分帧分歧。定下来的做法是把它作为第二类查询 `RouteAgree` 单列，只定义、本阶段不证（§10 第 3 条）。H3 在这一点上又比 H2 严（MUST 相同）——第二处跨版本不对称。

实现证据：Go 把 Host 与 `:authority` 不一致直接判为 `authority_host_mismatch` 并拒绝，也拒绝多个 Host，并在构造后端请求前删掉 Host（`internal/httpcommon.NewServerRequest`）；nginx 用 `:authority` 决定虚拟服务器（`ngx_http_v2_parse_authority` → `ngx_http_set_virtual_server`）。也就是说两家都把 SHOULD 当 MUST 做。所以**纯 RFC 内的路由分歧在主流实现上构造不出来**，它需要偏差（`THostFromAuthority` 的 `KeepBoth`）；§6.2 的 SP 那条是例外，因为它不依赖 Host 处理。这正是把 `RouteAgree` 定义出来但排在后面的理由。

## 7. T 层：翻译，以及 RFC 内的候选见证

T 层是代理把它接受的 `request` 重新序列化成 H1 字节流。RFC 9113 §8.3.1 对此只规定了两件事（Host 必须取自 `:authority`、必须替换已有 Host），其余**全部未规定**。这是整个设计里自由度最大的一层，也是歧义最可能真实存在的地方。

要建模的翻译决策点（完整列表见 §8）：

- **request-target 的构造**：由 `:path` 原样作为 origin-form，还是由 `:scheme` + `:authority` + `:path` 拼成 absolute-form（RFC 9112 §3.2.2 允许代理用 absolute-form）。两者都在 RFC 内。
- **伪头值是否重新验证/重新编码**：`:path` 原样写出，还是按 RFC 3986 重新百分号编码。RFC 未规定，而且**两种做法都有实现**：nginx 在 `proxy_pass` 不改 URI 时直接拷 `r->unparsed_uri`（逐字节原样，`TPathReencode = Verbatim`），Go 走 `url.URL` 再 `RequestURI()` 写出，相当于重新转义（`Normalize`）。这是「未规定」类决策点确实分叉的第一手证据。
- **trailer 的处理**（实现分叉：nginx 的 proxy 模块只有响应方向的 `proxy_pass_trailers`，请求 trailer 丢弃；Go 的客户端按 `Trailer` 声明用 chunked 重新发出，但会把 `Transfer-Encoding`、`Trailer`、`Content-Length` 从声明里剔掉）：RFC 9110 §6.5.1 给出三种做法——丢弃（「in most cases, the trailers are simply discarded」）、缓冲整个报文后把 trailer **有条件地**合并进头部（「MUST NOT merge ... unless the recipient understands the corresponding header field definition and that definition explicitly permits ... how trailer field values can be safely merged」）、或用 chunked 在 H1 侧重新发出 trailer。RFC 9113 对 H2→H1 的 trailer 翻译**一字未提**。
- **内容的分帧方式**：H1 侧用 Content-Length（值取 DATA 总长，或原样沿用收到的 CL）还是 chunked。H2 没有 chunked，所以这一步是代理自己选的，RFC 未规定。实现证据：nginx 的 proxy 模块把 `Content-Length` 设成 `$proxy_internal_body_length`，即**按实际收到的 body 重算**，只有在上游是 H1 且边收边转（`r->headers_in.chunked && r->reading_body`）时才发 chunked；也就是说从 H2 进来的请求一定是重算的 CL（`BfClFromData`），这是安全的那一档。
- **连接专用字段的生成**：H1 侧是否发 `Connection: close` / `keep-alive`。H2 侧这些字段 MUST NOT 出现，H1 侧由代理自行决定。
- **Cookie 的拼接**：多个 cookie 字段进入非 H2/H3 上下文前 MUST 用 `"; "` 拼成一个（§8.2.3，H3 §4.2.1）。无自由度，但是一个偏差挂载点。
- **TE: trailers 的去留**：H1→H2 方向 MUST 删连接专用字段；H2→H1 方向 RFC 没说 TE 怎么办。未规定。

**三个 RFC 内候选见证**（前两条是分帧，第三条按 §6.2 改成路由；都要在 Rocq 里构造出来，或者证明构造不出来）：

1. **trailer 合并 × trailer 里的分帧字段**。前端按 RFC 内取值选择「把 trailer 合并进头部」，若合并的判据实现成「所有 trailer 字段都合并」（RFC 9110 §6.5.1 的 MUST NOT 是对合并条件的限制，但 H2 侧并不禁止 trailer 里出现 `content-length`——§8.2.2 禁的是 `transfer-encoding` 等连接专用字段，`content-length` 不在那张表里），则一个带 `content-length: 0` 头部、trailer 里带第二个 `content-length: N` 的 H2 报文，翻译后在 H1 侧出现两个 CL。后端按 `cl_duplicates`（现有决策点）处理：同值合并或拒绝；不同值则是 400。要确认的是能否让后端切出不同边界而不是拒绝——这需要配合 `te_with_cl`。**这一条是本设计里最像真歧义的候选。**
2. **CL 检查时机（`Progressive`）× 后端按 CL 分帧**。前端流式转发，把 `content-length: N` 的头部先发给后端，随后发现 DATA 总长不是 N，于是按 MUST 不再转发——但后端已经在等 N 字节，会把后面的内容（可能是下一个请求的字节，在 H1 侧）当作 body。这一条的成立依赖前端在同一条 H1 连接上复用，所以它同时是对 `Agree` 的连接级陈述的检验。
3. **伪头值验证 `PlFieldValue` × 后端 `lenient_request_line`**（按 §6.2 的实现证据改写）。前端取最弱的一档（Go 的做法），`:path = "/a /b"` 合规通过；翻译后 H1 请求行是 `GET /a /b HTTP/1.1`，后端取 RFC 9112 §3 的 MAY 按空白切词（nginx 的做法），于是目标变成 `/a`，而前端认为目标是 `/a /b`。两边都在 RFC 内，**但这是 `RouteAgree` 的反例而不是 `TransAgree` 的**：没有 CR LF 就切不出第二个请求。所以第三个候选见证从分帧移到路由，CR LF 注入归入偏差。

**结果（`theories/DowngradeAgree.v`）。** 三个候选都已落地：第 1 条在本片段里是 400（`H2Trans.ex_merged_trailer_cl_rejected`），要后端偏差；第 2 条成立（`H2Stream.ex_progressive_smuggles`），但它不是 `TransAgree` 的形状；第 3 条构造不出来——RFC 9112 §3 的按空白切词仍要求恰好三个词，任何 H1 profile 都拒绝 `GET /a /b HTTP/1.1`（`witness3_refuted`），nginx、HAProxy 的模型也拒绝。正面结论：`BfClFromData` + `ClAtEnd` 下，翻译结果在 H1 严格文法内时，任何后端都恰好切出前端转发的请求序列（`trans_agree_h2`、`trans_agree_h3`，到 SP 串为止），`RouteAgree` 随之成立（`route_agree_h2`、`route_agree_h3`）。

查询的形状（沿用 `profile-design.md` 的命名）：

```coq
Record Deploy := mkDeploy {
  d_front : XProfile;     (* H2/H3 的 W、F、M 层取值 + T 层取值 *)
  d_back  : Profile;      (* 后端的 H1 profile，现有记录 *)
}.

(* 前端接受的报文序列，经翻译后后端切出的恰好是同一序列 *)
Definition TransAgree (d : Deploy) : Prop :=
  forall w ms, h2_front (d_front d) w = Some ms ->
    fst (stream (d_back d) (serialize (d_front d) ms)) = ms.

(* RFC 层：两个 RFC 内部署在同一段输入上切出不同的报文序列 *)
Definition DowngradeAmbiguous (w : bytes) : Prop := exists d,
  RfcDeploy d /\ ~ TransAgree d.
```

`Agree`（`theories/Stream.v`）是 `TransAgree` 在「翻译为恒等、前后端同版本」时的特例。注意 `TransAgree` 要求的是**相等**而不是 H1 那里的 `comparable`：H2 前端一次接受一个完整报文，没有「安全的提前停止」这回事，后端少切一个报文就意味着剩下的字节留在连接上——那恰恰是走私。这是 H1 与降级场景在定理形状上的实质差别，也是不能直接复用 `Agree` 的原因。

## 8. 决策点目录（新增部分）

影响面一列是本设计对 schema 的实质修改（§9 第 3 条）：H1 时期 `affects_framing` 是布尔，现在必须区分「影响本跳边界」和「影响下游边界」，因为 H2 的决策点大多属于后者。记号：`—` 不影响边界，`自` 影响本跳，`下` 影响下游 H1 边界。

### H2（W、M 层）

| 决策点 | RFC 条款 | RFC 取值类型 | 影响面 |
| --- | --- | --- | --- |
| `H2MaxFrameSize` | 9113 §4.2 | 16384–16777215 的上限 | — |
| `H2PadVerify` | 9113 §6.1/6.2/6.6（MAY） | bool | — |
| `H2ContinuationLimit` | 无条款（实现上限） | `option nat` | — |
| `H2FieldNameValidation` | 9113 §8.2.1（MUST 最小 / SHOULD 完整） | `VMinimal \| VFull`（动作另见 §6.1） | 下 |
| `H2FieldValueValidation` | 9113 §8.2.1 | `VMinimal \| VFull` | 下 |
| `H2PseudoValueValidation` | 9113 §8.2.1 + §8.3.1（见 §6.2） | `PlFieldValue \| PlByteClass \| PlSyntax` | 下 |
| `H2ClCheckTiming` | 9113 §8.1.1 | `AtEnd \| Progressive` | 下 |
| `H2HostAuthorityCheck` | 9113 §8.3.1（SHOULD） | bool | — |
| `H2MaxFieldSection` | 9113 §6.5.2（MAY） | `option nat` | — |
| `H2ConnSpecificFields` | 9113 §8.2.2（MUST） | `unit` | 下 |
| `H2TrailerPseudo` | 9113 §8.1/§8.3（MUST） | `unit` | — |
| `H2TeValue` | 9113 §8.2.2（只允许 `trailers`） | `unit` | — |

### H3（W、M 层）

| 决策点 | RFC 条款 | RFC 取值类型 | 影响面 |
| --- | --- | --- | --- |
| `H3KnownFrameTypes` | 9114 §4.1/§9（未知帧 MUST 忽略） | 认识的类型集合 | — |
| `H3FieldValidation` | 9114 §4.2 + §10.3 | `VMinimal \| VFull`，但只有 `VFull` 在 H3 内（`h3_level_rfc`） | 下 |
| `H3PseudoValueValidation` | 9114 §4.1.2（明确列入 malformed） | 同 H2 三档，只有 `PlSyntax` 在 H3 内 | 下 |
| `H3ClCheckTiming` | 9114 §4.1.2 | `AtEnd \| Progressive` | 下 |
| `H3AuthorityHostAgree` | 9114 §4.3.1（MUST 相同） | `unit` | — |
| `H3MaxFieldSection` | 9114 §4.2.2（MAY） | `option nat` | — |
| `H3QpackBlockedStreams` | 9204 §5（SETTINGS） | `nat` | — |
| `H3TruncatedLastFrame` | 9114 §7.1（MUST 连接错误） | `unit` | — |

H3 的两处验证决策点与 H2 共用取值类型，但 RFC 内的取值集合更小（`h3_level_rfc` 严格强于 `h2_level_rfc`，`theories/Downgrade.v` 里证了）。这是 §6.1、§6.4 两处不对称的直接体现：**H3 在报文合法性上比 H2 严，自由度更少，而实现往往两版共用一个验证器**。

### T 层（H2/H3 → H1 翻译）

| 决策点 | RFC 条款 | RFC 取值类型 | 影响面 |
| --- | --- | --- | --- |
| `TTargetForm` | 9112 §3.2（代理可用 absolute-form） | `Origin \| Absolute` | 下 |
| `TPathReencode` | 未规定 | `Verbatim \| Normalize` | 下 |
| `TMethodRecheck` | 未规定 | `Verbatim \| TokenOnly` | 下 |
| `TTrailers` | 9110 §6.5.1（三种做法） | `Discard \| Chunked \| MergeIfSafe` | 下 |
| `TBodyFraming` | 未规定 | `ClFromData \| ClVerbatim \| Chunked` | 下 |
| `THostFromAuthority` | 9113 §8.3.1（MUST 替换） | `Replace` | 下 |
| `TConnectionFields` | 未规定 | `Close \| KeepAlive \| None` | 自 |
| `TTeTrailers` | 未规定（H2→H1 方向） | `Drop \| Forward` | — |
| `TCookieJoin` | 9113 §8.2.3（MUST） | `unit` | — |
| `TFieldOrder` | 未规定 | `AsReceived \| Canonical` | — |

「未规定」的六条是 T 层的全部风险来源。它们在 RFC 里连 SHOULD 都没有，所以每一条的全部取值都在 RFC 内——这与 H1 的情况完全不同（H1 的自由点都是明写的 MAY/SHOULD）。**这是 T 层比 H1 更可能有歧义的结构性原因**，也是本设计稿建议把 T 层排在 HPACK/QPACK 之前做的理由。

### 已知实现偏差（公开研究）在 schema 里的位置

这张表是对 schema 的压力测试：已公开的 H2 降级走私向量能不能写进 profile。来源是 PortSwigger 的 *HTTP/2: The Sequel is Always Worse*（2021）及其后续，这里只用作 schema 的覆盖检验，不作为发现手段——按 `profile-design.md`，偏差要由精化证明给出。

| 向量 | 决策点 | 取值 | RFC 内？ |
| --- | --- | --- | --- |
| 字段名含冒号，借此注入 `transfer-encoding` | `H2FieldNameValidation` | `Dev (AcceptColon)` | 否（§8.2.1 MUST 禁止） |
| 字段值含 CR LF | `H2FieldValueValidation` | `Dev (AcceptCrLf)` | 否（MUST 禁止） |
| `:method` 含 SP，注入请求行 | `H2PseudoValueValidation` | `Rfc PlFieldValue` | 是（RFC 内，但只造成路由分歧，§6.2） |
| `:path` 含 CR LF | `H2PseudoValueValidation` | `Dev AcceptPseudoCtl` | 否（三家实现都验证，§6.2） |
| 非法字段名只丢字段、不判 malformed | `H2FieldNameValidation` | `Dev DropInvalid` | 否（§8.2.1 要求 malformed；nginx 的配置项） |
| 两个 `:path` | `H2TrailerPseudo` 同族（伪头重复 MUST malformed） | `Dev (AllowDupPseudo)` | 否 |
| 额外的 `host` 与 `:authority` 并存 | `THostFromAuthority` | `Dev (KeepBoth)` | 否（MUST 替换） |
| CL 与 DATA 总长不符而仍转发 | `H2ClCheckTiming` | `Dev (NeverCheck)` | 否 |

八条里六条明确在 RFC 之外（违反 MUST），一条在 RFC 内但只影响路由。这正说明现有文献里的「H2 走私」绝大多数是实现 bug；而本设计稿要找的 RFC 层歧义在 §7 的三个候选里，它们都**不在**公开向量表中——因为它们不需要任何实现 bug，所以也不会出现在以 bug 为单位的漏洞报告里。这一点如果成立，是形式化方法相对差分测试的一个具体收益。

## 9. profile schema 要改的四处

骨架 `theories/Downgrade.v` 已经把下面四处写成能编译的定义，所以它们不是推测。

1. **归纳类型不可扩展，「开放目录」在实践上是「各版本子目录之和」。** Rocq 里不能给已有的 `Catalogue.Point` 加构造子。所以目录要写成
   ```coq
   Inductive XPoint := XH1 (k : Point) | XH2 (k : PointH2) | XH3 (k : PointH3) | XT (k : PointT).
   ```
   一次性加好四个包裹构造子，之后扩版本只扩子目录。代价是 `Catalogue.v` 要改一次（把 `RfcChoice`、`affects_framing` 提升到 `XPoint`）。这一改动与另一条线（扩 H1 规约）在同一文件，**需要排期，建议等那条线合并后再做**。
2. **`Profile` 必须从记录转成函数表示。** H2/H3/T 的取值不是布尔（三档验证、三种 trailer 处理、`option nat` 上限），记录形式表达不了依赖取值类型。建议：H1 继续用 `mkProfile` 记录（抽取、现有证明不动），新版本直接用 `XProfile := forall k, XChoice k`，由现有的 `Catalogue.view` 把记录嵌进去。`profile-design.md` 里「`Profile := forall k, Choice k`」的写法到这里才真正必要。
3. **`affects_framing : Point -> bool` 要换成三值的影响面。** H2 的决策点几乎没有一个影响本跳边界，但有九个影响**翻译后**的 H1 边界。布尔标注会把它们全标成「不影响边界」，于是局部性引理和搜索会漏掉整个 T 层。改成
   ```coq
   Inductive Impact := INone | ISelf | IDown | IBoth.
   ```
   并把局部性引理按影响面分开陈述。这是本设计对 schema 最重要的一条修改意见。

4. **验证类决策点要分「严格度」与「动作」两个维度**（§6.1 末，来自 nginx）。nginx 对多数非法字段名的处理是丢字段、保留报文，RFC 只给了「判 malformed」。所以严格度枚举之外还要有一个动作维度，并且「丢字段」是偏差而不是 RFC 取值。本设计把它放在 `NameDev` 的 `DropInvalid`，与 H1 层 `Deviation.name_kept` 对齐；如果以后出现「按位置不同动作」的实现，再提升为独立维度。

另外两条确认 schema **够用**：

- 偏差词汇按点设计、不够用时退回 `Opaque`，在 H2 上经检验是够的：§8 最后一张表里的七种具体偏差都写成了有限词汇（字节类或小枚举），没有一条需要 `Opaque`。
- **同一种决策在不同版本的 RFC 内取值集合不同，但取值类型必须相同**（§6.1）。这一条由 nginx 的实现改过来：原来打算给 H3 的验证点用 `unit`，但实现是两版共用一个验证器，`unit` 表达不了。正确做法是共用取值类型 + 每版一个合规谓词。

## 10. 已定下的五条选择

原先这一节是五个待确认的问题，现在按实现证据定下来，不再往上抛。

1. **伪头值验证按三档建模，`PlFieldValue` 在 RFC 内，「不验证」是偏差。** 依据是 Go、nghttp2、nginx 三家各占一档，没有一家不验证（§6.2 的表）。后果：CR LF 注入归入偏差，与现有文献一致；RFC 内留下的是 SP 造成的路由分歧，于是 §7 的候选见证 3 从 `TransAgree` 移到 `RouteAgree`。分帧层的 RFC 内候选见证只剩两条（trailer 合并、CL 检查时机），这两条都不依赖任何读法上的争议。
2. **T 层先于 F 层**，HPACK/QPACK 继续当参数。依据是 §5 的论证（查询两侧都不需要它们的性质），与实现无关。
3. **路由分歧单列 `RouteAgree`，只定义不证。** 依据：Go 直接拒绝 Host 与 `:authority` 不一致，nginx 用 `:authority` 决定虚拟服务器，两家都把 SHOULD 当 MUST，所以纯 RFC 内的路由分歧在主流实现上要靠偏差才能构造（§6.4）。唯一的例外是第 1 条的 SP，`RouteAgree` 为它留着位置。
4. **H3 只做 W 层与 M 层，T 层与 H2 共用。** 依据：H3 的 W 层结构上更简单（一条流一个请求，走私在前端侧不可能），M 层比 H2 严；而 nginx 的 v3 验证器就是 v2 的拷贝，说明实现上 H3 的行为也由同一套决策点决定。H3 要单独给出的只有 §6.1、§6.4 两条不对称结论。
5. **`Catalogue.v` 的提升（§9 第 1 条）推后，骨架继续自带目录。** 依据不是偏好而是现状：主干上 H1 这条线正在快速推进（`Deviation.v`、`NgxChunked.v`、`NgxHeaders.v` 刚进来），`Catalogue.v` 近期还在改。`Downgrade.v` 不依赖它的内部结构，所以推后没有代价；等 nginx 精化证明那条线稳定后一次性提升。

两条后续要注意的：§7 的候选见证 1（trailer 合并带 `content-length`）在 Go 上是关着的——Go 把 `Content-Length` 从 `Trailer` 声明里剔掉；所以这条见证如果成立，它证明的是「RFC 允许的一种实现方式会走私」，而不是「现有某个代理会走私」。这个区别在写结论时要讲清楚。

## 11. 落地顺序

1. 本设计稿 + `theories/Downgrade.v` 骨架（schema 验证，不含语义）。← 当前 PR
2. ~~H2 的 W 层：帧解码 + CONTINUATION 拼接 + 流分组，证 §2 的两条定理~~，已完成：`theories/H2Wire.v`，见 §13。
3. ~~H2 的 M 层：malformed 判定，决策点按 §8 落地~~，已完成：`theories/H2Msg.v`，见 §13。
4. ~~T 层：`serialize`、`TransAgree` 与候选见证~~，已完成：`theories/H2Trans.v` 与 `theories/H2Stream.v`，见 §13。候选见证 1 构造不出来，候选见证 2 成立。
5. ~~H3 的 W、M 层，以及 §6.1、§6.4 的两条跨版本不对称结论~~，已完成：`theories/H3Wire.v`，见 §13。
6. ~~HPACK 解码器正确性（F 层）~~，已完成：`theories/Hpack.v` 与生成文件 `theories/HpackTables.v`，见 §13 末。~~QPACK 待做~~，已完成：`theories/Qpack.v`，见 §15 H3-S7。
7. ~~局部性引理在新影响面标注下的重新陈述与证明~~，已完成：`theories/Locality.v`，见 §13 末。

---

参考（RFC 原文为规范依据，其余为背景）：

- RFC 9113 §4、§6、§8；RFC 9114 §4、§7、§10.3；RFC 9110 §5.1、§5.5、§6.5；RFC 9112 §3.2、§7.1；RFC 7541；RFC 9204。
- PortSwigger, *HTTP/2: The Sequel is Always Worse*，<https://portswigger.net/research/http2>（§8 最后一张表的向量来源，仅用于 schema 覆盖检验）。

## 13. 已经证明的部分（W 层，落地顺序第 2 步）

`theories/H2Wire.v`：帧头解码（24 位长度、8 位类型、8 位标志、31 位流号，保留位忽略）、PADDED 的填充剥离、HEADERS + CONTINUATION 拼成字段块、按流取出一个报文（头部节 + DATA 序列 + 可选 trailer 节）。HPACK 不参与，字段块保留为编码后的字节（§5）。

| 结果 | Rocq | 含义 |
| --- | --- | --- |
| 帧边界与帧长上限无关 | `frames_limit_irrelevant` | 两个 `SETTINGS_MAX_FRAME_SIZE` 不同的接收者只要都接受同一段字节，解出的帧序列相同 |
| 无上限是极限情形 | `frames_no_limit` | 任何接受的输入，其帧序列等于无上限接收者解出的帧序列 |
| 填充验证只能拒绝 | `strip_pad_irrelevant`、`glue_verify_irrelevant` | 两个填充验证策略不同的接收者只要都接受，看到的载荷与单元序列相同 |
| 连接级无歧义 | `units_profile_free` | 单元序列是字节串的函数，不含任何 profile 自由度 |
| 流级无歧义 | `assemble_profile_free` | 两个在两个 W 层决策点上都不同的接收者，从同一段字节读出的报文完全相同 |

**M 层**（`theories/H2Msg.v`）：输入是 HPACK 解码后的字段表、DATA 载荷与可选 trailer 表，输出是一个 `h2req` 或 malformed。四个决策点落地（字段名两档、字段值两档、伪头三档、Host/`:authority` 检查），其余按 MUST 固定（伪头的定义域、顺序、不重复、不进 trailer、强制项、连接专用字段、TE 只许 `trailers`、CL 与 DATA 总长一致）。

| 结果 | Rocq | 含义 |
| --- | --- | --- |
| 决策点只是守卫 | `H2Msg.accept_profile_free` | 这一层没有任何决策点会改写报文；两个都接受的接收者得到同一个请求 |
| 宽松者包含严格者 | `H2Msg.accept_monotone` | 按严格度序，宽松 profile 接受严格 profile 接受的一切，且报文相同（H1 `Mono.v` 的对应物） |
| CL 一致是不变式 | `H2Msg.accept_cl_consistent` | 任何 profile 接受的报文，其 content-length 等于内容长度；所以 H2.CL 走私必须用偏差（§6.3） |

单调性的实质内容是三条字节类包含关系（token ⊂ 最小名字类、field-content ⊂ 最小值类、三档伪头类逐级收紧），每条都对 256 个字节逐一检验。

`ex_sp_path_loose` 与 `ex_sp_path_strict` 是 §6.2 那条发现的可执行形式：`:path = "/a /b"` 在 Go 那一档通过、在 nginx 那一档拒绝，而两者都是 RFC 9113 §8.3.1 的读法。`ex_te_rejected_everywhere` 则确认 `transfer-encoding` 在所有 profile 下都被拒，H2.TE 走私同样必须用偏差。

**T 层**（`theories/H2Trans.v`）：六个翻译决策点上的序列化器（request-target 形式、路径是否重新转义、trailer 处理、body 分帧、连接专用字段、TE 去留），以及把翻译结果喂给现有 H1 接收者 `Stream.stream` 的组合 `front_then_back`。四个结论都是**算出来的**，不是论证的：

| 例子 | 结果 |
| --- | --- |
| `ex_get_agrees`、`ex_post_agrees` | 基线翻译在后端连接上恰好放一个请求 |
| `ex_merged_trailer_cl_rejected`（含 `strict` 版） | **候选见证 1 构造不出来**：把 trailer 里的 `content-length` 合并进头部，后端看到两个不同的 CL，回 400，不取请求也不留字节。所以它需要一个后端偏差（在两个 CL 中挑一个而不是拒绝），纯 RFC 内取值做不到 |
| `ex_cl_verbatim_smuggles` | **一个算出来的走私见证**：翻译器沿用收到的 CL 而不重算，而该报文本来没有 CL，于是内容被原样放到线上且没有任何分帧，后端把内容当作第二个请求。前端看到一个请求，后端取了两个 |
| `ex_cl_from_data_does_not_smuggle` | 同一个报文，改成按实收内容重算 CL（nginx 的做法），内容就留在请求里面 |

两条判定因此写进 schema：候选见证 1 从「最像真歧义」降为「需要后端偏差」，这是一个负面结论，但它把风险范围收窄了；`BfClVerbatim` 用在没有 CL 的报文上归为偏差而不是 RFC 内取值，理由是翻译后的报文不再携带它收到的内容（RFC 9110 §7.6 的转发义务）。候选见证 2（CL 检查时机为流式）已判**成立**，见下。

**H3 的 W 层与跨版本结论**（`theories/H3Wire.v`）：QUIC 变长整数、帧序列、一条流上的报文（HEADERS + DATA* + 可选 trailer HEADERS，未知类型的帧一律忽略），M 层复用 `H2Msg`，再加一个 RFC 9114 的合规谓词。

| 结果 | Rocq | 含义 |
| --- | --- | --- |
| 帧边界与决策点无关 | `h3_frames_reject_irrelevant`、`h3_front_profile_free` | 与 H2 同形：唯一的 W 层决策点（哪些帧类型在请求流上算错误）只能把接受变成连接错误 |
| 一条流一个请求 | `h3_at_most_one_request` | §4.1 的 MUST 使 H3 前端根本产生不出请求序列，所以 H1 那边 `stream_comparable` 要回答的问题在 H3 不存在 |
| 合规集严格更小 | `h3_conformance_stronger`、`h3_conformance_strictly_stronger` | 符合 RFC 9114 的报文层 profile 是符合 RFC 9113 的真子集 |
| H2 的路由见证在 H3 不存在 | `h3_rejects_sp_path` 配 `h2_accepts_sp_path` | `:path = "/a /b"` 被每个 RFC 9114 合规 profile 拒绝，却被 RFC 9113 最弱读法（Go 的做法）接受 |

最后一条是 §6.1、§6.4 两条不对称的可用形式：**同一个输入在 H2 里合规、在 H3 里 malformed**。而实现两版共用一个验证器（nginx 的 v3 验证器就是 v2 的），所以这不是纸面差别。

**流式转发与候选见证 2**（`theories/H2Stream.v`）：前端边收边转时无法重算 content-length（内容还没收完），只能沿用报文带的那个，然后开始发。RFC 9113 §8.1.1 一边要求 CL 等于 DATA 总长、要求中间件不转发 malformed 报文，一边在同一段里承认「progressively process 的端点可能在判定 malformed 之前就做了一些处理……中间件可能在发现错误之前就转发了不完整的报文」。

| 例子 | 结果 |
| --- | --- |
| `ex_progressive_detects` | 前端确实发现了报文 malformed（CL 为 0 而内容非空） |
| `ex_progressive_smuggles` | **候选见证 2 成立**：发现得太晚，内容已经在后端连接上且落在请求之外，后端取了两个请求，第二个是攻击者的 |
| `ex_progressive_capped_safe` | 缓解措施：前端把转发的内容截到自己宣告的长度，后端只取一个请求 |
| `ex_at_end_rejects`、`at_end_forwards_nothing` | 等收齐再检查（`ClAtEnd`）的前端一个字节都不转发 |

与 `H2Trans` 的 `BfClVerbatim` 见证相比，这一条**不需要任何违反 MUST 的选择**：先转发再检查就是流式的定义，而 RFC 自己承认这件事会发生。所以这是本设计稿找到的、最接近 RFC 层漏洞的一条。截断那条缓解措施 RFC 任何地方都没有要求，是这套分析给出的具体建议。

这组定理把 §2 的断言变成了结论：**H2 里没有「这个报文在哪里结束」这个问题**，边界由长度前缀决定，W 层的两个决策点只能把接受变成拒绝。证明都很短，这正是与 H1 的 `Ambiguity.req_unique` 对照之处——H1 那条要靠单调性和 `spec` 的函数性，H2 这边是直接的。

三个可执行例子（`demo_get_ok`、`demo_padded_lenient`、`demo_padded_strict`）用 `vm_compute` 跑在具体字节上，其中后两个是同一段字节在两种填充验证下的不同结果：一个接受、一个连接错误，报文内容在接受的那一侧与宽松侧一致。

**局部性引理**（`theories/Locality.v`）：搜索只有在能说清「反例可以用哪些点、其余点固定」时才站得住（`profile-design.md` 把这条引理列为整套设计里最重的一个证明）。H1 那边 `Ambiguity.req_unique` 已经说明没有 RFC 层反例可搜，所以这条引理真正要用的地方是降级层。四值 `Impact` 标注使它可以按点的类别分四步切：

| 切掉的一类点 | Rocq | 依据 |
| --- | --- | --- |
| W 层点（帧长上限、填充验证、CONTINUATION 上限，及 H3 对应点） | `pipeline_profile_free` | 前端解出的报文是字节串的函数；把 §13 的 W 层结论穿过一个**抽象的** HPACK 解码器连到 `accept`，所以这一步不等 F 层 |
| M 层点（字段名/值两档、伪头三档、Host 检查） | `tagree_stricter`、`m_slice_irrelevant` | 查询在严格度上单调：任何 profile 下的反例都是**最宽松** profile 下的反例，于是这四个坐标可以固定。这一步是唯一有实质内容的一步，用的是 `H2Msg.accept_monotone` |
| RFC 取值类型为 `unit` 的点（共七个） | `rigid_points` | 条款不留自由，点只为承载偏差而存在，枚举它等于枚举一个值 |
| H1 点 | —— | 属于后端的 `Spec.Profile`，由现有 H1 目录覆盖 |

剩下的就是 `rfc_slice`：**八个点**（`rfc_slice_count`），其中六个是 T 层点（`rfc_slice_mostly_translation`），且每一个的 `impact` 都不是 `INone`（`rfc_slice_matters`）。换句话说，43 个点的目录在 RFC 层降级查询上塌到八个点，而且塌的方向正是 §7 预测的方向——自由度集中在翻译层。

这个切片不能再按同样的理由继续切：`slice_needs_body_framing` 证明 `TBodyFraming` 这个坐标确实会改变答案（`BfClVerbatim` 下查询不成立，`BfClFromData` 下同一输入成立）。注意单调性只在 M 层成立，T 层没有对应的序——这也正是反例只能出在 T 层的另一种说法。

**F 层：HPACK 解码器**（`theories/Hpack.v`，表与向量在 `theories/HpackTables.v`）。§5 论证了 HPACK 可以当参数，`Locality.pipeline_profile_free` 就是按任意解码器陈述的。这一节补的是那条论证的另一半：**HPACK 不往搜索切片里加点**。这不是白给的，因为 HPACK 是这里唯一带状态的一层——字段块的含义取决于动态表，动态表取决于连接上之前的每一个块，而表的上限是实现选择（§4.2 的 `SETTINGS_HEADER_TABLE_SIZE`）。表小的一方淘汰得早，所以先验地说，两个都合规的解码器可能把同一段字节读成不同的字段，这正是走私原语的形状。

这一层有两个决策点，各有一条结论（霍夫曼填充校验原先是第三个，按 RFC 7541 §5.2 的两条 MUST 改为必做，见表后）：

| 决策点 | Rocq | 结论 |
| --- | --- | --- |
| 整数的续octet上限（§5.1） | `int_cap_irrelevant` | 只能拒绝 |
| 动态表上限（§4.2） | `decode_max_monotone` | **单调**：表大的一方接受表小的一方接受的一切，并且读出相同的字段 |
| 两者合起来 | `hpack_adds_no_point` | 任何两个 HPACK 解码器，只要都接受同一个字段块，读出的字段就相同——与决策点的取值无关 |
| 接回 `Locality` | `f_layer_adds_no_point` | `Locality.pipeline_profile_free` 的双解码器版本，把参数填上 |

独立用例对照之后的修订：霍夫曼填充不再是决策点，`hstring` 总是校验（X7）；`huff_pad_irrelevant` 仍在，说明这项校验只能拒绝。动态表大小更新只能出现在字段块开头、第一个字段之前（RFC 7541 §4.2，X6），见 `update_after_field_is_error`。

单调性那条的理由是淘汰只从最旧一端发生、而索引从最新一端数（§2.3.3、§4.4）：小表里还在的条目，在大表里坐在同一个索引上。证明把它写成「小表是大表的前缀」这个不变式，随 §6.2.1 的插入和 §6.3 的尺寸更新一起推进。所以表上限虽然不是「只能拒绝」，也造不出分歧：它只能让一方失败。

两件事刻意没有手抄：**霍夫曼码表（附录 B）、静态表（附录 A）和测试向量（附录 C）都由 `scripts/gen-hpack.py` 从 RFC 7541 原文生成**。手抄是形式化悄悄不再谈那份 RFC 的地方，而且码表有 257 行。生成脚本自带两道校验：Kraft 等式（码是完备的，所以解析没漏行）和静态表 61 条齐全。

| 检验 | Rocq | 含义 |
| --- | --- | --- |
| 码表无前缀冲突 | `huff_prefix_free` | 对 257×257 对码计算验证，没有一个码是另一个的前缀。这是解码确定的原因，也是霍夫曼层对应 `H2Wire.assemble_profile_free` 的那句话：任何位置最多一个符号能匹配 |
| 附录 C.2 的四种表示 | `rfc_c21`–`rfc_c24` | 四种字段表示各自解对 |
| 附录 C.3 的三个请求 | `rfc_c3` | 一条连接上的三个块，后两个解到前两个插进表里的条目：插入、淘汰顺序、索引一起验 |
| 附录 C.4 的三个请求 | `rfc_c4` | 同样三个请求的霍夫曼版本，验的是生成的码表 |

一个解码器可以既无 profile 自由度又是错的，所以这四组向量不是装饰：它们是 RFC 自己发的例子，不是挑来迁就这个解码器的。

至此 `Locality.rfc_slice` 的八个点，覆盖了 H2 前端读到的每一个决策点。剩下的是 QPACK（RFC 9204）：它的动态表是跨流的、带阻塞的，上面的单调性论证不能照搬，所以要单独做。

## 12. 实现出处

为定下 §10 的五条读的代码，均为上游主干（2026-12 读取）：

| 实现 | 文件 | 看的是什么 |
| --- | --- | --- |
| nginx | `src/http/v2/ngx_http_v2.c` | `ngx_http_v2_validate_header`（字段名/值；伪头只跳开头的冒号）、`ngx_http_v2_parse_path` / `_method` / `_scheme` / `_authority`、`ngx_http_v2_construct_request_line`、cookie 拼接 |
| nginx | `src/http/v3/ngx_http_v3_request.c` | `ngx_http_v3_validate_header`（与 v2 同策略）、`ngx_http_v3_process_request_header`（拒 Connection / Keep-Alive / Transfer-Encoding / Upgrade，TE 只许 `trailers`） |
| nginx | `src/http/modules/ngx_http_proxy_module.c` | request-target 用 `r->unparsed_uri`、`$proxy_internal_body_length` 与 `$proxy_internal_chunked`、`proxy_pass_trailers` |
| nghttp2 | `lib/nghttp2_http.c`、`lib/nghttp2_helper.c` | `check_pseudo_header`、`check_scheme` / `check_authority`、`nghttp2_check_method` / `nghttp2_check_path`（`VALID_PATH_CHARS`）、`nghttp2_check_header_value_rfc9113` |
| Go | `x/net/http2/server.go`、`x/net/internal/httpcommon/request.go` | `validWireHeaderFieldName`（要求 token）、`NewServerRequest`（Host 与 `:authority` 一致性、cookie 用 `"; "` 拼接、`Trailer` 声明剔掉 TE/Trailer/CL、`:path` 必须以 `/` 开头并过 `url.ParseRequestURI`） |

这些代码只用来给 RFC 的自由点定读法、确认决策点确实分叉，以及检验 schema 表达力。按 `profile-design.md`，写进 profile 的偏差仍然要由精化证明给出，不以阅读代码为依据。

## 14. HTTP/2 语义补全（H2-S0 起）

本设计稿到 §13 为止的目标是走私查询，所以只形式化了查询需要的那一部分
HTTP/2。接下来的目标换成**完整的 HTTP/2 语义**，做法照 HTTP/1.1 那条线：
先从 RFC 原文抽出带 BCP 14 关键词的句子作为分母，逐条标状态，再分阶段补齐。

分母与逐条状态在 `docs/h2-requirements.md`：RFC 9113 的 279 条、RFC 7541 的
21 条，范围内 225 条，当前已形式化 216 条（约 96%），只剩 9 条有意近似，
没有待做条款。阶段划分 H2-S1 到 H2-S7 也在那份文档里，七个阶段都已完成：
S1（帧层全集，`theories/H2Frame.v`）、S2（流状态机，`theories/H2State.v`）、
S3（流控，`theories/H2Flow.v`）、S4（SETTINGS 与 PING，
`theories/H2Settings.v`）、S5（报文语义补全，`theories/H2Resp.v`）、
S6（服务器推送，`theories/H2Push.v`）、S7（发送方模型，前半
`theories/H2Send.v` 是帧层发送规则与连接前导，后半 `theories/H2Enc.v` 是
报文层发送规则与 HPACK 编码器）。

S2 带出一处本设计稿此前没有的发现：**两条单独读会冲突、要借第三条才对得上的
MUST**。idle 既不是 open 也不是 half-closed (local)，所以 idle 状态上收到 DATA
同时落在 §5.1（判连接错误 PROTOCOL_ERROR）和 §6.1（判流错误 STREAM_CLOSED）
两条 MUST 之下；两个 reserved 状态完全同理。两句单独读不可兼得。

但 RFC 9113 §5.4 对所有错误处理放宽了两处：作用域上，「MAY choose to treat a
stream error as a connection error」；错误码上，「MAY use any applicable error
code ... a generic error code (such as PROTOCOL_ERROR or INTERNAL_ERROR) can always
be used in place of more specific error codes」。两处合起来，连接错误
PROTOCOL_ERROR 就是 §6.1 允许的回应，也正是 §5.1 要求的回应。所以在 RFC 9113 里
这不是矛盾，而是三条要合读；合读后 idle 上只有一个答案。（这一点最初写错了：
`H2Errata.v` 起初只考虑了升级、漏了通用错误码那一句，因而把它定性为「RFC 缺陷」。
用户指出后已改正。）

RFC 7540 不同。它的 §5.4 只有升级，没有通用错误码那一句（核对的是被批准为
RFC 7540 的 draft-ietf-httpbis-http2-17；最终 RFC 文本在本环境访问不到）。升级保留
错误码，最多得到 STREAM_CLOSED 连接错误，仍不是 PROTOCOL_ERROR，所以在 RFC 7540
下冲突成立。

冲突的来历有工作组邮件存档为证：2013 年的草案里 §6.1 原本写的是连接错误
PROTOCOL_ERROR；Alan Shreve 报告它和 §5.1 的 half-closed (remote)、closed 两段
（流错误 STREAM_CLOSED）冲突，编辑 Martin Thomson 认定 §6.1 是错的那一方，改成了
今天的 STREAM_CLOSED 流错误；Jeff Pinner 随即指出 §6.1 原来不写 STREAM_CLOSED
正是因为流可能还在 idle，编辑回复说那里也用 STREAM_CLOSED 他能接受、判连接错误
「大概最好」，此后两句再没改过。出处是 ietf-http-wg 2013OctDec 存档的 1479、1482、
1483、1484 四封邮件，链接写在 `H2Errata.v` 的文件头里。

`H2Errata.v` 的结论：

- `literal_6_1_contradicts_5_1`：两句**单独读**时，不存在同时满足的接收函数；
- `escalation_does_not_reconcile_them` 与 `rfc7540_cannot_meet_both`：只有升级
  （RFC 7540 的 §5.4）时仍不可满足；
- `rfc9113_section_5_4_reconciles_them`：加上通用错误码（RFC 9113 的 §5.4）后可以
  同时满足；`the_joint_answer`：idle 上合读后唯一的答案是连接错误 PROTOCOL_ERROR；
  `the_6_1_answer_violates_5_1`：§6.1 自己的答案（STREAM_CLOSED 流错误）违反 §5.1；
- `recv_step_obeys_5_1_pre_open`、`recv_step_obeys_6_1_joint` 与
  `the_joint_reading_is_consistent`：模型的接收函数在每个 profile 下都满足合读后的规则。

基线表把这一条记为「已形式化（条款合读）」，计入已形式化，并在
`docs/h2-requirements.md` 里单列「需要合读的条款」一节。

它不影响走私查询（两种读法都是拒绝，只差拒绝的粒度与错误码），但实现完全
可能只按 §6.1 回流错误。那样的实现在 RFC 9113 下违反 §5.1，算偏离；profile 用
`Downgrade.H2IdleData`（`Idle51 | Idle61Literal`）记下它按哪一节读。

两份文档的分工：这一份讲**为什么这样建模**（分层、决策点、走私查询），
`docs/h2-requirements.md` 讲**还差哪些条款**。查询相关的结论不随语义补全
而改变——§13 的那些定理都是按现有层陈述的，补上新帧类型、流状态机和流控
只会增加接收方的拒绝条件，不会移动已读出报文的边界，这一点在每个阶段都要
重新证一次。

S3 把「语义补全不动走私结论」这件事第一次证成了一条定理而不是一句话：
`H2Flow.flow_delivers_everything` 与 `flow_profile_free` 说明流控交给上层的
帧序列与任何窗口状态、任何 profile 都无关，所以窗口不能移动报文边界。
它和 S1 的 `scan_mono`、HPACK 的 `hpack_adds_no_point` 是同一个形状的结论：
新补的层只增加拒绝条件。窗口用 Z 而不是 nat，因为 §6.9.2 要求跟踪负窗口。

S4 又记下一处 RFC 内部重叠，强度比 S2 那处弱：SETTINGS payload 长度不是 6 的
倍数时，§6.5 的帧布局规则判 FRAME_SIZE_ERROR，同节通则判 PROTOCOL_ERROR，
两条都是 MUST。模型取专门规则，并证明两种读法接受集相同、只差错误码
（`H2Settings.settings_never_stream_error`）。profile 不必为它留字段，
这正是「错误码的泛化选择不改变接受集与报文边界」那条约定的用处。

S7 的前半给出了走私查询所依赖的「成帧一致」的另一半：`H2Send` 的
`send_check_accepted` 与 `send_check_run_clean` 证明，一个遵守发送方条款的
端点发出的帧，接收方一定接受；整串发出，接收方整串接受。所以 S1 到 S6 证出
的那些拒绝，只能由违反发送方条款的对端触发——这正是 profile 要记下的那类
偏离。这一轮也把 12 条「是否发 GOAWAY、发几个、何时关 TCP、要不要重复发
RST_STREAM」划到范围外（连接关闭与错误上报策略，与第 49、51、237 条同一
处理），分母因此从 239 降到 227。

S7 的后半（`theories/H2Enc.v`）把这条结论抬到报文层：`emitted_request_accepted`
证明按发送方条款生成的伪头与字段序列，在最严 profile `mp_strictest` 下被
接收方原样解析回同一个请求；`hencode_roundtrip` 证明 HPACK 编码器与
`Hpack.hdecode` 互逆。两条合起来，"两个合规端点不会对报文边界产生分歧"
在 H2 上帧层与报文层都有了定理，而不只是一句约定。`never_indexed_octet`
与 `dropping_the_mark_changes_the_block` 说明 never-indexed 标记只影响字节串、
不影响解出的字段，所以它是 profile 要记的字节层属性而不是语义属性；
`emit_block_update_first` 把编码器侧与 S4 的 `dts_first` 接上。

这一轮还修了分类脚本 `scripts/rfc-reqs/classify-h2.py` 的一个错误：同一个
行号在表里出现两次时，后写的那条会静默覆盖先写的，S7a 本来已经定好的六条
（第 10、12、13、67、73、116 条）因此被旧条目改回了待做。表已重建成"一行
一条、行号唯一"，并加了生成时的重复行号检查。修掉之后 S7a 的真实比例是
85% 而不是 PR 里写的 82%。

（这一段原先列的 9 条有意近似，现在剩 6 条：第 71 条改记「条款合读」，第 215、216 条由
`H2Enc.emitted_authority_has_no_userinfo` 与 `emitted_path_is_not_empty` 在发送方一侧
证明。剩下的第 33、181、183、211、212、222 条见 `docs/h2-requirements.md`。）

## 15. HTTP/3 语义补全（H3-S0 起）

H2 走完之后同一套做法搬到 HTTP/3：先抽条款基线当分母，再分阶段补齐。
分母与逐条状态在 `docs/h3-requirements.md`：RFC 9114 的 240 条、RFC 9204
的 47 条，范围内 228 条，当前已形式化 9 条，约 4%。阶段划分 H3-S1 到
H3-S8 也在那份文档里，八个阶段都还没动。

这一条线的抽取方式和前两条不同，值得记一笔：RFC 9114 与 RFC 9204 发布后，
quicwg/base-drafts 把草案源文件删掉了，而 www.rfc-editor.org 不在本环境的
出网白名单里，所以 `scripts/rfc-reqs/extract-html.py` 读的是同一个仓库
gh-pages 分支上的已发布 HTML——那份 HTML 用 `<span class="bcp14">` 标出
关键词，章节号直接在 `<section id="section-N">` 和每个块的 id 里，信息量
和 xml2rfc 源一样。输出 schema 与 `extract3.py` 相同，所以分类脚本与表格
生成是共用的。

4% 这个起点比 H2 的 21% 低得多，原因是 H2 在走私查询阶段已经顺带建了帧层、
HPACK 和报文层，而 H3 这边只有 `theories/H3Wire.v` 的变长整数与请求流扫描。
现在记作已形式化的 9 条，一半来自 H3Wire（一条流一个请求、非法帧序列、
保留帧与保留流类型无语义），一半来自与 H2 共用的报文层（字段名小写、
连接专用字段、TE 只能是 trailers、cookie 用「; 」拼接）——这正是
`H3Wire.mp_h3_conforming` 那个设计的用处：H3 比 H2 严，严的那一档是 H2
档位的子集，所以报文层不必重写。

QPACK（RFC 9204）排在 H3-S7，比 HPACK 晚一个位置，因为它多了编码器流、
解码器流和阻塞流三套状态，依赖先做好的流层模型；H2 那边 HPACK 可以跟帧层
并行，是因为它只在一个连接级的表上工作。

H3-S1（`theories/H3Frame.v`）把帧层做成全集：§7.2 的七个帧类型、§7.1 的
载荷形状规则连同 §10.8 的长度自洽要求、哪个类型能出现在哪种流上、§7.2.8
保留给 HTTP/2 的四个类型，以及 §7.2.6 给 GOAWAY 的那一个标识符检查。
结论的形状和前面每一层一样：检查只会拒绝。`h3_run_only_rejects` 与
`h3_run_frames_decision_free` 说明这一层的任何检查都不改变从流上读出的
帧序列，所以这些条款都不可能移动报文边界；`scan_agrees_with_h3wire`
进一步说明新的扫描器在不拒绝任何类型时就是 `H3Wire` 的那个，所以 §11
到 §13 站在 `H3Wire` 上的走私结论不受影响。

截断那条值得单独记：§7.1 要求「流干净关闭时若最后一帧被截断，判
H3_FRAME_ERROR」，而同样的字节在尚未关闭的流上不是错误，只是还不成帧。
`truncation_is_the_only_end_dependence` 说明除此之外扫描结果与流是否关闭
无关——这是 H3 这一侧「流结束」这个信号唯一能改变判定的地方，和 H1 的
`Connection: close` 那类歧义不是一回事。

H3-S2（`theories/H3Stream2.v`，名字带 2 是因为 `H2Stream` 已占了平铺的
theory 名字空间）建流层：§6.1 的双向流归属、§6.2 对未知单向流类型的处理、
§6.2.1 控制流的唯一性与首帧、§6.2.2 推送流与 push ID，加上 §5.2 对 GOAWAY
标识符那一条接收方规则。

这一层只有一个决策点：收到未知类型的单向流时，接收方「MUST either abort
reading of the stream or discard incoming data」。两种读法都合规，所以它是
profile 字段；而 §6.2 紧接着说未知流类型「MUST NOT be considered a
connection error of any kind」，于是 `crun_profile_free` 可以证明这个选择
改变不了任何连接级判定。换句话说，H3 的流层把自己的自由度封在了一个
不可观测的地方——这和 H1 那边 chunked 与 Content-Length 并存时的自由度
正好相反，后者直接决定报文边界。

§6.1、§6.2 里关于 QUIC 传输参数的几条（至少允许三条单向流、每条至少
1024 字节信用、至少 100 条请求流）划到范围外，归在「QUIC 传输参数与资源
配额」：本开发信任 QUIC，而且这些条款既不改变接受集也不移动边界。

H3-S3（`theories/H3Msg.v`）补报文语义，大部分是直接复用 HTTP/2 的报文层：
投影、字段检查、伪头检查来自 `H2Msg`，响应方向与 CONNECT 来自 `H2Resp`。
这正是 `H3Wire.mp_h3_conforming` 当初的用处——HTTP/3 是 HTTP/2 报文层去掉
自由度的版本，所以 HTTP/2 profile 格的最严那一端就是 HTTP/3 的读法。

真正属于 HTTP/3 自己的有三件，其中第一件是本开发找到的**第三处跨版本
不对称**：Host 与 `:authority` 的一致性，RFC 9113 §8.3.1 说的是
「A server SHOULD treat a request as malformed」，RFC 9114 §4.3.1 说的是
「If both fields are present, they MUST contain the same value」。所以
HTTP/3 的合规 profile 必须打开 `mp_host_check`，而 RFC 9113 把它留给实现。
`h3_strictly_stronger_at_host` 给出见证 profile，
`disagreeing_host_accepted_without_the_check` 给出具体报文：同一个
Host 与 `:authority` 不一致的请求，在 RFC 9113 最严档下仍被接受。
前两处不对称记在 §6.1 与 §6.4，这一处补上后，三处都落在「实现共用一个
校验器」这个事实上——所以它们都是 profile 要记的东西。

另外两件是 §4.3.1 要求有强制 authority 成分的 scheme 必须带 authority
（任一来源），以及错误码：报文层的一切畸形都是**流**错误
H3_MESSAGE_ERROR（§4.1.2），而 CONNECT 流上的帧规则是**连接**错误
H3_FRAME_UNEXPECTED（§4.4）。`h3_malformed_is_stream_error` 与
`h3_malformed_never_connection_error` 把这件事证清楚：和帧层、流层
每条判定都杀连接不同，报文层拿不出连接错误，所以一个畸形报文不能被
用来拖垮承载着其他请求的连接。

H3-S4（`theories/H3Settings.v`）补 SETTINGS、初始化顺序与扩展协商，并带出
本开发到目前为止**唯一一个可观测的决策点**。§7.2.4 先说「The same setting
identifier MUST NOT occur more than once in the SETTINGS frame」，紧接着说
「A receiver MAY treat the presence of duplicate setting identifiers as a
connection error of type H3_SETTINGS_ERROR」。于是一个不报错的接收方必须留下
两个值中的一个，而 RFC 没说留哪个——三种读法（报错、留第一个、留最后一个）
都合规，且结果不同：`duplicate_choice_is_observable` 给出三种结果，
`duplicate_choice_changes_the_accept_set` 把它变成两个接收方对同一个字段节
是否可接受的分歧。

这件事值得对照之前每一层的结论来看。从 H1 到 H2 到 H3 的帧层、流层、报文层，
每个决策点都只决定「是否拒绝」，不决定「读出什么」，所以 profile 上的那些
字段都不可观测。这一个不是：它改变接受集。但它仍然不能移动报文边界——
SETTINGS_MAX_FIELD_SECTION_SIZE 只会把一个报文判成畸形，不会把它切在
别处（`oversized_section_is_a_stream_error` 给出它是流错误）。所以它正是
profile 该记的那类东西：会造成实现之间的分歧，但分歧的形式是「收不收」
而不是「边界在哪」。

0-RTT 那两条 MUST 也在这一阶段证了：服务器接受 0-RTT 之后发来的 SETTINGS
既不能降低客户端记住的任何限制（`zero_rtt_reduced_limit_is_settings_error`），
也不能漏掉客户端理解且此前给过的设置
（`zero_rtt_omitted_setting_is_settings_error`），两者都判
H3_SETTINGS_ERROR。把「取消限制」当成放宽而不是收紧、把「凭空加上限制」
当成收紧，是 `no_reduction` 对 option nat 的那四个分支。

H3-S5（`theories/H3Cancel.v`）与 H3-S6（`theories/H3Push.v`）补取消、错误码
与服务器推送。S6 带出 RFC 9114 里一种本开发此前没有记录过的条款形状：
**前提是 SHOULD 的 MUST**。§7.2.5 先说「Clients SHOULD compare the request
header sections for resources promised multiple times」，再说「If a client
receives a push ID that has already been promised and **detects a
mismatch**, it MUST respond with a connection error of type
H3_GENERAL_PROTOCOL_ERROR」。不比较的客户端永远检测不到，于是永远不欠
那个错误，而且仍然合规。`comparison_is_a_decision_point` 在同一对承诺上
给出两种合规结果：一个拆连接，一个照常继续。

这和 §7.2.4 的重复设置是同一类——可观测的决策点——但来源不同：那一处是
RFC 明写了 MAY，这一处是把 MUST 挂在 SHOULD 上，自由度藏在条款的结构里
而不是写在字面上。profile schema 要能表达的正是这两种来源，这也回答了
「RFC 本身的定义漏洞」该怎么被查询到：先把自由度定位成 profile 字段，再在
字段组合上提问。

S5 这边记下的是错误码的性质。§8 要求「use of an error code in an
unexpected context or receipt of an unknown error code MUST be treated as
equivalent to H3_NO_ERROR」，所以一个错误码永远不能让接收方拒绝它本来会
接受的东西——`unknown_code_is_no_error` 与 `normalize_cannot_reject`。
§8 的「MAY 把流错误升级成连接错误」则是另一种形状：`escalation_is_lossy`
说升级之后流错误与连接错误在作用域上不可区分，
`without_escalation_the_scope_is_informative` 说不升级时可区分——所以这个
选择无法从线上恢复，只能记在 profile 里。

### H3-S7：QPACK（`theories/Qpack.v`）

RFC 9204 的 47 条里，28 条已形式化，14 条落在发送方模型（编码器），2 条是
实现上限，1 条是编辑性条款。连上 RFC 9114 那边补掉的 cookie 拆分一条，
范围内 197 条已形式化 124 条，约 63%，S1 到 S7 全部清零，只剩 S8。

QPACK 与 HPACK 共用的部分直接复用 `Hpack.v`：前缀整数、条目大小、驱逐
顺序。`qpack_integers_are_not_truncated` 由 `Hpack.int_cont` 推出，所以
§4.1.1 的「MUST be able to decode integers up to and including 62 bits」在
这个模型里是平凡满足的——模型用 `nat`，没有 62 位上限。

新出现的是四套状态：绝对插入计数、Base、Known Received Count 与阻塞流
计数。静态表的 99 个条目**故意没有抄进来**，索引是参数 `sget`/`dget`：
§3.1 的每一条 MUST 讲的都是索引范围，不是条目内容，抄表只会把 99 行数据
变成证明里的噪声。

#### 第三个可观测决策点

§2.2.1 涉及三个量：解码器当前的 Insert Count、字段节声明的 Required Insert
Count（RIC）、字段节实际引用所需的最小值（expected）。它们做两种不同的比较：
RIC 大于 Insert Count 时流**阻塞**（与 profile 无关，`ric_blocks_iff`、
`ric_block_profile_free`）；能处理时再拿 RIC 与 expected 比，**小**是 MUST 级的
QPACK_DECOMPRESSION_FAILED（`smaller_insert_count_is_always_an_error`），**大**
是「MAY treat this as a connection error」。不行使这个 MAY 的解码器照常解码，
并不阻塞。`larger_insert_count_is_a_decision_point` 在同一个可处理的字段块上
给出两种合规结果：一个拆连接，一个正常接受。这是这条线上的第三个可观测决策点。

（2026-12 按外部评审 F01 修订：此前 `ric_verdict` 只有 expected 与 RIC 两个
参数，把「不行使 MAY」写成了「阻塞」，混淆了上面两种比较；
`larger_insert_count_is_a_decision_point` 证明的是那个错误定义的性质。）

#### 第四处跨文档的严格性不对称

前三处是 RFC 9113 与 RFC 9114 之间的（见 §6.1、§6.4，以及 H3-S3 的
Host/`:authority`）。第四处在 RFC 9114 与 RFC 9204 之间，关于同一个值：
RFC 9114 §7.2.4.2 只禁止**降低**记住的设置，这正是
`H3Settings.compatible` 检查的；RFC 9204 §3.2.3 对
SETTINGS_QPACK_MAX_TABLE_CAPACITY 更严——记住的值非零时必须原样重发，
只有记住零才可以提高，且可以提到任意值。
`qpack_capacity_is_stricter_than_h3_settings` 给出一对设置，
`compatible` 说合规而 §3.2.3 说不合规：只实现 RFC 9114 那条规则的实现会
接受 RFC 9204 要求它拒绝的连接，而且这两条规则分歧的是一整类 SETTINGS
帧，不是某一个值。

#### 顺序保持

§2.1「encoder MUST emit field representations in the order they appear in
the input field section」与 §2.2「decoder MUST emit field lines in the
order their representations appear」是一对。接收侧的那一半由
`decode_section_is_pointwise` 给出：第 n 个字段行只由第 n 个表示决定，
解码器不能重排、丢弃或复制字段行，动态表里有什么都不影响。这一条是
smuggling 方向上要紧的——它把「字段顺序」从压缩层彻底排除出去，
`H2Msg`/`H2Resp` 那边关于字段顺序的结论因此在 H3 上照样成立。

#### 'N' 位

§4.5.4 与 §7.1.3 的四条关于 never-indexed 的要求，在模型里是三个结论：
`never_implies_literal`（置了 N 位的表示必然是字面表示）、
`reencode_stays_literal` 与 `reencode_keeps_the_never_bit`（中间件重编码后
仍是带 N 位的字面表示）。用 HPACK 重编码那一条落回 `H2Enc.never_indexed_octet`。
`the_never_bit_is_invisible_in_the_field` 说 N 位不改变解出来的字段本身，
所以它只影响压缩上下文，不影响报文语义——这也是它不能成为 smuggling
来源的原因。

### H3-S8：发送方模型与 QPACK 编码器（`theories/H3Send.v`）

最后一个阶段。前面七个阶段建的都是接收方：它从流上读出什么、可以拒绝
什么。剩下的 61 条全部约束发送方，而约束发送方的条款只有对着接收方才
有意义，所以这个文件里每条结论都是三种形状之一：

1. 一个发射器加一条「发出的东西被原样读回」（`emitted_frames_are_read_back`）；
2. 一个发射器加一条「前面阶段的接收方接受它」（`h3_emitted_request_accepted`、
   `the_prologue_is_accepted`）；
3. 一个发送方**选择**加一条「这个选择接收方看不见」——这才是让它成为
   profile 字段而不是偏差的理由。

第三种形状对 profile schema 最要紧，而 §8 的归一化规则让它在 H3 上格外
强：未知或用错上下文的错误码必须等同于 H3_NO_ERROR，所以 §4.1.1 那几条
关于错误码的 SHOULD，**无论怎么选都是接收方等价的**
（`a_code_outside_the_space_is_a_clean_close`）。换句话说这些 SHOULD 根本
无法从线上检查，只能记进 profile。

#### 变长整数编码器

`vi` 发一字节与两字节两种形式，覆盖 16383 以内的值，`vi_app` 证明
`H3Wire.varint` 读回的正是写进去的值且不多吃一个字节。RFC 9000 §16 的四
字节与八字节形式解码侧已经支持，编码侧没做：扩展它只改 `vi_app` 的证明，
不改任何别的结论。16383 同时也是 HTTP/2 的默认最大帧长，所以这个范围覆盖
H2 那条线会发的每一帧。

`emitted_frames_are_read_back` 与 `emitted_frames_accepted` 把 S1 的结论
翻到发送侧：帧长由发射器自己写，所以 §7.1 与 §10.8 的长度自洽是构造性的，
不是一个检查。`a_partial_frame_is_not_a_frame` 说发送方不能靠「停下来」
造出一个边界——没发完的帧在流还开着时是 `SMore`，不是帧。

#### 关闭请求流：一条「不得依赖」的条款怎么写

§4.1 的「clients MUST NOT make stream closure dependent on receiving a
response」管的是这个决定**可以读什么**。模型的做法是把响应作为参数交给
这个决定，然后证明它没被用到（`closing_does_not_wait_for_the_response`）；
这是「不得依赖于 X」唯一能被形式化的形状。CONNECT 是例外
（`connect_keeps_the_stream_open`）。

#### SETTINGS 的往返

§7.2.4.2 的「the server MUST include all settings that differ from their
default values」，最强的形式是一个往返：
`emitted_settings_are_read_back` 说一端为自己的状态发出的标识符与值，被
「重复标识符即报错」的那个接收方读回成**恰好那个状态**。一条结论同时覆盖
四条条款：没有重复标识符（否则 `g_error` 会拒）、没有保留标识符
（`emitted_settings_avoid_the_reserved_identifiers`）、非默认值一个不缺、
payload 恰好铺满（`emitted_settings_tile_the_payload`）。

#### QPACK 编码器

这一阶段给的编码器是**完全不用动态表**的那个：每个字段行都发字面表示。
它是合规的（§2.1 的「an encoder MAY insert any entry」与 §4.2 的「MAY
avoid creating an encoder stream」都是许可），而且是唯一不需要建模对端表
状态就能证明往返的那个（`qencode_roundtrip`）。它还顺手满足了
§2.1.2：输出里没有任何动态引用，所以哪条流都不会阻塞，即使对端把
SETTINGS_QPACK_BLOCKED_STREAMS 发成 0（`the_literal_encoder_never_blocks`）。
用动态表的编码器要满足的插入规则则写成了副条件：
`an_acknowledging_encoder_can_always_insert` 说等确认的编码器永远不会被
§2.1.1 挡住，这同时覆盖 §2.1.1、§3.2.2 与 §4.3.1——它们是同一条规则的
三次出现。

§2.2.2.2 那条「容量为零的解码器 MAY 省略 Stream Cancellation」比许可更强：
零容量时没有任何未确认的动态引用，发一个确认本身就是解码器流错误
（`at_zero_capacity_an_ack_would_be_an_error`），所以省略是唯一合规的做法。

#### 结果

RFC 9114 138 已形式化 / 17 有意近似 / 0 待做，RFC 9204 42 / 0 / 0，范围内
197 条做了 180 条，约 91%，八个阶段全部清零。17 条有意近似里有 5 条是
QUIC 负责的动作（中止发送、中止读取），其余是时间窗口、翻译层内容与
`Cache.v` 待接的推送缓存。

H2 那条线 96%、H3 这条线 91%，两边的分母都是逐条抽出来的 BCP 14 句子，
并且都能从网络按字节复现。下一步该回到 profile 本身：把这三个可观测决策点
与四处跨文档严格性不对称写进 schema，然后才是 nginx 那一侧的实现形式化。

## 16. 剩余近似的收尾

H2-S7、H3-S8 之后还剩 H2 的 8 条、H3 的 17 条有意近似。按原因分成五类，前四类都已形式化：

| 类别 | 条目 | 做法 |
| --- | --- | --- |
| 缓存层没接上 | H2 222，H3 100 | `theories/PushCache.v`：推送响应的存储判定就是 `Cache.may_store`，以被承诺的请求作请求；推送层已经保证方法是 GET/HEAD（`h2_accepted_promise_is_get_or_head`、`h3_pushable_is_get_or_head`） |
| 翻译层 | H2 181、183、212，H3 51、57、69、71、77 | `theories/Translate.v`：HTTP/1.1 请求到 H2/H3 字段节的转换函数，逐条证明 `:authority` 的构造、asterisk-form 不带 `:authority`、无强制 authority 的 scheme 不带 `:authority` 与 Host、去掉连接专用字段，以及降级时 Host 取自 `:authority`。`theories/EarlyResponse.v`：把流的两个方向接起来，证明服务器可以在请求收完之前发完响应、可以先回错误响应再重置，客户端保留重置前收到的完整响应；「不依赖请求剩余部分」作为服务器一侧的前提陈述 |
| 严格度与取值 | H2 215、216，H3 26、126、128、139、145 | 发送方一侧的伪头 MUST（`H2Enc.emitted_authority_has_no_userinfo`、`emitted_path_is_not_empty`）；Transfer-Encoding 判 H3_MESSAGE_ERROR（`H3Msg.transfer_encoding_is_malformed`）；中止码（`Schema.abort_read_code_reads_as`）；先读流类型、先读推送流头的必要性（`H3Stream2.discarding_before_the_type_misses_an_error`、`aborting_before_the_push_header_misses_reuse`） |
| URI 规范化 | H2 211 | `H2Msg.auth_norm`：大小写、百分号编码、空端口与默认端口；接收方比较 Host 与 `:authority` 时用它（`host_agrees_n`），发送方仍要求逐字节相同。HTTP/3 的 §4.3.1 要求「same value」，逐字节比较，所以这里又多一处 H3 比 H2 严的地方（`H3Msg.h3_stricter_than_h2_on_spelling`） |
| 模型陈述不了 | H2 33，H3 39、92、153、154、176、192 | 记为「有意近似（永久）」，理由写在需求表的状态列：QUIC 的动作、部署事实、RFC 没给出的时间窗口或信号 |

结果：H2 224/225（约 99.6%），H3 191/197（约 97%）。剩下的 7 条是永久近似。
