# HTTP/2 与 HTTP/3 的分帧与翻译语义（设计稿）

本文是 `docs/profile-design.md` 里「跨版本分层」一节的展开：把 H2（RFC 9113 + HPACK RFC 7541）和 H3（RFC 9114 + QPACK RFC 9204）接到现有的决策点目录和分帧一致查询上，并把代理的 **H2/H3 → HTTP/1.1 翻译**作为单独一层形式化。它只定义形状、决策点和要证的定理，不含实现；`theories/Downgrade.v` 是与本文配套的、能编译的 schema 骨架。

读本文前的前提：H1 片段里 `Ambiguity.req_unique` 已经证明「任何两个 RFC 内 profile 接受时切出同一个请求」，也就是**当前片段内 RFC 没有留下分帧歧义**。所以走私要么来自实现偏差，要么来自还没形式化的部分。本文的结论是：**翻译层（T 层）里确实存在 RFC 内的自由度组合会导致后端重新分帧**，并给出三个候选见证点（§7），这是本设计稿最主要的发现。

## 1. 范围

做：

- H2 的帧层（W）、H3 的帧层（W），到「一条流上的一个报文」为止。
- H2/H3 的报文合法性判定（M，RFC 9113 §8.1–8.3 / RFC 9114 §4.1–4.3），即 malformed 的定义。
- H2/H3 → H1 的翻译（T），代理重新序列化给后端。
- 这三层上的决策点，以及它们在现有 profile schema 里的位置。

不做（本设计稿只标出接口）：

- HPACK/QPACK 的解码正确性证明（F 层）。见 §5：**无走私定理不需要 HPACK/QPACK 的任何性质**，它们只作为参数出现。
- 响应方向、服务器推送、CONNECT 隧道、扩展 CONNECT（RFC 8441）。响应方向按 `profile-design.md` 留在 M5。
- QUIC 传输层。H3 的 W 层以「一条 QUIC 双向流上的有序字节流 + 一个干净/异常结束标记」为输入，QUIC 的可靠性和加密是可信基。
- 优先级、流控、SETTINGS 协商过程。只有 SETTINGS 里影响合法性判定的几项（`MAX_FRAME_SIZE`、`MAX_FIELD_SECTION_SIZE`、`QPACK_BLOCKED_STREAMS`）作为 profile 参数出现。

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
- RFC 9114 **没有**这个两档结构。H3 只在 §4.2 要求小写、在 §10.3 要求「含非法字段名/值的报文 MUST 视为 malformed，合法字符由 field-content ABNF 定义」。按字面，**H3 只有「完整验证」一档**。于是：一个把 H2 的最小验证器复用到 H3 的实现，在 H3 上是不合规的。这是一个值得单独记下来的跨版本不对称，也是 profile schema 必须允许「同一种决策在不同版本有不同取值类型」的直接证据（§9）。

### 6.2 伪头字段值的验证：RFC 9113 的一处空白

这是本设计稿里最可能构成 **RFC 层歧义**的一条。链条如下：

1. §8.3：「Pseudo-header fields are not HTTP header fields.」
2. §8.2.1 的最小验证通篇说的是 "field names and values"。
3. §8.1.1 列举 malformed 的原因时，写的是 "invalid field names and/or values (**in certain circumstances; see Section 8.2**)"——没有提伪头值。
4. §8.3.1 只说请求「MUST include exactly one **valid** value for `:method`、`:scheme`、`:path`」，而 "valid" 在这里没有操作化定义，也没有指向任何 ABNF。

按字面组合起来：**一个 H2 接收端是否必须拒绝 `:method` 值里含 SP、或 `:path` 值里含 CR LF 的请求，RFC 9113 没有给出判定。** 对照 RFC 9114 §4.1.2，它把 "invalid values for pseudo-header fields" 明确列进了 malformed 的原因清单——H3 补上了这个空白。

公开的降级走私向量正是落在这里：`:method` 里塞空格以注入一整条请求行、`:path` 里塞 `HTTP/1.1\r\n` 以注入新请求行（PortSwigger, *HTTP/2: The Sequel is Always Worse*）。现有文献把它们记为「实现的 bug」。本设计的立场是：**它们至少一部分是 RFC 9113 的定义漏洞**，可以在不使用任何偏差的情况下，用两个 RFC 内 profile 构造出翻译后的分帧分歧。这正是 `profile-design.md` 里预留的 `Ambiguous` 见证，而且是第一个。

这个读法需要确认（§10 第 1 条）。另一种读法是 §8.3.1 的 "valid value" 已经蕴含「按 RFC 3986 / RFC 9110 的相应语法验证」，那么它只是一处措辞不严，不构成自由度。两种读法在 schema 里的区别只有一处：`H2PseudoValueValidation` 的 RFC 取值是三档还是一档。

### 6.3 Content-Length 与 DATA 总长

§8.1.1（H2）/ §4.1.2（H3）：CL 值不等于 DATA 载荷长度之和 → malformed；定义为无内容的报文 MAY 带非零 CL。中间件 MUST NOT 转发 malformed 报文。

结论是正面的：**H2.CL 型走私在 RFC 内不可能构造**，它必须违反一条 MUST，所以它是实现偏差而不是 RFC 漏洞。进目录的只有一处自由度：这个检查是在收齐 DATA 之后做（只能如此，因为要知道总长），还是流式处理时提前转发了一部分——RFC 明确承认「中间件可能在发现错误之前就转发了不完整的报文」（§8.1.1）。所以决策点是 `H2ClCheckTiming`，取值 `AtEnd | Progressive`，**影响面是下游边界**：`Progressive` 的前端在发现 CL 不一致之前已经把带错 CL 的头部发给后端了。这一条是 RFC 内的，而且影响下游分帧——它是 §7 的三个候选见证之一。

### 6.4 Host 与 `:authority`

- H2 §8.3.1：接收端 MUST NOT 用 Host 决定目标 URI（当 `:authority` 存在）；服务器 **SHOULD** 把 Host 与 `:authority` 指向不同实体的请求视为 malformed；转发到 H2 的中间件 **MAY** 保留任何 Host 字段；需要生成 Host（例如构造 H1 请求）时 MUST 用 `:authority` 的值，并替换已有的 Host。
- H3 §4.3.1：两者都在时 **MUST** 相同；转成 H1 时 MUST 由 `:authority` 复制出 Host（若无）。

H2 这里的 SHOULD + MAY 组合允许一个 RFC 内部署：前端不检查两者一致，后端按 Host 路由。这造成的是**路由分歧**而不是分帧分歧。建议把它作为第二类查询 `RouteAgree` 单列，不混进 `Agree`（§10 第 3 条要确认）。H3 在这一点上又比 H2 严（MUST 相同）——第二处跨版本不对称。

## 7. T 层：翻译，以及三个 RFC 内候选见证

T 层是代理把它接受的 `request` 重新序列化成 H1 字节流。RFC 9113 §8.3.1 对此只规定了两件事（Host 必须取自 `:authority`、必须替换已有 Host），其余**全部未规定**。这是整个设计里自由度最大的一层，也是歧义最可能真实存在的地方。

要建模的翻译决策点（完整列表见 §8）：

- **request-target 的构造**：由 `:path` 原样作为 origin-form，还是由 `:scheme` + `:authority` + `:path` 拼成 absolute-form（RFC 9112 §3.2.2 允许代理用 absolute-form）。两者都在 RFC 内。
- **伪头值是否重新验证/重新编码**：`:path` 原样写出，还是按 RFC 3986 重新百分号编码。RFC 未规定。
- **trailer 的处理**：RFC 9110 §6.5.1 给出三种做法——丢弃（「in most cases, the trailers are simply discarded」）、缓冲整个报文后把 trailer **有条件地**合并进头部（「MUST NOT merge ... unless the recipient understands the corresponding header field definition and that definition explicitly permits ... how trailer field values can be safely merged」）、或用 chunked 在 H1 侧重新发出 trailer。RFC 9113 对 H2→H1 的 trailer 翻译**一字未提**。
- **内容的分帧方式**：H1 侧用 Content-Length（值取 DATA 总长，或原样沿用收到的 CL）还是 chunked。H2 没有 chunked，所以这一步是代理自己选的，RFC 未规定。
- **连接专用字段的生成**：H1 侧是否发 `Connection: close` / `keep-alive`。H2 侧这些字段 MUST NOT 出现，H1 侧由代理自行决定。
- **Cookie 的拼接**：多个 cookie 字段进入非 H2/H3 上下文前 MUST 用 `"; "` 拼成一个（§8.2.3，H3 §4.2.1）。无自由度，但是一个偏差挂载点。
- **TE: trailers 的去留**：H1→H2 方向 MUST 删连接专用字段；H2→H1 方向 RFC 没说 TE 怎么办。未规定。

**三个 RFC 内候选见证**（要在 Rocq 里构造出来，或者证明构造不出来）：

1. **trailer 合并 × trailer 里的分帧字段**。前端按 RFC 内取值选择「把 trailer 合并进头部」，若合并的判据实现成「所有 trailer 字段都合并」（RFC 9110 §6.5.1 的 MUST NOT 是对合并条件的限制，但 H2 侧并不禁止 trailer 里出现 `content-length`——§8.2.2 禁的是 `transfer-encoding` 等连接专用字段，`content-length` 不在那张表里），则一个带 `content-length: 0` 头部、trailer 里带第二个 `content-length: N` 的 H2 报文，翻译后在 H1 侧出现两个 CL。后端按 `cl_duplicates`（现有决策点）处理：同值合并或拒绝；不同值则是 400。要确认的是能否让后端切出不同边界而不是拒绝——这需要配合 `te_with_cl`。**这一条是本设计里最像真歧义的候选。**
2. **CL 检查时机（`Progressive`）× 后端按 CL 分帧**。前端流式转发，把 `content-length: N` 的头部先发给后端，随后发现 DATA 总长不是 N，于是按 MUST 不再转发——但后端已经在等 N 字节，会把后面的内容（可能是下一个请求的字节，在 H1 侧）当作 body。这一条的成立依赖前端在同一条 H1 连接上复用，所以它同时是对 `Agree` 的连接级陈述的检验。
3. **伪头值验证（§6.2 的读法一）× `:method`/`:path` 注入**。若 `H2PseudoValueValidation` 的 RFC 取值包含「只做 §8.2.1 的最小验证、不管伪头」，则含 CR LF 的 `:path` 被原样写进请求行，后端切出两个请求。这一条的成立完全取决于 §10 第 1 条的读法。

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
| `H2FieldNameValidation` | 9113 §8.2.1（MUST 最小 / SHOULD 完整） | `Minimal \| Full` | 下 |
| `H2FieldValueValidation` | 9113 §8.2.1 | `Minimal \| Full` | 下 |
| `H2PseudoValueValidation` | 9113 §8.2.1 + §8.3.1（见 §6.2） | `None \| Minimal \| Full`（待确认） | 下 |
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
| `H3FieldValidation` | 9114 §4.2 + §10.3 | `Full`（`unit`，见 §6.1） | 下 |
| `H3PseudoValueValidation` | 9114 §4.1.2（明确列入 malformed） | `unit` | 下 |
| `H3ClCheckTiming` | 9114 §4.1.2 | `AtEnd \| Progressive` | 下 |
| `H3AuthorityHostAgree` | 9114 §4.3.1（MUST 相同） | `unit` | — |
| `H3MaxFieldSection` | 9114 §4.2.2（MAY） | `option nat` | — |
| `H3QpackBlockedStreams` | 9204 §5（SETTINGS） | `nat` | — |
| `H3TruncatedLastFrame` | 9114 §7.1（MUST 连接错误） | `unit` | — |

H3 的表里 `unit` 比 H2 多，是 §6.1、§6.4 两处不对称的直接体现：**H3 在报文合法性上比 H2 严，自由度更少**。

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
| `:method` 含 SP，注入请求行 | `H2PseudoValueValidation` | `Rfc None`（读法一）或 `Dev` | 待定（§6.2） |
| `:path` 含 CR LF | `H2PseudoValueValidation` | 同上 | 待定 |
| 两个 `:path` | `H2TrailerPseudo` 同族（伪头重复 MUST malformed） | `Dev (AllowDupPseudo)` | 否 |
| 额外的 `host` 与 `:authority` 并存 | `THostFromAuthority` | `Dev (KeepBoth)` | 否（MUST 替换） |
| CL 与 DATA 总长不符而仍转发 | `H2ClCheckTiming` | `Dev (NeverCheck)` | 否 |

七条里五条明确在 RFC 之外（违反 MUST），两条取决于 §6.2 的读法。这正说明现有文献里的「H2 走私」绝大多数是实现 bug；而本设计稿要找的 RFC 层歧义在 §7 的三个候选里，它们都**不在**公开向量表中——因为它们不需要任何实现 bug，所以也不会出现在以 bug 为单位的漏洞报告里。这一点如果成立，是形式化方法相对差分测试的一个具体收益。

## 9. profile schema 要改的三处

骨架 `theories/Downgrade.v` 已经把下面三处写成能编译的定义，所以它们不是推测。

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

另外两条确认 schema **够用**：

- 偏差词汇按点设计、不够用时退回 `Opaque`，在 H2 上经检验是够的：§8 最后一张表里的六种具体偏差都写成了有限词汇（字节类或小枚举），没有一条需要 `Opaque`。
- 同一种决策在不同版本取值类型不同（§6.1 的 H2 两档 vs H3 一档），用「每个点自带取值类型」的 schema 天然支持；如果当初把 schema 写成全局布尔枚举，这里就要重构。

## 10. 待确认的选择

1. **§6.2 的读法。** RFC 9113 对伪头值的验证是真空白（于是 `:method`/`:path` 注入是 RFC 层歧义，`H2PseudoValueValidation` 取三档），还是 §8.3.1 的 "exactly one valid value" 已经蕴含按语法验证（于是它只是实现 bug，取一档）？**倾向：按三档建模**，理由是 RFC 9114 在同一位置明确补了这句话，说明 9113 的缺失是实质的；而且三档建模下仍可以证「若取 `Full` 则无分歧」，一档建模则直接丢掉这个结论。
2. **T 层先于 F 层。** 先做 T 层（翻译）和 M 层（合法性），HPACK/QPACK 继续当参数，不证解码器。理由见 §5：无走私定理不需要它们的任何性质。
3. **路由分歧是否纳入范围。** §6.4 的 Host/`:authority` 不一致造成的是路由分歧，不是分帧分歧。**倾向：单列 `RouteAgree` 查询，本阶段只定义不证**，避免把两类问题混在一个定理里。
4. **H3 的优先级。** H3 的 W 层比 H2 简单（一条流一个请求），M 层比 H2 严，所以 H3 能贡献的新歧义很可能只有「同一套 T 层决策点」。**倾向：H3 只做 W 层和 M 层的定义 + 跨版本不对称的两条结论（§6.1、§6.4），T 层与 H2 共用**，不单独做 H3 的翻译证明。
5. **`Catalogue.v` 的改动排期**（§9 第 1 条）：等 H1 扩展那条线合并后再动，还是现在就动并由那条线 rebase？**倾向：等它合并。** 本设计稿与骨架文件都不触碰现有文件。

## 11. 落地顺序

1. 本设计稿 + `theories/Downgrade.v` 骨架（schema 验证，不含语义）。← 当前 PR
2. H2 的 W 层：帧解码 + CONTINUATION 拼接 + 流分组，证 §2 的两条定理。
3. H2 的 M 层：malformed 判定，决策点按 §8 落地。
4. T 层：`serialize`，以及 `TransAgree` 的定义；构造 §7 的三个候选见证，或证明它们构造不出来。
5. H3 的 W、M 层，以及 §6.1、§6.4 的两条跨版本不对称结论。
6. HPACK 解码器正确性（F 层），之后 QPACK。
7. 局部性引理在新影响面标注下的重新陈述与证明。

---

参考（RFC 原文为规范依据，其余为背景）：

- RFC 9113 §4、§6、§8；RFC 9114 §4、§7、§10.3；RFC 9110 §5.1、§5.5、§6.5；RFC 9112 §3.2、§7.1；RFC 7541；RFC 9204。
- PortSwigger, *HTTP/2: The Sequel is Always Worse*，<https://portswigger.net/research/http2>（§8 最后一张表的向量来源，仅用于 schema 覆盖检验）。
