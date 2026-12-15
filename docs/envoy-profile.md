# Envoy 1.40.2 的 H1 profile（读源码 + 实测，profile 本身没有证明）

**这份 profile 不是证明出来的。** nginx 和 HAProxy 的 profile 来自精化证明：先按 C 代码写函数模型，再证明模型恰好等于「规范 + 登记的偏差」，证不过的目标就是偏差，最后的全局定理说明没有漏登的偏差。Envoy 这里没有函数模型，profile 与真实 Envoy 的一致性没有证明——和 `docs/tomcat-profile.md`（Tomcat）、`docs/curl-profile.md`（curl）一样。每个决策点的取值是**读 Envoy 和它内置的 QUICHE BalsaFrame 源码**得出的，然后**在真实的 Envoy 上实测**（在这个 profile 加 D1–D7 之上证明的定理见 `docs/pair-envoy.md`）：把同一批报文发给以反向代理模式运行的官方 `envoy` 二进制，把它转发给上游的请求序列，和按这份 profile 运行的抽取规范（`fvh_server envoy`）切出的请求序列逐条比较，凡是不一样的都归到下面某一条偏差或限制里。

为什么不证？Envoy 的 H1 codec 是 C++（`source/common/http/http1/`）叠在 QUICHE 的 `BalsaFrame`（C++）上。C++ 没有 nginx 走的 VST、也没有 HAProxy/httparse 走的 Aeneas 那样现成的到 Rocq/Lean 的通道，所以只能读源码 + 实测，和 Tomcat 一样。

所以这份 profile 能说的是：

- 在测过的约 2300 个报文上，Envoy 与 `spec envoy_profile` **没有一个报文让两边都接受却切出不同的请求流**（`differ` 为 0）；
- 两边每一处「一方接受、另一方拒绝」的差异，都被下面的偏差表或限制表解释了，没有未归因的差异（差分里 `unexplained` 为 0）。

它不能说的是：Envoy 没有别的偏差。实测只覆盖生成器和语料碰到的输入；完整性要靠精化证明，这里没有做。

| 项 | 内容 |
| --- | --- |
| 版本 | Envoy v1.40.2（commit b2d89e0a），官方 `envoy-1.40.2-linux-x86_64` 二进制 |
| 解析器 | QUICHE `BalsaFrame`（bazel 依赖 `quiche` 0.0.0-261006-9e60ac2.envoy，commit 9e60ac2）。Envoy 自 v1.33 起 H1 codec 固定用 BalsaParser，旧的 nodejs/http-parser 路径已删除。**Envoy 从未用过 llhttp**，和 Node.js profile 不共享解析器层 |
| 配置 | 默认 HTTP/1.1 codec（`codec_type: HTTP1`），反向代理，一条 catch-all 路由；不开 `accept_http_10`、`allow_chunked_length`、`allow_custom_methods`，`strict_chunk_parsing` 取默认 |
| Profile | `theories/EnvoyProfile.v`：`envoy_profile`（RFC 选择）、`envoy_cdev`（chunk 偏差词汇）、`envoy_hdev`（字段行偏差词汇）。在它之上的定理：`theories/EnvoyReq.v`（Envoy 作接收方，D1–D7 见证）、`theories/EnvoyPair.v`（配对），见 `docs/pair-envoy.md` |
| 实测（请求方向） | `diff/envoy.py`，目标配置 `diff/targets/envoy/`，结果 `diff/results/envoy/report.md` |
| 实测（响应方向） | `diff/envoy_resp.py`，结果 `diff/results/envoy/response.md` |

Envoy 是代理，所以请求接收和响应转发两个方向都要覆盖。下文先讲请求接收（分帧在这一方向决定），再讲连接管理和响应转发。源码位置：BF = `quiche/balsa/balsa_frame.cc`，BP = `source/common/http/http1/balsa_parser.cc`，CI = `source/common/http/http1/codec_impl.cc`，VP = `quiche/balsa/http_validation_policy.h`（默认成员值），HP = `quiche/balsa/header_properties.h`。Envoy 在 BP:180-205 设定校验策略。

## Envoy 的解析分两层

和 Tomcat 一样，Envoy 收到请求要过两层，写 profile 时要分开看：

1. **BalsaFrame（QUICHE）**：`ProcessHeaders` 逐行读请求行和字段节，`ParseHTTPFirstLine`/`ParseOneIsland` 切请求行三段，`FindColonsAndParseIntoKeyValue` 读字段，chunked 状态机（`READING_CHUNK_*`）读分块体。分帧完全在这一层决定。Envoy 用 `kError` 级别的非法字符检查（`CheckHeaderLinesForInvalidChars`）。
2. **Envoy codec（`balsa_parser.cc` + `codec_impl.cc`）**：BalsaFrame 的回调里 Envoy 再做方法校验（`isMethodValid` 白名单）、target 校验（`isUrlValid`，字节类而非 RFC 文法）、版本校验（`isVersionValid`）、字段名 token 校验（`isHeaderNameValid`）、值里去掉 CR/LF（BP:470）、以及 Transfer-Encoding/Content-Length 的最终裁决（CI:904、CI:919）。非 1.1 版本在 `checkProtocolVersion`（CI:1166）被当成 HTTP/1.0 处理。

## 决策点上的取值

| 决策点 | 取值 | 依据 | 实测 |
| --- | --- | --- | --- |
| `PtLineEnd PStart`（请求行裸 LF） | `true` | BF 的 framing 在单个 `\n` 上触发 | ✓ |
| `PtLineEnd PFields`（字段节裸 LF） | `true` | BF `HeaderFramingFound` 认 `\n\n`（kValidTerm2） | ✓ |
| `PtLineEnd PTrailer`（trailer 裸 LF） | `true` | `READING_TRAILER` 用同一个 `HeaderFramingFound` | ✓ |
| `PtSkipLeadingEmpty` | `true` | BF `ProcessHeaders` 的 `saw_non_newline_char_` 循环跳过请求行前任意一串 CR/LF（单独 CR 也跳，见偏差 D1） | ✓ |
| `PtLenientRequestLine` | `true` | BF `ParseOneIsland` 以「一串 ≤ `' '` 的字节」分隔三段。SP/HTAB/CR 作分隔被接受；VT/FF 被 `ParseOneIsland` 当分隔但随后被非法字符检查拒掉，见限制 L3 与 schema 缺口 G1 | ✓（SP/HTAB/多 SP/CR）；VT/FF 见限制 |
| `PtConsumeWsLines` | `false` | BF `ProcessHeaderLines`：首行以 SP/HTAB 开头时 key 为空/带空格 → INVALID_HEADER_FORMAT，400 | ✓ 400 |
| `PtObsFold PFields` / `PTrailer` | `true` / `true` | 续行被并入该字段（`disallow_header_continuation_lines=false`），BP:470 再去掉值里的 CR/LF；并入后保留续行开头的 SP/HTAB，见 schema 缺口 G5 | ✓ |
| `PtTeWithCl` | `false` | CI:904 Transfer-Encoding 与 Content-Length 并存 → 400（除非开 `allow_chunked_length`，默认关） | ✓ 400 |
| `PtClDuplicates` | `false` | VP `disallow_multiple_content_length=true`（BP:184）：两行 Content-Length → 400，即使值相同 | ✓ 400 |
| `PtTeInHttp10` | `false` | HTTP/1.0 默认整体被拒（426，CI:1166），所以 HTTP/1.0 带 TE 在默认配置里走不到体的裁决 | ✓（426） |
| `PtOtherCodings` | `false` | CI:919 Transfer-Encoding 值不是精确的 `chunked` → 501（`validate_transfer_encoding` 在 BP 为 false，所以 Balsa 不拒，codec 拒） | ✓ 501 |
| `PtBareCr`（三处）/ `PtBareCrChunk` | `false` | BF 从不把单独 CR 当行终止符（framing 要 `\n`）；VP `disallow_lone_cr_in_chunk_extension=true`（BP:187）→ chunk 行里 CR 后非 LF，400。值里的单独 CR 不是终止符而是被 BP:470 剥掉，可能把下一行并进值，见偏差 D3、缺口 G6 | ✓ 400（chunk） |
| `PtNulSp`、`PtCtl`（字段、trailer） | `false` | HP `kInvalidHeaderCharList` 含 NUL 与其余 C0 控制符（HTAB/LF/CR 除外）和 DEL；BF 以 `InvalidCharsLevel::kError` 检查 → INVALID_HEADER_CHARACTER，400。NUL 被拒而不是换成 SP；obs-text（≥0x80）不是 CTL，接受 | ✓ 400 / obs-text ✓ |
| `PtUserinfo` | `true` | BF `IsValidTargetUri` 接受带 `://` 的 absolute-form，userinfo 被接受并在改写成 origin-form 时丢弃 | ✓ |
| `PtChunkedParams` | `false` | CI:919 把整个 TE 值和 `chunked` 大小写不敏感比较：`chunked;a=b` 不相等 → 501 | ✓ 501 |
| `PtWsColon` | `false` | HP `kInvalidHeaderKeyCharList` 含 SP：冒号前的空格是非法 key 字节 → INVALID_HEADER_NAME_CHARACTER，400 | ✓ 400 |
| `PtCompParams` | `false` | 不接受任何压缩 transfer coding（CI:919，501） | ✓ |

偏差词汇上：`envoy_hdev` 开 `strip_lone_cr`（值里单独 CR 被去掉，D3）和 `fold_keeps_ws`（折行原样接上、保留开头空白，D4），其余同 `rfc_hdev`（名字必须是 token，坏名字是 400 从不忽略；值在 CRLF 或 LF 结束；两端去 SP/HTAB）。`envoy_cdev = mkChunkDev true false (Some (2^64-1)) false false`：`ext_skip`（chunk-size 后的扩展被跳过不按 `chunk_ext` 文法校验，但单独 CR/LF 仍被拒），不选 `trailer_skip`（trailer 当字段解析，坏 trailer 是 400），`size_limit` 记为 2^64−1（chunk-size 累加进 64 位 size_t，溢出 400，见 G2）。

## 偏差：Envoy 接受、任何 RFC profile 都不接受

| # | 行为 | 见证 | 源码 | 影响 |
| --- | --- | --- | --- | --- |
| D1 | 请求行前的单独 CR 被当作空行跳过 | `\r\r\nGET /1 HTTP/1.1 …` | BF `ProcessHeaders` 的 `saw_non_newline_char_` 循环 | 请求从哪个字节开始会和别的实现不同；与 nginx、Tomcat 的同名偏差相同 |
| D2 | chunk 后的多余字节（`strict_chunk_parsing` 默认关）被容忍 | `3\r\nabcXX\r\n0\r\n\r\n` | BF `READING_CHUNK_TERM`，VP `disallow_stray_data_after_chunk` 默认 false | Envoy 接受并按 chunked 重新分帧；RFC 侧（`Spec.Chunked` 要 CRLF）整个拒绝。开 `envoy.reloadable_features.strict_chunk_parsing` 后变成 400 |
| D3 | 字段值里的单独 CR（CR 后非 LF）被剥掉，后面的字节并进该值 | `X: b\rY: c\r\n` → 值 `bY: c`，`Y` 这一行消失 | BP:470 去掉值里的 CR/LF | 改变字段语义而非请求的 method/target/body 边界；是 Kettle「头部混淆」探测的一种形状（一跳看到 `Y`、另一跳看不到） |
| D4 | obs-fold 续行并入值时保留开头的 SP/HTAB | `X: 1\r\n\t2\r\n` → 值 `1\t2` | BF 续行并入 + BP:470 只去 CR/LF（`sanitize_obs_fold` 为 false） | 值里多一个 HTAB；不改边界。见缺口 G5 |
| D5 | chunk 行扩展为空或缺分号时被跳过 | `3 \r\n…`、`3;\r\n…` | BF `READING_CHUNK_EXTENSION`，VP `require_semicolon_delimited_chunk_extension` 默认 false | RFC 侧 `chunk_ext` 文法拒绝，Envoy 接受并重新分帧（`envoy_cdev` 的 `ext_skip` 记这一条） |
| D6 | 重复的 Host 字段被转发 | `Host: a` + `Host: b` | Envoy 不在 codec 层拒绝重复 Host | RFC 9110 §7.2 要求对多个 Host 回 400；`spec envoy_profile` 拒绝，Envoy 转发 |
| D7 | target 与 Host 的字节级校验比 RFC 文法宽 | `GET /w[/ …`（path 带 `[`）、`Host: a_b` | BF `IsValidTargetUri`/`isUrlValid` 用字节类（`!`..`~` 加 HT/FF）而非 RFC 3986 文法；Host 不按 `uri-host` 文法校验 | 只改接受与否，不挪边界。与 Tomcat 的 Catalina 限制方向相反（Envoy 更宽）。见缺口 G4 |

D1 在 nginx、Tomcat 上也有。D3、D4 是字段语义偏差（不改 method/target/body 边界），所以不出现在请求方向的差分「切出不同请求」里；差分脚本对它们单列见证（`dev-lone-cr-in-value` 等）。D7 是 `gen` 语料里 `envoy-wider` 的大头：生成器按 RFC 文法造 target 和 Host，很多落在 Envoy 接受、strict spec 拒绝的区间。

## 限制：RFC profile 接受、Envoy 拒绝

限制不是偏差：Envoy 拒绝了 RFC 允许接受的报文，回 4xx/5xx 并关闭连接，不会挪动边界。

| 行为 | 见证 | 源码 |
| --- | --- | --- |
| HTTP/1.0、HTTP/0.9，以及任何非 `HTTP/1.1` 版本（1.2、1.9…）→ 426（默认 `accept_http_10` 关） | `GET /1 HTTP/1.0`、`GET /1`、`GET /1 HTTP/1.2` | CI:1166，`isHttp11()` 为假即当 1.0 |
| 方法不在硬编码白名单上 → 400（默认 `allow_custom_methods` 关） | `FOOBAR /1 HTTP/1.1`、`G!T …` | BP:60 `isMethodValid`，35 个方法的白名单 |
| 请求行里的 VT/FF（以及其它 C0 控制符）→ 400（非法字符检查） | `GET\x0b/1 HTTP/1.1` | BF `CheckHeaderLinesForInvalidChars` 扫到首行里的 HP `kInvalidHeaderCharList` 字节 |
| 请求行多出第四段 → 400（版本非法） | `GET /1 HTTP/1.1 x` | BF 三段切分后 part3 含尾随字节，`isVersionValid` 失败 |
| Transfer-Encoding 与 Content-Length 并存 → 400 | `TE: chunked` + `CL: 3` | CI:904 |
| Transfer-Encoding 值不是精确 `chunked`（identity、gzip,chunked、chunked;a=b、多行 TE）→ 501 | `Transfer-Encoding: identity` | CI:919 |
| 两行 Content-Length（即使值相同）→ 400 | `CL: 3` + `CL: 3` | VP `disallow_multiple_content_length` |
| Content-Length 非纯数字（带 `+`、内嵌空格），或超过 size_t | `CL: +3`、`CL: 3 3`、23 位数字 | BF `ProcessContentLengthLine` |
| chunk-size 超过 2^64−1 → 400（规范的自然数无上限，会一直等内容） | 17 个 `f` | BF `READING_CHUNK_LENGTH`，CHUNK_LENGTH_OVERFLOW |
| chunk 行里单独 CR/LF、或 chunk-size 前有空白 → 400 | `3;a\rb`、` 3\r\n` | VP `disallow_lone_cr/lone_lf_in_chunk_extension`，BF chunk-size 扫描 |
| 值里 HTAB 以外的 CTL、字段名里的 obs-text/DQUOTE/SP → 400 | `X: a\x01b`、`X\xffA: b`、`X"A: b` | HP 非法字符表、BP:168 `isHeaderNameValid` 的 token 检查 |
| 字段行、trailer 行缺冒号 → 400 | `nocolon\r\n` | VP `require_header_colon`（BP:182） |
| target 的字节级校验拒绝 RFC 文法允许的 absolute-form | `GET o:x%Ed/… HTTP/1.1`、`OPTIONS http://%f0:/? …` | BF `isUrlValid` 比 RFC 3986 严（方向与 D7 相反） |

## 连接管理

默认配置里 Envoy 对客户端连接的处理（`source/common/http/conn_manager_impl.cc`、`conn_manager_utility.cc`）：

- HTTP/1.1 默认保持连接；客户端 `Connection: close` 则这次响应后关闭（实测 `connection-close` 用例：Envoy 转发后关闭客户端连接）。
- 逐跳字段（Connection 列出的、以及 Connection/Keep-Alive/Transfer-Encoding/Upgrade 等）在转发前被去掉（`conn_manager_utility.cc:145` `removeTransferEncoding` 等），上游看不到。
- `Connection` 头被 `sanitizeConnectionHeader`（CI:1193）校验，列出非法 nominated 头 → 400。

这些对应 `theories/Server.v`、`theories/Sender.v` 里 RFC 侧的连接规则，和 nginx/HAProxy 的连接模型（`NgxConn`/`HapConn`）同类，但 Envoy 这里没有函数模型，只读源码 + 实测。

## 响应转发

Envoy 读上游响应、写回客户端的行为（`diff/envoy_resp.py`，一个 raw 上游返回构造好的响应字节，看 Envoy 写回什么；结果 `diff/results/envoy/response.md`）：

| 上游响应 | Envoy 写回客户端 |
| --- | --- |
| `Content-Length: 3` + `abc` | 原样 `content-length: 3` |
| `Transfer-Encoding: chunked` | 原样 chunked |
| 无 CL 无 TE，读到关闭（close-delimited） | 对 HTTP/1.1 客户端**重新编码成 chunked**（`9\r\nbodybytes\r\n…`），和 nginx 一样把未知长度显式化 |
| HEAD 的响应（有 CL 无体） | `content-length: 3`，无体 |
| `Content-Length: 20`，体里嵌了像第二个响应的字节 | **一个**响应，20 字节体；嵌入的 `HTTP/1.1 …` 留在体里，不拆成第二个响应 |
| `Content-Length` + `Transfer-Encoding` 并存 | **不转发**：502 |
| 204 带 `Content-Length` | **不转发**：502 |
| 1xx（103）带 `Content-Length` | **不转发**：502 |

关键结论：在这些用例上，响应流里被 Envoy 框出的响应数始终是 1（`responses_framed=1`），**没有响应拆分**；畸形的上游响应（TE+CL、204/1xx 带 CL）一律 fail-closed 回 502，而不是把一个下游能两种读法的报文透传出去。

这正是 `theories/RSer.v` 的 `no_response_splitting_through_proxy`、以及 `NgxFwd.ngx_fwd_no_split`/`HapFwd.hap_fwd_no_split` 证明的 RFC 层性质在 Envoy 上的实测对应。那几条定理证明的是「合规转发不可能拆出第二个响应」；Envoy 这里是读源码 + 实测，把那几条定理当作 RFC 层的底。

## schema 表达不了的地方

| # | 缺口 | 现在怎么处理 | 可能的扩展 |
| --- | --- | --- | --- |
| G1 | `lenient_request_line` 是布尔。Envoy 用 `ParseOneIsland`（≤`' '` 都当分隔）切三段，但随后的非法字符检查又拒掉 VT/FF/其它 C0 控制符。所以它在 SP/HTAB/CR 上与 RFC lenient 一致，在 VT/FF 上更严 | 取 `true`，VT/FF 记为限制 L3（和 Tomcat 的 G1 同一个缺口，方向相反） | 把这个点从布尔改成「接受的分隔字节类」 |
| G2 | `ChunkDev.size_limit` 只限制 chunk-size 的**值** | 记为 2^64−1 | 与 Tomcat G2 相同 |
| G3 | schema 只有「RFC 选择 + 偏差（多接受）」，没有「拒绝 RFC 允许的输入」的词汇：版本 426、方法白名单、TE/CL 并存、CL 非数字、chunk 溢出等都只能写在限制表 | 写进限制表，差分的分诊规则覆盖它们 | **已部分补上（#78）**：`theories/Schema.v` 加了限制层（`Limit`、`LimSite`、`limit_only_rejects`、`limit_keeps_agreement`、`lstream_prefix`）；Envoy 的取值也已列出：`Schema.envoy_limits`，新词汇 `LVersion11Only`（版本 426）、`LMethodAllow`（方法白名单）、`LTeClBoth`、`LTeNotChunked` |
| G4 | 决策点目录里没有「target 字节」和「Host 文法」：Envoy 的 `isUrlValid`（偏宽，D7）和 strict spec 的 `request_target` 文法（偏严，限制）都无处挂 | 写进偏差 D7 和限制表 | 加一个 `Target` 位置的决策点族，偏差词汇用「额外接受/额外拒绝的字节类」（Tomcat G4 同） |
| G5 | obs-fold 并入后保留开头 SP/HTAB（D4）；字段值里单独 CR 被剥后并入（D3）。`HeaderDev` 没有这两种词汇 | 记为偏差 D3、D4 | **已补**：`HeaderDev` 加了 `strip_lone_cr`、`fold_keeps_ws`，由 `XFields` 的 `XF_xline` 分支读，`envoy_hdev` 两个都开 |
| G6 | 请求行前裸 CR（D1）在 `Deviation.v` 里没有对应偏差词汇 | 只在本文登记 | **已部分补上（#78）**：`Schema.v` 的 `LeadDev` 有 `SkipBareCr`，nginx 与 Tomcat 已用；Envoy 也已列出（`Schema.envoy_lead_dev = [SkipBareCr]`，D7 记为 `envoy_reqline_dev = [TargetExtraBytes]`），语义关系在 `theories/XReqLine.v`（`XL_cr`） |

## 实测

`diff/envoy.py` 把每个报文分别在一条新连接上发给 Envoy（反向代理）和 `fvh_server envoy`，比较 Envoy 转发给上游的请求序列与 spec 切出的请求序列（只比 framing：method、target、body）。Envoy 转发时会加自己的头、改写 Host/target、重新分帧内容，所以 target 归一到 origin-form、忽略注入的头、不比版本（Envoy 对上游一律讲 1.1）。上游（`diff/targets/envoy/upstream.py`）把每个转发来的请求以 Garden JSON 回显，所以 Envoy 的客户端侧响应流就是它切出的请求流。

四组语料：corpus（`diff/payloads.py`）、garden（HTTP Garden 报文）、envoy（下面每条偏差/限制各一个见证）、gen（按 RFC ABNF 生成 1000 个请求，加头部与 chunked 体的单字节变异，每个后接第二个请求以暴露分帧差异；跳过 CONNECT 和 asterisk-form）。

结果（`diff/results/envoy/report.md`，`--n 1000 --seed 1`，约 2300 个报文）：

| 语料 | 一致 | 结束方式不同 | Envoy 更严 | Envoy 更宽 | 切出不同请求 |
| --- | --- | --- | --- | --- | --- |
| corpus | 70 | 2 | 6 | 6 | 0 |
| garden | 67 | 2 | 5 | 6 | 0 |
| envoy | 40 | 1 | 4 | 5 | 0 |
| gen | 1109 | 0 | 687 | 80 | 0 |

**切出不同请求（`differ`）为 0**：没有一个报文让两边都接受却框出不同的请求流。每个不一致的报文都由 `diff/envoy.py` 里的一条分诊规则解释（对应上面两张表的一行），没有 `unexplained`。「Envoy 更严」的大头来自 `gen`：生成器大量产出白名单外的方法、非 1.1 版本、以及 Envoy 字节校验拒绝的 target，分别落在方法、版本、target 三条限制里。`stop-differs` 的几条是 Content-Length/chunk-size 超过 size_t：Envoy 回 400，规范的自然数无上限、会一直等内容。另有若干 `404` 不是解析拒绝而是路由产物（asterisk-form OPTIONS 或测试配置没有对应路由的 absolute-form target），分诊单列为 artifact。

复现：

```sh
nix develop --command dune build                              # 抽取 spec，编出 fvh_server
# 请求方向：
python3 diff/targets/envoy/upstream.py 10001 &
envoy -c diff/targets/envoy/envoy.yaml --log-level warn &     # 听 127.0.0.1:10000
for p in 8016 8017 8018 8019 8020 8021 8022 8023; do
  _build/default/garden/fvh_server.exe $p envoy & done
python3 diff/envoy.py --n 1000 --seed 1
# 响应方向（先停掉上面的 upstream.py）：
python3 diff/envoy_resp.py
```

响应方向结果见 `diff/results/envoy/response.md`。

## 下一步

- 要把这份 profile 变成证明出来的，需要 BalsaFrame 的函数模型。C++ 没有现成的到 Rocq 的通道，可以按 nginx 的做法手写 `ProcessHeaders`、`FindColonsAndParseIntoKeyValue`、chunk 状态机的模型再证精化；代码与模型的一致性另找工具。
- G3 的限制层和 Envoy 的取值（`envoy_limits`）、G5 的字段偏差（`strip_lone_cr`、`fold_keeps_ws`）都已在 schema 里补上；G4（target 决策点）对 nginx、HAProxy、Tomcat 也成立，仍缺。D3（值里单独 CR 被剥）与 Node.js 的 llhttp 行为可能相同，补 `HeaderDev` 时可共用。
- 响应转发目前是实测 + 引用 RFC 层的 `no_response_splitting_through_proxy`。要做成 Envoy 自己的证明，同样卡在 C++ 没有模型这一步。
