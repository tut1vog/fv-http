# Apache Tomcat 11.0.30 的 H1 profile（读源码 + 实测，没有证明）

**这份 profile 不是证明出来的。** nginx 和 HAProxy 的 profile 来自精化证明：先按 C 代码写函数模型，再证明模型恰好等于「规范 + 登记的偏差」，证不过的目标就是偏差，最后的全局定理说明没有漏登的偏差。Tomcat 这里没有函数模型，也没有任何定理。每个决策点的取值是**读 Tomcat 源码**得出的，然后**在真实的 Tomcat 上实测**：把同一批报文同时发给嵌入式 Tomcat 和按这份 profile 运行的抽取规范（`fvh_server tomcat`），逐条比较两边切出的请求序列，凡是不一样的都归到下面某一条偏差或限制里。

所以这份 profile 能说的是：

- 在测过的约 2300 个报文上，Tomcat 与 `spec tomcat_profile` 的每一处差异都被下面的偏差表或限制表解释了，没有未归因的差异；
- 没有一个报文让两边**都接受却切出不同的请求**（`differ` 为 0）。

它不能说的是：Tomcat 没有别的偏差。实测只覆盖生成器和语料碰到的输入；完整性要靠精化证明，这里没有做。

| 项 | 内容 |
| --- | --- |
| 版本 | Apache Tomcat 11.0.30（当前稳定分支 11.0 的最新版，Maven Central 的 `tomcat-embed-core` 11.0.30；源码 tag 11.0.30，commit c12a83c2） |
| 配置 | 默认的 HTTP/1.1 Connector（`Http11NioProtocol`），不改任何属性；回显 servlet 映射到 `/` |
| Profile | `theories/TomcatProfile.v`：`tomcat_profile`（RFC 选择）、`tomcat_cdev`（chunk 偏差词汇）、`tomcat_hdev`（字段行偏差词汇）。只有定义，没有定理 |
| 实测 | `diff/tomcat.py`，目标服务器 `diff/targets/tomcat/`，结果 `diff/results/tomcat/report.md` |

下文的源码位置相对于 Tomcat 源码树的 `java/org/apache/`：IB = `coyote/http11/Http11InputBuffer.java`，HP = `tomcat/util/http/parser/HttpHeaderParser.java`，PR = `coyote/http11/Http11Processor.java`，CI = `coyote/http11/filters/ChunkedInputFilter.java`，CE = `tomcat/util/http/parser/ChunkExtension.java`，CA = `catalina/connector/CoyoteAdapter.java`。

## Tomcat 的解析分两层

Tomcat 收到一个请求要过两层检查，这和 nginx、HAProxy 不一样，写 profile 时要分开看：

1. **Coyote（HTTP/1.1 连接器）**：IB 的 `parseRequestLine` 逐字节读请求行，HP 的 `HttpHeaderParser` 读字段节（trailer 也用它），PR 的 `prepareRequest` 做版本、Host、Content-Length、Transfer-Encoding 的检查并装上请求体过滤器，CI 读 chunked。分帧完全在这一层决定。
2. **Catalina（`CoyoteAdapter.postParseRequest`）**：把 request-target 的路径做 %-解码、UTF-8 解码和规范化，路径必须以 `/` 开头；`OPTIONS *` 由容器直接回答，其他方法用 `*` 回 400；CONNECT 回 501。这一层只决定接受与否，不改变边界：它拒绝时 Tomcat 回 400 并关闭连接。

请求体是**懒读**的：应用读请求体时，CI 才解析 chunked；应用不读，请求结束时 `endRequest` 把剩下的吞掉（`maxSwallowSize`，默认 2 MB）。吞的过程中发现 chunked 格式错误，就关闭连接。

## 决策点上的取值

| 决策点 | 取值 | 依据 | 实测 |
| --- | --- | --- | --- |
| `PtLineEnd PStart`（请求行裸 LF） | `true` | IB:550，LF 单独结束请求行；IB:446、IB:553 要求 CR 后面紧跟 LF | ✓ |
| `PtLineEnd PFields`（字段节裸 LF） | `true` | IB:162 以 `tolerantEol = true` 构造字段解析器（HP:101、HP:219） | ✓ |
| `PtLineEnd PTrailer`（trailer 裸 LF） | `false` | CI:140 以 `tolerantEol = false` 构造 trailer 解析器 | ✓ 400 |
| `PtSkipLeadingEmpty` | `true` | IB:368 跳过请求行前任意一串 CR 和 LF（单独的 CR 也跳，见偏差 D1） | ✓ |
| `PtLenientRequestLine` | `true` | IB:388、IB:410 三段之间允许一串 SP/HTAB。VT、FF、裸 CR 不算分隔，版本后不能有空白，所以 Tomcat 处在 RFC 两种选择之间，见 schema 缺口 G1 | ✓（双 SP、HTAB）；VT 与尾随空白见限制 |
| `PtConsumeWsLines` | `false` | HP:155 第一行以 SP/HTAB 开头时名字不是 token，400 | ✓ 400 |
| `PtObsFold PFields` / `PTrailer` | `true` / `true` | HP:258 把每个 obs-fold 换成一个 SP，trailer 用同一个解析器 | ✓ |
| `PtTeWithCl` | `true` | PR:919 按 chunked 处理，删掉 Content-Length，`keepAlive = false` | ✓ 接受后关闭 |
| `PtClDuplicates` | `false` | PR:910 两行 Content-Length 回 400（`getUniqueValue`）；`3, 3` 解析失败回 400（PR:908） | ✓ 400 |
| `PtTeInHttp10` | `false` | PR:899 HTTP/1.0 带 Transfer-Encoding 回 400 | ✓ 400 |
| `PtOtherCodings` | `false` | PR:250 chunked 以外的 coding 回 501；chunked 之后再有 coding 回 400（PR:229） | ✓ 501 |
| `PtBareCr`（三处）/ `PtBareCrChunk` | `false` | IB:446、IB:553、HP:222、CI:600–605：CR 后面必须是 LF | ✓ 400 |
| `PtNulSp`、`PtCtl`（字段、trailer） | `false` | HP:225 值里出现 HTAB 以外的 CTL 回 400；obs-text 接受 | ✓ |
| `PtUserinfo` | `true` | PR:796–803 校验 userinfo 的字节后跳过 | ✓ |
| `PtChunkedParams` | `false` | `TokenList.parseTokenList` 遇到 `chunked;a=b` 返回失败，PR:896 回 400 | ✓ 400 |
| `PtWsColon` | `false` | HP:155 冒号前的空白是非 token 字节，400 | ✓ 400 |
| `PtCompParams` | `false` | 不接受任何压缩 transfer coding（PR:250） | ✓ |

偏差词汇上：`tomcat_hdev = rfc_hdev`（名字不是 token 就回 400，不会忽略；值只在 CRLF 或 LF 结束；两端去掉 SP 和 HTAB），`tomcat_cdev` 不选 `ext_skip`、`trailer_skip`（CE 按状态机检查扩展，比 RFC 更严），`size_limit` 记为 2^31 − 1（CI:425、CI:440：至多 8 个十六进制数字，值放进 Java `int`）。

连接复用：Connection 按 token 列表解析（PR:716），出现 `close` 就关闭，多行 Connection 合并处理；HTTP/1.0 只有 `keep-alive` token 才保持。nginx 的两条连接偏差（`close` 后又来 `keep-alive`、子串匹配）在 Tomcat 上都不存在，实测与 profile 一致。

## 偏差：Tomcat 接受、任何 profile 都不接受

| # | 行为 | 见证 | 源码 | 影响 |
| --- | --- | --- | --- | --- |
| D1 | 请求行前的单独 CR 被当作空行跳过 | `\r\r\nGET /1 HTTP/1.1 …` | IB:368 | 请求从哪个字节开始会和别的实现不同；与 nginx 的同名偏差相同 |
| D2 | HTTP/0.9 请求行：`GET /1` 加 CRLF 或 LF，没有版本 | `GET /1\r\n` | IB:458–468；PR:676–684 只允许 GET | 改变分帧：请求在请求行结束，后面的字节不读；回应没有状态行，随后关闭连接 |
| D3 | HTTP/1.0 的 absolute-form 请求用 target 的主机覆盖 Host，不校验原来的 Host | `OPTIONS http://[::f]/ HTTP/1.0` 加一个非法的 Host | PR:822–830 | 只改变接受与否；RFC 9112 §3.2 要求对 Host 值非法的请求回 400 |
| D4 | `OPTIONS *` 由容器直接回答，请求体之后才读；体的格式错误只导致关闭连接 | `OPTIONS *` 加一个 chunked 格式错误的体 | CA:630–641；IB 的 `endRequest` | Tomcat 先回 200，再在吞体时发现错误并关闭；规范整个拒绝。不会多切出请求，所以不是走私面，但「接受」与否取决于应用读不读体，见 G5 |

D1、D2 在 nginx 上也有（`NgxRL` 的「方法前任意 CR/LF」和 HTTP/0.9 分支）。D2 让 Tomcat 和一个把 `GET /1` 后面的字节读成头部的实现产生分歧；Tomcat 自己在 0.9 请求之后关闭连接，所以单独看不会多切出请求。

## 限制：profile 接受、Tomcat 拒绝

限制不是偏差：Tomcat 拒绝了 RFC 允许接受的报文，回 4xx/5xx 并关闭连接，不会挪动边界。

| 行为 | 见证 | 源码 |
| --- | --- | --- |
| 版本只认 `HTTP/1.0`、`HTTP/1.1`，其他回 505 | `GET /1 HTTP/1.2` | PR:664–695 |
| 请求行版本后有空白、或用 VT/FF 分隔，回 400 | `GET /1 HTTP/1.1 ` | IB:553、IB:388 |
| HTTP/1.1 absolute-form 的主机与 Host 不同，回 400（RFC 要求忽略 Host） | `GET http://b/1 HTTP/1.1` 加 `Host: a` | PR:812–818 |
| Host 值比 `uri-host [ ":" port ]` 更严：不接受 pct-encoded、`_`、`!` 等 sub-delims、IPvFuture，以及「空主机加端口」（`:80`）；空值接受 | `Host: a_b`、`Host: a%41`、`Host: :80` | `AbstractProcessor.parseHost` → `Host.parse` |
| Catalina 的 URI 检查：路径必须以 `/` 开头（authority-form、非 http 的 absolute-form、非 OPTIONS 的 `*` 都回 400），%-解码后必须是合法 UTF-8，不能有 `%00`、`%2F`、`%5C`、`\` | `GET a:80 HTTP/1.1`、`GET /%ff HTTP/1.1` | CA:629–684、CA:1151 |
| target 字节：路径与查询里不接受 `"<>[\]^`{|}` 和 obs-text（`relaxedPathChars`/`relaxedQueryChars` 可放开） | `GET /a[b] HTTP/1.1` | IB:474–486、PR:841–845 |
| chunk-size 至多 8 位十六进制数字（前导零也算），值不超过 2^31 − 1 | `000000003` | CI:425、CI:440 |
| chunk-ext 不接受 BWS（size 与 `;` 之间、`=` 两边以外的空白）、不接受 quoted-pair | `3 ;a`、`3;a="\b"` | CI:430（遇到 SP 回 400）、CE:100 |
| Content-Length 超过 `long` 回 400（规范的自然数没有上限，会一直等内容） | 23 位数字 | `Ascii.parseLong` |
| Content-Length 的值紧跟冒号就折行（`Content-Length:` CRLF SP `3`）时，展开后的值以 SP 开头，解析失败回 400 | 见左 | HP:258–262（折行写入 SP 时值的起点已定） |
| Expect 不是 `100-continue` 回 417 | `Expect: foo` | PR:865–874 |
| CONNECT 回 501；头部总长 8 KB、头部 100 个、trailer 8 KB、扩展 8 KB | | CA:650、`AbstractHttp11Protocol` 默认值 |

## 实测

`diff/tomcat.py` 把每个报文分别在一条新连接上发给 Tomcat 回显服务器和 `fvh_server tomcat`（抽取出的 `spec tomcat_profile`），比较两边依次切出的请求（方法、target、版本、体）和连接的结束方式。四组语料：

| 语料 | 来源 | 报文数 |
| --- | --- | --- |
| corpus | `diff/payloads.py`，各实现共用的差分语料 | 84 |
| garden | `validation/garden/data/payloads-7.json`，HTTP Garden 的报文 | 80 |
| tomcat | `diff/tomcat.py` 里的 `TOMCAT`：上面每个决策点、每条偏差和限制各一个 | 49 |
| gen | `validation/gen/gen.py` 按 RFC ABNF 生成的请求（1000 个，`--seed 1`），加上对头部和 chunked 体的单字节变异，每个后面接第二个请求以暴露分帧差异 | 2100 |

结果（`diff/results/tomcat/report.md`）：

| 语料 | 一致 | Tomcat 更严 | Tomcat 更宽 | 结束方式不同 | 切出不同请求 |
| --- | --- | --- | --- | --- | --- |
| corpus | 78 | 4 | 0 | 2 | 0 |
| garden | 74 | 4 | 0 | 2 | 0 |
| tomcat | 34 | 13 | 2 | 0 | 0 |
| gen | 1189 | 892 | 18 | 1 | 0 |

每个不一致的报文都由 `diff/tomcat.py` 里的一条分诊规则解释（规则只看发出的字节和两边的结果，对应上面两张表的一行），没有 `unexplained`：

| 规则 | 报文数 |
| --- | --- |
| D1 请求行前的单独 CR | 1 |
| D2 HTTP/0.9 | 1 |
| D3 HTTP/1.0 absolute-form 忽略非法 Host | 1 |
| D4 `OPTIONS *` 先回答后读体 | 21 |
| Catalina 的 URI 检查 | 511 |
| Host 值语法 | 156 |
| absolute-form 与 Host 不同 | 121 |
| 版本（505） | 88 |
| chunk 行（BWS、quoted-pair、9 位以上） | 22 |
| 请求行尾随空白、VT/FF | 11 |
| 数值超过 `long`/`int` | 2 |
| Content-Length 紧跟冒号折行 | 2 |
| Expect（417） | 1 |

「Tomcat 更严」的大头来自生成器：它按 RFC 文法生成 target 和 Host，%-编码的字节大多不是合法 UTF-8，主机大多用到 Tomcat 不接受的字符，这些都落在 Catalina 和 Host 两条限制里。

**这轮实测改正了读源码时的两个判断**，正说明 profile 不能只靠读：读 IB 和 PR 时以为 `GET a HTTP/1.1`、`GET * HTTP/1.1`、`GET ftp://a/ HTTP/1.1` 会被接受（Coyote 只检查字节类），实际上 Catalina 的 `normalize` 要求路径以 `/` 开头，全部回 400，所以它们是限制而不是偏差；读 HP 时没有注意到折行恰好在冒号之后会在值前面留下一个 SP，是实测里 `cl-obs-fold` 回 400 才发现的。

复现：

```sh
nix develop --command dune build                       # 抽取 spec，编出 fvh_server
(cd diff/targets/tomcat && mvn -q package)             # 嵌入式 Tomcat 回显服务器
java -cp "diff/targets/tomcat/target/tomcat-echo-1.jar:diff/targets/tomcat/target/lib/*" TomcatEcho 8015 &
for p in 8016 8017 8018 8019 8020 8021 8022 8023; do _build/default/garden/fvh_server.exe $p tomcat & done
python3 diff/tomcat.py --n 1000 --seed 1               # 约 3 分钟
```

## schema 表达不了的地方

| # | 缺口 | 现在怎么处理 | 可能的扩展 |
| --- | --- | --- | --- |
| G1 | `lenient_request_line` 是一个布尔。Tomcat 接受 SP/HTAB 串，但不接受 VT、FF、裸 CR 作分隔，也不接受版本后的空白，位于 RFC 两种选择之间 | 取 `true`，多出来的部分记为限制（HAProxy 的 `hap_profile` 同样处理） | 把这个点的 RFC 取值从布尔改成「接受的空白字节类 × 是否允许首尾空白」 |
| G2 | `ChunkDev.size_limit` 只能限制 chunk-size 的**值**；Tomcat 限制的是**数字个数**（8 位，前导零也算） | 记为 2^31 − 1，`000000003` 的拒绝记为限制 | 给 chunk 行加一个「最多数字个数」的实现上限参数 |
| G3 | schema 只有「RFC 选择 + 偏差（多接受）」，没有「拒绝 RFC 允许的输入」的词汇：版本 505、Expect 417、Host 语法、absolute-form 与 Host 不一致、chunk-ext 不收 BWS 和 quoted-pair 都只能写在文字里 | 写进限制表，实测的分诊规则覆盖它们 | **已部分补上（#78）**：`theories/Schema.v` 加了限制层（`Limit`、`LimSite`、`limit_only_rejects`、`limit_keeps_agreement`、`lstream_prefix`），`tomcat_limits` 是 Tomcat 的取值（nginx、HAProxy 也有）。原先的提议：给 profile 加一个「限制」层，与偏差对称，`Sem p` 在限制处给出拒绝 |
| G4 | 决策点目录里没有「路径」：%-解码、UTF-8、`%2F`、路径必须以 `/` 开头这些 Catalina 的检查不属于任何决策点。`Target` 上只有 `PtUserinfo` | 写进限制表 | 加一个 `Target` 位置的决策点族（路径字节类、%-编码校验），偏差词汇用「额外接受 / 额外拒绝的字节类」 |
| G5 | 请求体懒读：一个请求「接受」与否取决于应用读不读体。`OPTIONS *` 和不读体的 servlet 会在体被检查之前回 200，体的格式错误只导致之后关闭连接。规范的 `spec` 对一个请求原子地给出接受或拒绝 | 记为偏差 D4，回显 servlet 总是读完体，所以其余报文不受影响 | 在流模型里区分「已回应」与「已读完」，或把「回应后关闭」作为一种停止方式 |
| G6 | HTTP/0.9（D2）和请求行前的裸 CR（D1）在 `Deviation.v` 里没有对应的偏差词汇：现有词汇只覆盖 chunk 行（`ChunkDev`）和字段行（`HeaderDev`）。nginx 用一份自己的请求行文法 `NgxRL` 表达同样的行为 | 只在本文登记，`TomcatProfile.v` 里没有对应的值 | **已部分补上（#78）**：`Schema.v` 加了请求行偏差词汇 `LeadDev`（`SkipBareCr`）与 `ReqLineDev`（`Http09` 等），`tomcat_lead_dev = [SkipBareCr]`、`tomcat_reqline_dev = [Http09]`。语义关系也已补上：`theories/XReqLine.v` 的 `XReq`（`SkipBareCr` 由 `XL_cr` 读，`Http09` 由 `XR_09` 读）。还缺把它和 `ChunkDev`、`HeaderDev` 组合起来的一个关系，所以 `TomcatProfile.v` 仍不能带着全部偏差运行（`docs/modeling-gaps.md` 第 14 条） |
| G7 | 折行恰在冒号之后时，Tomcat 展开出的值以 SP 开头（RFC 的字段值不含首尾空白）。`HeaderDev` 没有描述这种「折行后不去掉开头空白」的词汇 | 记为限制（它只让 Content-Length 解析失败） | 在 `HeaderDev` 加 `fold_keeps_leading_sp` |
| G8 | Host 校验和 absolute-form 的处理依赖版本（HTTP/1.0 用 target 的主机覆盖 Host，D3） | 记为偏差 D3 | 把 Host 的处理作为一个依赖版本的决策点 |

## 配置会改变什么

默认配置下上面的结论成立。下列 Connector 属性会改变 profile：

- `relaxedPathChars`、`relaxedQueryChars`：放开 target 里的 `"<>[\]^`{|}`，把对应的限制变成接受。偏差词汇里用 `TargetExtraBytes` 从上方近似，与 nginx 组合的定理见 `NgxTomcat.pair_ngx_tomcat_relaxed`。
- `rejectSuspiciousURIs`（默认 `false`）、`encodedSolidusHandling`（默认 `reject`）、`allowBackslash`：改变 Catalina 层的 URI 限制。
- `allowedTrailerHeaders`（默认空）：trailer 字段默认全部丢弃，只影响内容。
- `maxHttpHeaderSize`、`maxTrailerSize`、`maxExtensionSize`、`maxHeaderCount`、`maxSwallowSize`：实现上限。
- `restrictedUserAgents`：匹配的 User-Agent 按 HTTP/1.0 处理（不保持连接）。
- `maxKeepAliveRequests`（默认 100）：第 100 个请求后关闭连接。

没有一个属性能打开裸 CR、CTL、obs-fold 拒绝、CL 与 TE 并存拒绝之类的分帧选项：Tomcat 11 已经去掉了 `rejectIllegalHeader` 等宽松开关，分帧相关的取值与配置无关。

## 下一步

- 与 nginx 组合的走私定理建立在这份 profile 上：`theories/NgxTomcat.v`、`docs/pair-nginx-tomcat.md`。profile 变成证明出来的之前，那里的结论也只到 profile 为止。

- 要把这份 profile 变成证明出来的，需要 Tomcat 解析器的函数模型。Java 代码没有 VST 或 Aeneas 那样现成的到 Rocq/Lean 的通道，可以先按 nginx 的做法手写 `parseRequestLine`、`HttpHeaderParser.parseHeader`、`ChunkedInputFilter.parseChunkHeader` 三个状态机的模型，再证精化；代码与模型的一致性另找工具（例如 JML/KeY 或 Krakatoa）。
- G3、G6 的词汇已在 `Schema.v` 补上（见上表）；G6 还差请求行偏差的语义关系，与 nginx 的 `NgxRL` 一起做。
