# 规约验证报告（第一轮：S1–S3；第二轮：真实 server 对照、S4、缓存）

目标是检查 Rocq 规约有没有如实说出 RFC 的意思，而不是找实现的 bug。用了五种互相独立的方法，工具和原始结果在 `validation/`（说明见 `validation/README.md`）。本轮的生成测试、评审和 Lean 对照基于 main `e233665`；ABNF 比对和 RFC 示例在 `b92aa8a`（S4、缓存合并之后）上重跑过，结果相同。

## 结论摘要

- **文法层没有问题。** 71 条手写 ABNF 规则与从 RFC 源文件机械抽出的规则做了精确的语言等价判定：68 条相等，3 条是有意收窄（CONNECT 端口非空、http(s) URI 的 host 非空、userinfo 可选），差集恰好是文档写明的那部分。`reason_phrase` 用 `*` 而 RFC 用 `1*`，在 status-line 里它是可选的，与 `[ reason-phrase ]` 等价。
- **RFC 的 72 个报文示例全部通过**，包括日期、实体标签的取值。唯一要说明的是 RFC 9110 §14.6 示例里的 `Last-Modified: Tue, 14 July 04:58:08 GMT` 本身不是合法 HTTP-date，规约正确地拒绝了它。
- **按文法生成的 3 万多条报文**（4 个种子）里，strict profile 没有一次过宽；过窄只有一处，并且已在文档里：reason-phrase 的首尾空白被去掉后才记录（只影响内容，不影响分帧）。
- **独立评审、外部对照和需求表审计找到了真正的缺口**，集中在 CONNECT、Allowed 的拒绝和等待分支、响应方向缺少“接收者角色”，以及 S4 发送方的若干条目。没有发现分帧或走私层面的问题：§6.3 的优先次序、TE 优先于 CL、chunked 必须在最后，在评审和生成测试里都成立。

## 修复状态

表格最初截至 #53，之后回填到第一轮缺陷全部处理完的那次提交。写规约的线程按本报告修了下列问题。原见证在 `797c1d0` 上用抽取出的解析器逐条复核过，ABNF 比对、RFC 示例、生成测试和 Lean 对照也在这个提交上重跑过（`validation/results/`）。

| # | 状态 | PR | 复核 |
| --- | --- | --- | --- |
| V1 | 已修 | #49 | CONNECT 带无效 CL、TE+CL 在 strict 下都回 400 |
| V2 | 已修 | #49 | `CONNECT a:0`、`a:99999999` 回 400；Lean 对照里端口类分歧消失 |
| V3 | 已修 | #49 | 新决策点 `chunked_params`：strict 回 400，lenient 接受 |
| V4 | 已修 | #51 | 新决策点 `ws_colon`：rlenient 接受 `Content-Length : 2` 并读出 2 字节 |
| V5 | 已修 | #52 | `Allowed` 允许以 400 拒绝空 host（`empty_host_reject_allowed`，见证 `Host: :80`），非 GET/HEAD 允许 501，任何输入允许 413/414/431；Lean 对照里的 124 条 `Host: :80` 分歧因此落在 RFC 范围内 |
| V6 | 部分修复 | #100 | `Allowed` 的等待分支在头部收齐后要求头部被最宽的请求 profile 接受（`HeadEnded`、`HeadValid`），`Wait.exec_wait_head` 证可执行层满足，`spec_sound` 照旧；两个请求方向的见证由 `Ambiguity.wait_cl_zz_not_allowed`、`wait_host_ws_not_allowed` 证为不允许等待。之后行内死前缀（按文法判定，`Viable.viable`）与 chunk 内容也收紧了（`HeadDead`、`BodyDead`，`Dead.exec_wait_not_dead`）。响应方向的 `RAllowed` 同样收紧（`Response.resp_wait_live`；报告里的 `Content-Length: zz` 见证由 `RWait.rwait_cl_zz_not_allowed` 证为不允许等待）。头部收齐前的语义检查（主版本、target、重复或无效 Host、Connection 的 CTL）也已收紧（`HeadEarlyBad`、`Early.exec_wait_not_early`）；剩下的近似见 `docs/traceability.md` 第 7 条 |
| V7 | 已修 | #52 | `RAllowed` 增加接收者角色，下限 `rfloor`：UA 必须展开 obs-fold，代理必须去掉冒号前空白（`RRole.v`） |
| V8 | 已修 | #50 | 101 只在请求提供 Upgrade 时进隧道，否则当作可忽略的 1xx（`spec_exchange` 的 `up` 参数）。单独的 `spec_resp` 不知道请求是否带 Upgrade，仍把 101 当隧道 |
| V9 | 已修 | #50 | `rstream` 在响应之间丢弃 CRLF（`drop_crlf`） |
| V10 | 已修 | #100 | 取「忽略空元素」的读法（RFC 9110 §5.6.1.2）：`cl_elems` 去掉空元素，`5,` 是只有一个值的列表；列表形式（有逗号或多行）仍由 `cl_duplicates` 决定，strict 拒绝、lenient 读出 5。`, ,` 仍无效 |
| V11 | 已修 | #100 | Connection 的值不保留 CTL（`Spec.conn_noctl`，`Req` 的新前提，可执行层回 400）；其他字段仍由 `ctl_fields` 决定。`Connection: close\x01` 在 lenient 下回 400 |
| V12 | 已定（不改读法） | #100 | 两种读法在走私相关的一点上一致：连接必须关闭，之后的字节都不会被当作请求。`te_in_http10` 是「解码后关闭」一读，不开它就拒绝，即另一读。`Spec.te_http10_closes` 证明任何 profile 接受 HTTP/1.0 带 TE 的请求时都关闭连接 |
| V13 | 已修 | #100 | CONNECT 的 host 必须非空（`target_ok` 用 `host_of`），`CONNECT :80` 回 400。Lean 对照里 21 条 CONNECT 空 host 的分歧按现在的规约应当一致（Lean 对照这次没有重跑） |

S4 审计里的定义错误由 #53 修复：Via 写收到时的版本（`via_value`）；HEAD/304 的 Content-Length 无效或多于一个时不转发（`cl_fwd_ok`）；TE 按 coding 名比较；发送 Upgrade 时必须带 upgrade 连接选项。需求表同时纠正：RFC 9112 #24、#26、#97–#99、#116、#119、#121–#123 与 RFC 9110 #42、#52、#53、#79、#134 改回待做，RFC 9110 #6、#61 改为范围外。

重跑结果：ABNF 71/71 一致，RFC 示例 72/72 通过，生成测试仍只有已知的 reason-phrase 去空白；Lean 对照只剩 V13（CONNECT 的 host 为空）和实现偏差（Lean 不绑定形式与方法）。

#53 之后、第一轮缺陷全部处理之前的其他修复：#55 按本表复核并修正状态；#56 去掉 `docs/traceability.md` 列的六条有意近似（RFC 9112 §6.3/§7.2、RFC 9111 的限定形式、日期、must-understand），见该文件第 17 条；第二轮的字段解析器、S4 与缓存问题由 #60、#61 修复，状态写在下文第二轮各表里。

V6、V10–V13 修复后重跑：回归语料 112/112（新增 `cl-trailing-comma-strict`、`cl-leading-comma`、`cl-only-commas`、`cl-comma-mismatch`、`conn-ctl`、`other-ctl`、`connect-empty-host`），ABNF 71/71，RFC 示例 72/72，生成测试（种子 1–4）只剩 reason-phrase 去空白。生成器不再产生空 host 的 CONNECT（V13 的有意收窄）。

仍未处理的第一轮条目：V8 的残留（单独的 `spec_resp` 不知道请求是否带 Upgrade，仍把 101 当隧道；`spec_exchange` 已修）。（`docs/traceability.md` 第 8、11 条的拒绝分支已收紧到 RFC 给出的状态码。）

## 待处理的规约缺陷（S1–S3）

分类：**过宽** 指规约允许了 RFC 禁止的结果；**过窄** 指 RFC 允许、但没有任何 profile 能做到；**缺失** 指 RFC 的接收方要求没有建模。见证都用抽取出的规约（`validation/gen/oracle.exe`）复核过。

| # | 严重度 | 类别 | 内容 | 依据 | 见证 | 发现方法 |
| --- | --- | --- | --- | --- | --- | --- |
| V1 | 高 | 过宽 | CONNECT 请求完全跳过分帧检查：无效的 Content-Length、非 chunked 的 Transfer-Encoding、TE+CL 都被接受，且连接保持打开。服务器拒绝隧道后连接仍按 HTTP 处理（RFC 9110 §9.3.6），而按 CL 读内容的前端会把后面的字节当内容，构成解析分歧 | RFC 9112 §6.1（TE+CL “Regardless, the server MUST close the connection”），§6.3 第 4、5 条（MUST 400 并关闭），均无 CONNECT 例外；§6.3 唯一的 CONNECT 例外是第 2 条，针对 2xx 响应 | `CONNECT a:80 HTTP/1.1\r\nHost: a:80\r\nContent-Length: abc\r\n\r\n` 在 strict 下 ACCEPT，close=false；`…Transfer-Encoding: chunked\r\nContent-Length: 3…` 同样 | 评审（请求） |
| V2 | 中 | 过宽 | CONNECT 的端口只要求非空，`0`、`99999999` 都被接受 | RFC 9110 §9.3.6：服务器 MUST 拒绝 “an empty or invalid port number” | `CONNECT a:99999999 HTTP/1.1\r\nHost: a\r\n\r\n` → ACCEPT；Proven-Commons 拒绝 `:0`、`:00`、`:98070` | 需求表审计、Lean 对照 |
| V3 | 中 | 过窄 | `chunked` 带参数（`chunked;a=b`）在 strict 下也被接受，没有任何 profile 能拒绝 | RFC 9112 §7.1：“Their presence SHOULD be treated as an error.” | `POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked;a=b\r\n\r\n0\r\n\r\n` → strict ACCEPT；响应方向相同 | 评审（请求）、需求表审计 |
| V4 | 中 | 过窄 | 响应里字段名与冒号之间有空白时，任何 profile 都拒绝 | RFC 9112 §5.1：400 只针对请求；“A proxy MUST remove any such whitespace from a response message before forwarding”，即代理必须能接受并去掉空白 | `HTTP/1.1 200 OK\r\nContent-Length : 2\r\n\r\nhi` 在 rlenient 下 REJECT | 评审（响应）、需求表审计（#41） |
| V5 | 中 | 过窄 / 过宽 | `Allowed` 的拒绝分支：严格合法的请求一律不许拒绝，排除了 RFC 允许的拒绝（414、431、501 等实现上限，§3.3 “authority 为空时 server can reject”）；同时允许任意 4xx/5xx，而 RFC 多处要求 400。traceability 第 8、11 条已记为已知近似，这里补上见证 | RFC 9112 §3、§3.3，RFC 9110 §5.4、§9.1 | `GET / HTTP/1.1\r\nHost: :80\r\n\r\n`：strict 接受，Proven-Commons 拒绝（属 §3.3 允许的拒绝），`Allowed` 却不允许拒绝 | 评审（请求）、Lean 对照 |
| V6 | 中 | 过宽 | `Allowed`/`RAllowed` 的等待分支只要求“现在 strict 不接受”，于是对已经确定无效的输入也允许无限等待 | RFC 9112 §6.3 第 5 条（无效 CL 是不可恢复错误，MUST 关闭） | `HTTP/1.1 200 OK\r\nContent-Length: zz\r\n\r\n` 时 `RNeedMore` 在 `RAllowed` 内；请求方向 `GET / HTTP/1.1\r\nHost : a\r\n\r\n` 同理。建议与拒绝分支对称：只在存在某个延长能被 strict 接受时才允许等待 | 评审（双方） |
| V7 | 中低 | 过宽 | 响应 profile 不区分接收者角色：用户代理收到 obs-fold MUST 替换，只有代理/网关可以丢弃；`rstrict` 拒绝也被 `RAllowed` 认可 | RFC 9112 §5.2 | `HTTP/1.1 200 OK\r\nX: a\r\n b\r\nContent-Length: 2\r\n\r\nhi` | 评审（响应）、需求表审计（#45） |
| V8 | 中低 | 过窄 / 缺失 | 101 一律进入隧道，无论请求是否带 Upgrade；用户代理可以忽略意外的 1xx | RFC 9110 §15.2 “A user agent MAY ignore unexpected 1xx responses”，§7.8 | 对 `GET`（无 Upgrade）读到 `HTTP/1.1 101 OK\r\n\r\nhi` → tunnel | 评审（响应） |
| V9 | 低 | 过窄 | 客户端在两个响应之间收到只含 CRLF 的数据时，`rstream` 拒绝；RFC 允许丢弃 | RFC 9112 §9.2 “…unless the data consists only of one or more CRLF (which can be discarded per Section 2.2)” | `\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi` | 评审（响应） |
| V10 | 低 | 有争议 | Content-Length 列表里的空元素一律无效（M2 时有意改成这样）。两位评审都认为 §6.3 第 5 条引用 RFC 9110 §5.6.1 的列表解析，后者 MUST 忽略空元素，因此 `5,` 是“同值列表” | RFC 9112 §6.3 第 5 条，RFC 9110 §5.6.1.2 | `Content-Length: 5,` 在 lenient 下 400 | 评审（双方） |
| V11 | 低 | 过宽 | `ctl_fields` 对所有字段生效，包括 Connection 等框架相关字段，而 RFC 只允许在“安全上下文”保留 CTL | RFC 9110 §5.5 | `Connection: close\x01` 在 lenient 下保持连接 | 评审（请求） |
| V12 | 低 | 有争议 | HTTP/1.0 带 TE 时 `te_in_http10` 按 chunked 解码再关闭；“treat the message as if the framing is faulty” 也可读成不可依赖该分帧 | RFC 9112 §6.1 | `GET / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n` | 评审（双方） |
| V13 | 低 | 过宽（可选） | CONNECT 的 host 可以为空（`CONNECT :80`）；Proven-Commons 拒绝 | 无明确 MUST | `CONNECT :80 HTTP/1.1\r\nHost: a\r\n\r\n` | 评审、Lean 对照 |

已知且已记录、不需再改的：reason-phrase 去首尾空白（traceability 第 9 条）；chunk 已收到零长度块但缺最后 CRLF 时在连接关闭处拒绝（评审认为可争议，按文法消息确实不完整）。

## 需求表审计

189 条标为已形式化的条目里，146 条确有定义体现，23 条部分体现，18 条没有体现，2 条分类有误。逐条结果在 `validation/results/requirements-audit.md`（成立的每条都给出 `File.name`）。要点：

- **S1–S3 范围内**：#41（代理去掉响应字段名后的空白，即 V4）、#44/#66（代理回 502 未建模）、#45（即 V7）、#79（即 V3）、RFC 9110 #188（即 V2）。
- **S4（发送方与中间方，转给写规约的线程）**：
  - 发送方的持久连接规则基本没有建模：RFC 9112 #97、#98、#116、#119、#121、#122（不持久的一方每条消息带 close、服务器发了 close 之后自己关闭、不再处理后续请求等），#99、#117、#123 部分。
  - 按场景选择 request-target 形式（直连 origin、发给代理、服务器级 OPTIONS）没有建模：#22、#24、#26、#33。
  - **定义里的错误**：`H1Ser.fwd_fields` 与 `RSer.rfwd_fields` 的 Via 版本固定写 `1.1`，收到 HTTP/1.0 时也一样（RFC 9110 §7.6.3，#93、#94）；`RSer.rfwd_fields` 原样转发 HEAD/304 的 Content-Length，不检查文法（`Content-Length: abc`、`5, 6` 都会被转发，违反 RFC 9110 §8.6 “MUST NOT forward”，#135、#136、#142）；`ClientReq.client_ok` 按整个列表元素比较，`TE: chunked;q=0.5` 能通过（#89）；客户端请求带 Upgrade 时不检查 Connection 里列出 upgrade（RFC 9110 #119）。
  - 发送方一般规则：空列表元素（RFC 9110 #42）、不必要的 quoted-pair（#52、#53）、无内容时不发 Content-Length（#134）、Host 放第一个（#79）等。
- **分类有误**：RFC 9110 #6（一般性的一致性声明，无法检查）、#61（客户端发更低版本属于部署层降级，与 RFC 9112 #12、#13 同类，应为范围外）。
- 所有“MUST 回 400”的条目都只由可执行层固定为 400，RFC 层的 `Allowed` 允许任意 4xx/5xx（即 V5）。（已收紧：通用拒绝只能是 400、505、501，见 `Ambiguity.reject_403_not_allowed`。）

## 外部对照：Proven-Commons/http（Lean 4，main `5a3f280`）

3000 条请求（1500 条按文法生成，1500 条单字节变异，种子 7），2820 条两边一致。180 条分歧由 `lean_cross.py` 按特征归因，没有未归因的：

| 类 | 条数 | 原因 | 分诊 |
| --- | --- | --- | --- |
| Lean 拒绝、strict 接受 | 124 | Host 的 uri-host 为空但带端口（`Host: :80`） | RFC 文法允许；§3.3 允许服务器拒绝空 authority。Lean 的选择在 RFC 内，规约的 `Allowed` 不允许这个拒绝，即 V5 |
| 同上 | 49 | CONNECT 的端口为 0 或超过 65535（28），或 host 为空（21） | 规约过宽，即 V2、V13 |
| Lean 接受、lenient 拒绝 | 7 | authority-form、asterisk-form 配了 CONNECT/OPTIONS 以外的方法 | 实现偏差：Lean 不把形式和方法绑定（RFC 9112 §3.2：形式取决于方法） |
| 边界不同 | 0 | | |

## 第一轮没做完的（第二轮已处理）

- HTTP Garden 归档：第二轮已接上，见下文。
- S4 与缓存：第二轮做了字段解析器差分、独立评审和第二次需求表审计，见下文。

# 第二轮：真实 web server 实测对照、字段解析器、S4 与缓存

基于 main `b9fd2fc`（#56 之后；之后 main 只合并了 H2 的 #57、#58，没有改动 H1 规约）。

## 结论摘要（第二轮）

- **拿 5 个真实 server 的实测结果对照，没有发现规约本身的错误。** HTTP Garden 归档里有 80 个手写载荷和 27 个最小化的模糊测试发现，在 nginx、Go net/http、Node.js、hyper、gunicorn 上实测过（版本见 `validation/garden/data/versions.json`）。把同样的字节交给当前规约（strict、lenient 和 4096 个分帧 profile），535 个 (载荷, server) 组合里 414 个与 strict 完全一致，44 个与某个 RFC 允许的 profile 一致，4 个只是 server 提前关了连接（RFC 9112 §9.6 允许）。其余 73 个逐条分诊：71 个是 server 违反 RFC，2 个是 server 做了 RFC 允许、但规约没建模的选择；**规约过窄或过宽的为 0**。
- **旧规约在 Garden 上的分歧已经被修掉。** 归档跑的是 `96adbd78`，当时规约接受 `Transfer-Encoding: chunked;a=b` 和目标 `1`，5 个 server 全部拒绝。当前规约在这 8 个用例上都改为拒绝，与 server 一致（V5、#52 和 #56 的效果）。
- **字段解析器差分发现 4 处 RFC 偏差**，都在 Content-Range 和日期上（详见下表）。
- **S4 与缓存的独立评审各找到十几处缺口**，其中最重的是：代理转发时删掉 Transfer-Encoding 却只解 chunked、把 1xx 转发给 HTTP/1.0 客户端、缓存可以存 304、304 更新字段时不排除 §3.2 列出的字段。
- **第二次需求表审计**：199 条已形式化条目里 165 条确实体现，21 条部分体现，9 条没体现，4 条分类不对。

## 真实 server 实测对照（HTTP Garden）

工具：`validation/garden/garden_spec.exe`（对每个载荷跑 strict、lenient 和 `garden/fvh_explain` 的 4096 个 profile，输出请求流）和 `validation/garden/compare.py`（逐个 server 比对并分诊）。完整结果在 `validation/results/garden.md`。

| | 与 strict 一致 | 与其他 profile 一致 | 提前关连接 | 比规约严 | 比规约宽 | 内容不同 |
|---|---|---|---|---|---|---|
| 80 个载荷 | 332 | 28 | 4 | 13 | 23 | 0 |
| 27 个模糊发现 | 82 | 16 | 0 | 16 | 21 | 0 |

分诊后，73 处不一致按 server 偏离的 RFC 条款归类：

| 类别 | 涉及 server | RFC |
|---|---|---|
| HTTP/1.1 缺 Host 或 Host 重复、Host 非法仍接受 | hyper、gunicorn、node | RFC 9112 §3.2 MUST 400 |
| TE 与 CL 同时出现后没关连接，继续读下一个请求 | Go、hyper | RFC 9112 §6.1 MUST close |
| HTTP/1.0 带 TE 时忽略 TE，把 chunk 当成下一个请求 | Go | RFC 9112 §6.1 |
| `3 `、`3;`、`3 ;` 这类非法 chunk 行仍接受 | nginx、Go、hyper、gunicorn | RFC 9112 §7.1 |
| 合法的 BWS 扩展 `3 ; a = b` 被拒 | Go、Node | RFC 9112 §7.1.1、RFC 9110 §5.6.3 |
| `, chunked` 中的空列表元素被拒（501） | nginx、Go、gunicorn | RFC 9110 §5.6.1.2 MUST 接受 |
| 目标不属于四种形式（`1`、`2`）仍接受 | hyper | RFC 9112 §3.2 |
| 合法 token 方法（`G!T`、`T`、`a`）被拒 | nginx、Node、gunicorn | RFC 9110 §9.1 |
| HTTP/1.2 被拒 | Node、hyper | RFC 9110 §2.5 SHOULD 按 1.1 处理 |
| 目标含 0xFF 仍接受 | nginx、Go、gunicorn | RFC 9112 §3.2（400 是 SHOULD） |
| 其他：无冒号的头部行被忽略、`identity` 编码被接受、chunk 扩展里的裸 LF、关闭请求后有多余字节时整条连接 400 | nginx、gunicorn、Node | RFC 9112 §5、§7、§9.6 |
| RFC 允许、规约未建模：拒绝 Content-Length 尾部字段 | Node、gunicorn | RFC 9110 §6.5.1 |

局限：这批测量里没有 HAProxy、Apache、Envoy 这类代理；归档是一次性测量，server 版本固定在 `versions.json`。要扩大范围，需要在有 Docker 的机器上用当前规约镜像重跑 Garden。`compare.py` 在本地约 4.5 分钟，没有放进 CI。

## 字段解析器差分

`validation/fields/`：把 `http_date`、`etag_list`、`parse_ranges`、`parse_content_range`、Cache-Control、delta-seconds 抽取出来（`FieldsDump.v`），与按 RFC 文法写的独立 Python 参照实现比对，输入由 RFC 文法生成再做变异（`fields_check.py`，结果 `validation/results/fields.md`）。

| 字段 | 现象 | RFC | 判断 |
|---|---|---|---|
| Content-Range | 接受 `bytes 9-6/3`（first > last、last ≥ complete-length） | RFC 9110 §14.4 规定这样的值无效 | 规约过宽，已修复：`parse_content_range` 要求 first ≤ last < complete-length（`parse_content_range_valid`） |
| Content-Range | 只认小写 `bytes`，拒绝 `ByteS */0` | RFC 9110 §14.1 range unit 不区分大小写 | 规约过窄，已修复 |
| Content-Range | 拒绝 `bytes 5-5/*`（长度未知） | RFC 9110 §14.4 文法允许 `"*"` | 规约过窄，已修复：新增 `CRSatU` |
| HTTP-date | 拒绝 1970 年以前的年份 | RFC 9110 §5.6.7 没有下限 | 规约过窄，已修复：`http_date` 改为从 0000-01-01 起算的秒数（Unix 时间加 `unix_offset`） |
| Range | 接受 `bytes= -22`（`=` 后有空白） | RFC 9110 §14.2 文法不允许 | 规约略宽，无害 |

## S4 与缓存的独立评审

两个评审者只读 RFC 原文和去掉注释的 `.v` 文件。下表是读代码确认过的主要问题，完整清单（S4 F1–F17、缓存 1–18）已交给写规约的线程。

| 部分 | 问题 | RFC |
|---|---|---|
| 代理转发 | `fwd`/`rfwd` 删除 Transfer-Encoding 但只解码 chunked，gzip 内容被当成无编码转发（已修复：`proxy_fwd`、`rfwd_client` 只在只有 chunked 时转发，`proxy_fwd_te_plain`） | RFC 9112 §6.1、§7 |
| 代理转发 | `rfwd_client 0` 把 1xx/101 转发给 HTTP/1.0 客户端（已修复，`no_1xx_forwarded_to_http10`） | RFC 9110 §15.2 MUST NOT |
| 代理转发 | 不补 Date；`add_date` 保留过时的日期格式（补 Date 已修复：`rfwd_dated_has_date`。过时格式不改：代理转发的是源站生成的 Date，§5.6.7 的 IMF-fixdate 要求针对生成方） | RFC 9110 §6.6.1、§5.6.7 |
| 发送方 | `ser_ok`/`rser_ok` 只查字节类别，不查字段语义；405/401/407 缺必需字段；带内容的 OPTIONS 不要求 Content-Type；序列化器生成不了 chunked（405/401/407 已修复：`one_ok_required`；OPTIONS 已修复：`client_options_content_type`；非 http 的 absolute-form 也要求 Host 等于去掉 userinfo 的 authority。`client_ok` 和 `one_ok` 现在还检查空列表元素、Cache-Control 的 delta-seconds 不加引号（`sender_lists_ok`），`client_ok` 检查 If-Range 必须带 Range、不能是弱 ETag（`if_range_ok`）。chunked 序列化还没做，放到 nginx/HAProxy 响应生成时一起做） | RFC 9110 §15.5.6、§11.6.1、§9.3.7 |
| 发送方 | `resp_206 []` 生成零个 part 的 multipart；接受 600–999 状态码（均已修复：`resp_206_has_parts`；`rser_ok` 只接受 100–599） | RFC 9110 §14.6、§15 |
| 缓存 | `may_store` 允许存 304（已修复，`not_modified_not_stored`） | RFC 9111 §3 |
| 缓存 | `update_fields` 没有 §3.2 的例外字段（已修复，`update_skips_excepted`、`update_keeps_length`） | RFC 9111 §3.2 |
| 缓存 | `after_304 None` 返回 NotModified（已修复，`after_304_unconditional`） | RFC 9111 §4.3.4 |
| 缓存 | 存下的 206 可以回给不带 Range 的请求；弱 ETag 被放进 If-Range；无法解析的 If-Range 当作不存在；缓存从不评估 If-Range（均已修复：`partial_not_selected`、`validation_if_range_strong`、`ir_invalid_full`、`cache_if_range_false`） | RFC 9111 §3.3、RFC 9110 §13.1.5 |
| 缓存 | 缓存键里没有 URI；`combined_fields` 的字段来源不对；非法 If-Match 被忽略（均已修复：`other_uri_not_served`、`unsafe_forwarded`、`combined_from_stored_200`、`im_invalid_fails`） | RFC 9111 §2、§3.4，RFC 9110 §13.1.1 |

## 第二次需求表审计

范围：RFC 9111 全部 82 条已形式化条目、RFC 9110 第一轮没覆盖的 117 条，以及第一轮判为没体现、部分体现、分类不对的 43 条。完整结果在 `validation/results/requirements-audit-2.md`。

| 范围 | 条数 | 体现 | 部分 | 没体现 | 分类不对 |
|---|---|---|---|---|---|
| RFC 9111 | 82 | 66 | 12 | 3 | 1 |
| RFC 9110 新小节 | 117 | 99 | 9 | 6 | 3 |
| 第一轮的 43 条复查 | 43 | 27 | 9 | 4 | 1（另有 2 条已改为范围外） |

## 第二轮没做完的

- 上面的字段、S4、缓存问题已交给写规约的线程，修好后重跑 `fields_check.py` 和审计。
- 代理类 server（HAProxy 等）的实测和 nginx/HAProxy 的完整 profile 由写规约的线程在做。

# 第三次需求表审计（闭环）

第二次审计里没有体现、部分体现、分类不对或只在生成器里体现的条目，按当前代码逐条复查，完整结果在 `validation/results/requirements-audit-3.md`。每一条现在都落在四种状态之一，并写进 `scripts/rfc-reqs/classify.py`，`docs/rfc-requirements.md` 由 `scripts/rfc-reqs/build.sh` 重新生成：

- **已形式化**：后来的修复已经覆盖，或本轮在 `theories/AuditFixes.v` 补上：缓存不存隧道的响应 `tunnel_not_stored`，416 带 `Content-Range: bytes */len` 的 `range_416_content_range`；
- **有意近似**：MAY 类的许可，模型固定取其中一种允许的做法，比 RFC 窄、不比它宽，共 12 条；
- **范围外**：原来分类不对的 5 条；
- **待做**：仍未覆盖的 19 条，每条写明缺什么，都不涉及分帧或走私。

所以基线里「已形式化」从 390 条降到 354 条：降下来的 36 条在第二次审计里已经证明只是部分体现、被模型排除的许可或分类错误，现在各自有了如实的状态。

# 第四轮：用独立来源的用例检查 H2/H3/gRPC

H1 有 HTTP Garden 和 RFC 示例做对照，H2、H3、gRPC 之前只有 RFC 条款覆盖和自洽性证明，没有一份不来自本仓库的描述来检查规约。这一轮把别人写的用例当作规范检查项，交给抽取出的模型：h2spec（`summerwind/h2spec` `af83a65`）的 147 条服务器用例，gRPC 官方的 `PROTOCOL-HTTP2.md`、`http-grpc-status-mapping.md` 和互通测试描述，RFC 9204 附录 B 的 QPACK 示例，以及 RFC 9114 §4.2–§4.3 的请求规则。不连接任何服务器，也不运行任何实现。工具和驱动的边界写在 `validation/xcheck/README.md`，结果在 `validation/results/xcheck-*.txt`。先基于 main `ece57b4` 跑，PR 144（main `a235ab9`）合并后重跑，下面的数字和表是重跑后的；G1、G4、G5、Q3 在 PR 144 里修好了，表中保留并标为已修。

## 结论摘要（第四轮）

| 来源 | 用例 | 符合预期 | 不符合 |
| --- | --- | --- | --- |
| h2spec（`http2`、`hpack`、`generic`）及 2 条补充 | 149 | 146 | 3 条：`5.3.1/1`、`5.3.1/2` 是 RFC 7540 的旧条款，`6.9.2/2` 是驱动的限制（见表后）。首轮 19 条，X1–X8 已修 |
| gRPC 官方文档和互通测试 | 79 | 79 | 无（第二轮复审后加了 `rst/5`、`map/101` 两条，第三轮复审后加了 `h2/*` 五条、`life/*` 两条）。首轮 12 条归为 G2、G3、G6，已修（G1、G4、G5 在 PR 144 已修） |
| RFC 9204 附录 B 及变体，及连接级阻塞流 | 24 | 24 | 无（第四轮复审后删去 6 条 `/ric` 重复执行）。首轮 7 条归为 Q1、Q2、Q4，已在 QPACK 修订里修好（Q3 在 PR 144 已修） |
| RFC 9114 §4.2–§4.3 | 20 | 20 | 无。首轮 1 条即 X5，已修 |

- **帧层、错误码、SETTINGS、PING、GOAWAY、流状态的大部分规则与 h2spec 一致**：未知帧类型和标志、帧长上限、各类帧的长度与 stream 0 检查、idle 流上的非法帧、流号奇偶与递增、并发上限、字段块中插入其他帧、伪头部字段的各条 MUST、connection-specific 字段、content-length 与 DATA 不符，全部按 h2spec 的期望给出了同样的错误和作用范围。
- **找到的偏差集中在三处**：HTTP/2 的帧到流状态的衔接（PRIORITY 标志、HEADERS 带 END_STREAM 后的 CONTINUATION、两个方向的流控窗口）、HPACK 的两条 MUST 被做成了决策点，以及 gRPC、QPACK 各自缺的一块（1xx、grpc-status 优先、RST_STREAM 映射；post-base 引用和已驱逐条目）。没有一条涉及 H2/H3 到 H1 的降级分帧，`docs/h2-h3-design.md` 的不走私结论不受影响，但 X1、X2 说明当前的帧层会拒绝一部分合法请求。
- 这些偏差交给按 RFC 评审修订语义的线程处理（`Qpack.v`、`H2Resp.v`、`H3Msg.v`、`Grpc.v` 正由它修改），本轮没有改动规约。PR 144 修了 G1、G4、G5、Q3；之后分批修了 X1、X2 与 stream 0（PR 149）、Q1、Q2、Q4、X3、X4，以及 X5–X8、G2、G3、G6，上面的数字是全部修完之后重跑的。

## HTTP/2（h2spec）

| # | 严重度 | 类别 | 内容 | 依据 | 用例 |
| --- | --- | --- | --- | --- | --- |
| X1 | 高（已修） | 过窄 | 带 PRIORITY 标志（0x20）的 HEADERS：`H2Wire.glue`/`front` 只去掉 padding，不去掉 5 字节的优先级字段，它们被当成字段块交给 HPACK，合法请求得到 COMPRESSION_ERROR | RFC 9113 §6.2：这三个字段「only present if the PRIORITY flag is set」，不属于字段块片段 | `generic/3.2/3`，以及 `http2/5.3.1/1`（同一原因） |
| X2 | 高（已修） | 过窄 | HEADERS 带 END_STREAM 但不带 END_HEADERS 时，`H2State.recv_step` 在 HEADERS 上就把流转进 half-closed (remote)，随后的 CONTINUATION 得到 STREAM_CLOSED。`H2State` 没有把 CONTINUATION 当作 HEADERS 的一部分 | RFC 9113 §6.2：「a HEADERS frame with the END_STREAM flag set can be followed by CONTINUATION frames on the same stream. Logically, the CONTINUATION frames are part of the HEADERS frame」 | `generic/3.10/1`、`generic/3.10/2`、`http2/6.10/1`，`http2/6.10/5` 的错误码因此也不同 |
| X3 | 中（已修） | 缺失 | 对端的 SETTINGS_INITIAL_WINDOW_SIZE 不作用于之后打开的流：`H2Flow` 里新流的窗口取 profile 的 `fp_init`，`set_initial` 只平移已经在表里的流。服务器向一条新流能发多少字节，模型给不出对端设定的值 | RFC 9113 §6.9.2 | `http2/6.5.3/1`、`6.9.1/1`、`6.9.2/1`、`6.9.2/2` |
| X4 | 中（已修） | 过宽 | 接收窗口和发送窗口共用一个 `wins`（`H2Flow.flow_run`、`credit`、`recv_flow`）：收到的 WINDOW_UPDATE 加到 DATA 扣减的同一个数上。于是 (a) 已收 65535 字节 DATA 后，WINDOW_UPDATE(0, 2^31−1) 让真实的发送窗口超过 2^31−1，模型不报 FLOW_CONTROL_ERROR；(b) 对端先用 WINDOW_UPDATE 抬高「窗口」，再发超过连接接收窗口的 DATA，严格 profile 也拒绝不了 | RFC 9113 §5.2.1、§6.9.1（超过上限 MUST 报错）、§6.9（MAY 拒绝超窗的 DATA） | 补充用例 `extra/flow/1`（MUST）、`extra/flow/2`（MAY） |
| X5 | 中（已修） | 过宽 | `PlFieldValue` 档（lenient）接受空的 `:path` | RFC 9113 §8.3.1、RFC 9114 §4.3.1：http/https 的 `:path` MUST NOT 为空 | `http2/8.1.2.3/1`，H3 的 `empty-path` |
| X6 | 中低（已修） | 过宽 | 动态表大小更新可以出现在字段块的中间或末尾（`Hpack.hdecode_step` 不看位置） | RFC 7541 §4.2：「MUST occur at the beginning of the first header block following the change」；h2spec 按解码错误处理 | `hpack/4.2/1` |
| X7 | 中低（已修） | 过宽 | Huffman 填充是否校验做成了决策点 `hp_pad`，lenient 接受超过 7 位的填充和不是 EOS 前缀的填充 | RFC 7541 §5.2：两种情形都「MUST be treated as a decoding error」 | `hpack/5.2/1`、`hpack/5.2/2` |
| X8 | 低（已修） | 有争议 | closed 流上收到 DATA（客户端发过 RST_STREAM 之后，或两端都结束之后），lenient 静默丢弃，h2spec 要求 STREAM_CLOSED | RFC 9113 §6.1 对 DATA 是 MUST；§5.1 又说「can perform this minimal processing for all streams that are in the "closed" state」。`H2Errata` 只讨论了 idle，closed 取了 §5.1 的读法，应在那里写明 | `http2/5.1/8`、`http2/5.1/11` |

另外两点：

- `http2/5.3.1/1`、`5.3.1/2`（HEADERS 或 PRIORITY 帧依赖自己）只在 RFC 7540 里是 PROTOCOL_ERROR，RFC 9113 已删掉这条，模型接受是对的。`5.3.1/1` 首轮还因 X1 失败，X1 修好后只剩这个原因。
- `H2State.conn_recv` 曾把 stream 0 上的 WINDOW_UPDATE 当成 idle 流上的帧，判 PROTOCOL_ERROR，驱动当时在调用前分流。修订后 `conn_recv` 把 stream 0 当作连接本身（SETTINGS、PING、WINDOW_UPDATE、GOAWAY、未知类型），驱动不再分流。
- 修订后（X1–X4）：`H2Wire.strip_headers` 去掉 PRIORITY 字段，CONTINUATION 不引起状态转移，`H2Flow` 分开接收和发送两组窗口，每组记着当前的初始窗口，新流从它开始。驱动随之改用 `strip_headers`，WINDOW_UPDATE 记到发送方向，DATA 记到接收方向，`WIN:` 报告发送方向的窗口。
- 修订后（X5–X8）：空的 http(s) `:path` 在 `H2Msg.project` 里拒绝；HPACK 的大小更新只能在字段块开头；Huffman 填充总是校验（`hp_pad` 去掉）；closed 流上的 DATA 按「是否本端 RST_STREAM 关的流」区分（`H2ClosedSignal.recv_step_closed_by`），驱动记录自己发过 RST_STREAM 的流。
- `http2/6.9.2/2` 仍不符合，原因在驱动：用例的期望 1 = 3 − 3（服务器已发的响应体）− 1 + 2，而驱动的服务器只回 HEADERS+END_STREAM，不发 DATA，模型给出 3 − 1 + 2 = 4，和它看到的帧一致。

## gRPC

| # | 严重度 | 类别 | 内容 | 依据 | 用例 |
| --- | --- | --- | --- | --- | --- |
| G1 | 中（PR 144 已修） | 过宽/错读 | `grpc_read_resp` 对非 200 的 `:status` 一律查表，即使响应带了 `grpc-status`：`:status 503` 加 `grpc-status 8` 读成 UNAVAILABLE 而不是 RESOURCE_EXHAUSTED | `http-grpc-status-mapping.md`：「This table is to be used only for clients that received a response that did not include grpc-status. If grpc-status was provided, it must be used」 | `map/grpc-status-wins` |
| G2 | 中（已修） | 过窄 | 先收到 `:status 100` 再收到正常响应：响应读法沿用请求方向的 `H2Wire.assemble`，第二个不带 END_STREAM 的 HEADERS 判为 malformed。`H2Resp.resp_headers` 已经有 1xx 的状态机，但 gRPC 的响应读法没有用它 | 同一文档：「1xx should have the entire header skipped and a subsequent header be read」；RFC 9113 §8.1 | `map/1xx` |
| G3 | 中（已修） | 缺失 | RST_STREAM 到 gRPC 状态码的映射（NO_ERROR、PROTOCOL_ERROR 等 → INTERNAL，REFUSED_STREAM → UNAVAILABLE，CANCEL → CANCELLED，ENHANCE_YOUR_CALM → RESOURCE_EXHAUSTED，INADEQUATE_SECURITY → PERMISSION_DENIED）没有建模：RST_STREAM 被当成无关帧，流停在「未结束」 | `PROTOCOL-HTTP2.md` 的 Errors 一节 | `rst/*`，10 条 |
| G4 | 低（PR 144 已修） | 过宽 | 响应方向 Compressed-Flag 为 1 但没有 `grpc-encoding` 时照样接受（请求方向有 `compression_ok`，响应方向没有） | `PROTOCOL-HTTP2.md`：「If the Message-Encoding header is omitted then the Compressed-Flag must be 0」 | `resp/compressed-no-encoding` |
| G5 | 低（PR 144 已修） | 错读 | `:status 200` 但没有 `grpc-status` 的 Trailers-Only 读成协议错误（客户端报 INTERNAL），文档的说法是 UNKNOWN | `http-grpc-status-mapping.md`：「200 is UNKNOWN because there should be a grpc-status」 | `map/200-no-status` |
| G6 | —（已修） | 已记录的近似 | `grpc-message` 不做百分号解码，`special_status_message` 读出的是编码后的字节 | `docs/grpc.md` 的「近似」 | `interop/special_status_message` |

`resp/no-trailers`（200、有消息、没有 trailers）的预期在重跑时放宽：`PROTOCOL-HTTP2.md` 把它当作协议违规（grpc-go 报 INTERNAL），状态码映射文档对任何缺 `grpc-status` 的 200 读成 UNKNOWN，两份官方文档各支持一种读法，PR 144 按 G5 改成 UNKNOWN 后取后者，三种结果都算符合。

第二轮复审（R01、R02）之后：`grpc_client` 的每个头部节都经 `H2Resp.resp_headers`，101 判畸形；STREAM_CLOSED 复位没有 gRPC 状态（`NOSTATUS`）。补了 `rst/5`、`map/101` 两条用例，gRPC 共 72 条全部符合。

第三轮复审（T03）之后：`grpc_client` 先按 HTTP/2 客户端读整条响应流（`Grpc.h2_resp_stream`，完整响应经 `H2Resp.accept_resp`），再读 gRPC 状态。补了 RFC 9113 §8 经 H2 继承的五条用例：trailer 里的伪头字段、响应里的请求伪头字段、Content-Length 与 DATA 不符、trailer 里的 connection 字段、大写字段名，期望都是 `PROTOCOL_ERROR`。gRPC 共 77 条全部符合；原有 72 条结果逐字不变。

第三轮复审（T04、T06）之后：尚未结束的流输出 `PENDING`，与 STREAM_CLOSED 复位的 `NOSTATUS` 分开，补了 `life/pending`、`life/pending-data`。比较方式按期望的形式分三档并在汇总行里分别计数：整条输出相等（44 条）、只比状态码或「读出调用」（34 条，期望以空格结尾）、两份官方文档允许不同结果（1 条，`resp/no-trailers`）。`map/101`、`resp/compressed-no-encoding` 原来允许 `PROTOCOL_ERROR` 或 `STATUS 13`，现在与 Rocq 定理（`ex_101_rejected` 等）一样只允许 `PROTOCOL_ERROR`。gRPC 共 79 条全部符合。

修订后（G2、G3、G6）：`Grpc.grpc_client` 按事件读整条响应流，跳过中间响应，流结束前的 RST_STREAM 按文档的表给出状态；`grpc_message_text` 做百分号解码。驱动的响应读法改成帧、`glue`、`hdecode_block` 再交给 `grpc_client`。

修订前就一致的用例（共 58 条）：状态码映射表的全部行（单独查表和整条响应两种方式），Trailers-Only，消息跨 DATA 帧切分，`large_unary` 的 271828 和 314159 字节消息，两种 streaming 的多条消息，压缩标志与 `grpc-encoding`，content-type、TE、`:method`、路径格式的拒绝，`custom_metadata` 的二进制头（带不带 base64 填充都接受），以及 `PROTOCOL-HTTP2.md` 自己的 unary 示例。

## QPACK（RFC 9204 附录 B）

| # | 严重度 | 类别 | 内容 | 依据 | 用例 |
| --- | --- | --- | --- | --- | --- |
| Q1 | 高（已修） | 过窄 | `Qpack.dynamic_ref_ok base abs` 是 `abs < base`。按参数名传 Base 时，所有 post-base 引用都被拒，RFC 自己的 B.2 示例就过不了（B.3–B.5 因此跑不到） | RFC 9204 §4.5.3、§4.5.5（post-base 引用 abs ≥ Base），§2.2.3（只有 abs ≥ Required Insert Count 或已驱逐才是错误） | `B.2`–`B.5` |
| Q2 | 高（已修） | 缺失 | 如果把这个参数读成 Required Insert Count，B.2–B.5 全部通过，但「引用已被驱逐的条目」就没有任何检查：B.5 之后再引用绝对索引 0，模型放行，只有驱动查表时发现条目不在。两种读法下都有一条 MUST 不成立，需要两个条件一起判 | RFC 9204 §2.2.3：「a dynamic table entry that has already been evicted or that has an absolute index greater than or equal to the declared Required Insert Count ... MUST treat this as a connection error of type QPACK_DECOMPRESSION_FAILED」 | `B.5-evicted-ref` |
| Q3 | 低（PR 144 已修） | 过窄 | Required Insert Count 比所需大、且解码方不取 §2.2.1 的 MAY 时，`ric_verdict` 返回 `RicBlock`。此时引用的条目都已到达，没有可等待的东西，不报错就应正常解码 | RFC 9204 §2.2.1 | `B.2-ric-large-blocking` |
| Q5 | 高（已修，第三轮复审 T05 时发现） | 过窄 | `decode_insert_count` 以 TotalNumberOfInserts 而不是 MaxValue = TotalNumberOfInserts + MaxEntries 回绕，解不出比已收插入数更大的 Required Insert Count，所以任何会阻塞的字段节都被当成 QPACK_DECOMPRESSION_FAILED；另外 ReqInsertCount 等于 FullRange 时给出 0 而不是报错。原有用例里阻塞只出现在 `B.2-blocked`（承诺 0 个阻塞流，期望恰好也是这个错误），所以没有暴露 | RFC 9204 §4.5.1.1 的伪代码 | `blk/*`，`insert_count_rfc_example` |
| Q4 | 低（已修） | 定义错误 | `eviction_ok` 差一：`kept` 把新条目也算进去，允许驱逐一个未确认的条目。解码方这条检查本身比 RFC 严（§2.1.1 是编码方的 MUST NOT），但按模型自己的规则也算错了 | RFC 9204 §2.1.1 | `evict-only-entry` |

修订后：`Qpack.field_ref_verdict` 同时拿 Required Insert Count 和 Base，引用必须落在 [已驱逐条数, Required Insert Count) 之内，post-base 引用按 Base + i 算；`eviction_ok` 改成严格小于。驱动随之改为调用 `field_ref_verdict` 和 `encoder_ref_verdict`，并在解出一个 Required Insert Count 非零的字段节后把已确认数推进到它（§4.4.1 的 Section Acknowledgment）。`B.5-evict-unacked` 只重放编码方指令流，解码方一次确认都没发，按模型在解码方核对 §2.1.1 的规则应当拒绝，期望值改成 QPACK_ENCODER_STREAM_ERROR，和 `evict-only-entry` 一致；修订前它「通过」是 Q4 的差一造成的。

第三轮复审（T05）之后：阻塞流的数量不再由驱动给定（修订前驱动给 `blocked_verdict` 传 1，遇到第一个阻塞的字段节就停）。等待中的字段节表在模型里（`Qpack.block_section`、`Qpack.unblock`）：按流计数，同一流的多个字段节只算一个；Insert Count 增长后按流内顺序放行。驱动只按模型给的标签保存字段节的字节，在每个 `ENC` 步之后调用 `unblock`，把放行的字段节重新交给 `qsection_verdict`。新增 `blk/*` 五条：阻塞后被插入放行、两个流超过承诺 1、同一流两个字段节只算一个、两个流在承诺 2 之内都被放行、只到一条插入时第二个流超限。为此修了 Q5。原有 24 条结果逐字不变，共 29 条全部符合。

第四轮复审（U03、U04）之后：记录文件保存每条用例的整条模型输出（此前只存最后 220 个字符，5 条被截断，`check-xcheck.sh` 比较的是截断后的文本）；6 条 `/ric` 用例与对应的普通用例调用同一个模型函数，是重复执行，删去。`B.5-evicted-ref` 改为普通用例（它原先只有 `/ric` 版本）。QPACK 共 23 个不同场景，全部符合。

第四轮复审（U02）之后：新到字段节是立即解码还是排队也交给模型（`Qpack.qsch_step`），驱动只在模型交付时解析字节；补了 `blk/stream-order`（流 4 的第一个字段节阻塞时，第二个字段节虽然不引用动态表，也要排在它后面）。修订前的驱动会先解码第二个。共 24 条全部符合，其余 23 条结果逐字不变。

其余与 RFC 一致：B.1，容量超过 SETTINGS_QPACK_MAX_TABLE_CAPACITY，条目大于容量，静态索引 99，Required Insert Count 比所需小，§2.2.1 的 MAY（impatient 档报错），负的 Base，编码后的 insert count 超过 2×MaxEntries，阻塞流超过承诺。

第二轮复审（R05、R06）之后：字段节的判定整体由 `Qpack.qsection_verdict` 给出（阻塞、逐行引用、由引用推出的 Required Insert Count），驱动只负责把字节解析成抽象的字段行和拼出字段表；24 条结果与修订前逐字相同。哪些结论来自模型、哪些来自驱动，见 `validation/xcheck/README.md` 的 QPACK 段。gRPC 文档固定到 grpc/grpc `10d0588124cf676cba1a963082992aebd355c89a`。

第五轮复审（5.3）之后：`qpack_cases.py` 检查结果条数等于用例数（此前用 `zip`，少一条结果时汇总里的用例数不会变）。驱动的 `Set Dynamic Table Capacity` 改为调用模型的 `QpackH3.do_set_capacity`，按 §3.2.3 逐出放不下的条目（此前只改容量）；24 条结果逐字不变。

## H3 请求流经 QPACK 解码器连接（第五轮复审 5.3）

`h3msg_cases.py` 的 20 条用例把字段表直接交给 `H3Msg.h3_accept`，新加的三态组合语义（`h3_outcome_q`）此前只有 Rocq 证明。`h3q_cases.py` 的 16 条用例走完整的组合：请求流的字节由 `H3Wire.h3_frames` 分帧，每个 HEADERS 帧的字段节作为事件交给 `QpackH3.qc_step`（何时解码、对哪张表解码、结果保存都在模型里），再由 `h3_outcome_q` 通过 `QpackH3.dq_conn` 读出。用例按 RFC 9114 与 RFC 9204 写出每个 `OUT` 时刻应有的结果：

- 只用静态表：结束时 ACCEPT，未结束时 WAIT；未结束的流即使字段节阻塞也是 WAIT（先等请求流字节）；
- 阻塞后放行：BLOCKED，插入到达后 ACCEPT；另一个流不受影响；trailer 节阻塞同样让请求 BLOCKED；
- 解码一次：已 ACCEPT 的流在条目被逐出后仍是 ACCEPT（`QpackH3.qc_dec_later` 的可观察面）；同样的字节在逐出之后作为另一个流的字段节到达，引用已逐出的条目，DECODE_ERR（§2.2.3）；
- 承诺 0 个阻塞流时阻塞的字段节是连接错误；
- 放行后才看得出的畸形（缺 `:path`）：BLOCKED 后 MALFORMED；
- Required Insert Count 比所需大（§2.2.1 的 MAY）：impatient 档 BLOCKED 后 DECODE_ERR，tolerant 档 BLOCKED 后 ACCEPT；
- 帧层：没有 HEADERS 就结束是 INCOMPLETE，DATA 在 HEADERS 前、请求流上的 SETTINGS 是 H3_FRAME_UNEXPECTED，结束在帧中间是 H3_FRAME_ERROR。

16 条全部符合。之后加了 `frame/data-first-then-partial`：DATA 在 HEADERS 之前，后面再跟半个帧，流未结束与已结束两种情况都应是 H3_FRAME_UNEXPECTED；修订 `H3Wire.h3_front` 之前模型给出 WAIT 与 H3_FRAME_ERROR（见 `docs/rfc-coverage.md`「跨协议统一的观察结果理论」）。共 17 条全部符合。驱动在这里做的事：按 §4.3、§4.5 解析线格式（Huffman 用模型的 `Hpack.huff`），把字段节绑定到它在本流上到达时的标签。用例的编码器在 `h3q_cases.py` 里，也是手写的。

## 第四轮没做的

- HTTP/3 的帧层、流类型和控制流（RFC 9114 §6–§7）没有找到可用的独立用例集；QPACK 只用了附录 B，没有用 qpackers/qifs 的互通文件（需要完整的解码器，`Qpack.v` 没有线格式层）。
- h2spec 里几条要服务器发送 DATA 的用例（流控、SETTINGS 同步）只比较了窗口数值，因为模型没有服务器的发送路径。
- 用例集本身也会出错：X8 和 `5.3.1/2` 就是 h2spec 沿用 RFC 7540 的地方。每条不一致都对照了 RFC 9113/7541/9204/9114 的原文再分类。
