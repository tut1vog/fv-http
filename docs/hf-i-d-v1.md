# HTTP 协议形式化 HF-I-D（HF31–HF40）：中间代理与客户端响应处理

HF-I-D 补上往返的后半程和中间一跳：代理可以怎样转发，客户端收到响应后可以怎样做。它同时收尾 HF-I：前三轮留给本轮的条目全部处理，第 7 节给出每一条的归属。

新增七个 Rocq 文件，共 178 条结论。HF 全部文件<!-- hf-count: HFAgent HFCheck HFClient HFConditional HFContext HFExchange HFMethod HFPartial HFProcessing HFProxy HFReceive HFRegress HFRelay HFStatus HFTarget HFTurn HFUri = 454 -->共 454 条，全部闭合、不含公理（`scripts/check-hf.sh`）。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFCheck.v` | HF31 | 执行方法之前的检查 |
| `theories/HFProxy.v` | HF32–HF34 | 代理转发请求与响应 |
| `theories/HFReceive.v` | HF35 | 服务器写出、客户端读回；206 的读取 |
| `theories/HFUri.v` | HF36 | URI-reference 的解析与重定向目标 |
| `theories/HFAgent.v` | HF37、HF38 | 自动重定向、循环、错误响应 |
| `theories/HFRelay.v` | HF39 | 经一个代理的完整往返 |
| `theories/HFPartial.v` | HF35、HF40 | 客户端的条件请求与范围请求，部分响应的合并 |

## 0. 结论

1. **单个请求的往返完整了。** `HFReceive.Direct` 是客户端与源服务器之间的完整往返，`HFRelay.Relay` 是中间有一个代理的完整往返。两种情形下，客户端看到的最终响应都是源服务器所选的那一个（`direct_sees`、`relay_sees`；代理一侧允许的差别见第 3 节）。
2. **转发是关系。** RFC 允许代理做选择的地方，例如是否转发给代理的凭据、是否缩短 Via、是否屏蔽某些字段，`FwdReq` 与 `FwdResp` 都保留；参考算法 `relay_req`、`relay_resp` 遵守全部 SHOULD（`relay_req_ok`、`relay_resp_ok`）。
3. **「正常检查」成为关系。** HF-I-B 里由外部给出的 `l_pre` 现在可以由 `HFCheck.PreFrom` 推出；原来的前提 `PreOk` 成为定理（`pre_from_ok`），往返的非空性不再需要它（`checked_turn`）。
4. **重定向的目标有定义。** `HFUri.resolve` 是 RFC 3986 §5.2 的解析算法，§5.4 的全部例子都由 Rocq 计算验证。
5. **修正了旧定义的两处偏差**（第 6 节）：multipart 边界串原来可以是任何字符串，包括空串；缓存只持有弱实体标签时会把日期写进 If-Range。

与前三轮一样，关系对 RFC 文字的忠实性不是定理，依据是第 7 节的追溯与评审。

## 1. 三类内容分开

| 类别 | 例子 | 位置 |
| --- | --- | --- |
| 协议规则 | 必须移除的字段、Max-Forwards 的更新、不得修改的字段、哪些错误允许再次发送 | `FwdReq`、`FwdResp`、`Check`、`Recovers` |
| 应用或部署的选择 | 凭据是否有效、负载是否过高；代理屏蔽哪些字段、是否变换正文；用户代理是否把 POST 改成 GET | `Holds` 的理由、记录 `proxy`、记录 `agent` |
| 外部事实 | 下一跳是不是代理、用户是否同意重定向、请求是否走了另一条连接、错误说明用什么格式 | `px_next`、`ag_confirms`、`attempts`、参数 `reads` |

## 2. 执行方法之前的检查（HF31）

§13.2.1 要求：不带条件时，在处理正文之前就会得到 2xx 与 412 以外状态的请求，条件必须忽略。`Check s q st` 表示只看请求头就足以用 `st` 回答：

| 检查 | 由谁决定 | 状态 |
| --- | --- | --- |
| 方法没有实现；目标不允许这个方法 | 协议 | 501；405 |
| 目标不支持部分 PUT；PUT 要应用到别处；CONNECT 的端口无效；GET 的目标没有表示 | 协议加资源状态（`Decided`） | 400；重定向；400；404 |
| 凭据、大小、负载等理由 | 应用给出理由，协议规定状态码的含义与义务 | 4xx、5xx |

`PreFrom` 说 `l_pre` 要么是某个检查的状态，要么是 200，且没有任何协议能决定的检查被漏掉。由此：

| 定理 | 内容 |
| --- | --- |
| `pre_from_ok` | 每个检查都有一个遵守全部 SHOULD 的回答，因此 `PreOk` 成立 |
| `decided_check`、`pre_exists` | 协议能决定的情形都有对应的检查；总有一个合法的 `l_pre` |
| `decided_ignores_conditions` | 被检查决定的请求，条件与 Range 都不起作用，状态就是检查的状态 |
| `checked_turn` | HF-I-C 的 `turn_nonempty` 去掉前提 `PreOk` |

## 3. 代理转发（HF32–HF34）

**请求（`FwdReq`）。**

| 义务 | 内容 |
| --- | --- |
| 目标 | 发给另一个代理时原样；发给源服务器时只留 path 与 query，空路径写成 `/`，OPTIONS 写成 `*` |
| Host | 目标带 authority 时由它重写，否则不变 |
| Connection | 移除它点名的字段，再移除或替换它自己；已知只管一跳的字段 SHOULD 移除，不论是否被点名 |
| 其他字段 | 值与顺序不变，除非代理配置为屏蔽它；Authorization 不得修改 |
| Via | 旧成员之后加上自己；可以去掉注释、用假名、合并协议相同的相邻成员，但记录过的协议都还在（`via_protocols`） |
| Max-Forwards | TRACE、OPTIONS：0 不转发；否则减一，且不超过代理支持的最大值。没有这个字段时不生成 |
| 循环 | 不把 Via 里已有自己名字的请求再发给自己（`no_second_pass`） |

不管经过多少个代理，带 Max-Forwards 的 TRACE 与 OPTIONS 最多转发那么多次（`hops_bounded`）。HF-I-A 要求转发时保留条件字段与 Range（`FwdKeeps`），由 `FwdReq` 推出（`fwd_keeps_conditions`）。

**响应（`FwdResp`、`FwdAll`）。** 状态不变，只有变换代理可以把 200 改成 203。Allow、WWW-Authenticate、Authentication-Info 不得修改。标了 `no-transform` 的正文不变（`no_transform_kept`）。HEAD 与 304 的 Content-Length 或者原样转发，或者去掉。1xx 全部转发（`interim_all_forwarded`），两种例外是 HTTP/1.0 客户端，以及代理自己要求的 100。

参考算法遇到不能转发的消息会停下：请求由代理自己回答，响应换成 502。例如 `Connection: host` 会使转发后的请求没有 Host。

## 4. 客户端（HF35–HF38）

**接收（HF35）。** `Writes` 把所选的响应写成 HTTP/1.1，`Sees` 是任何客户端 profile 的读取。读法只有一种（`sees_unique`）。临时响应不影响最终响应；不认识的状态码按类别处理（`direct_class`）。

**206 与范围请求。**

| 义务 | 定理 |
| --- | --- |
| 从 Content-Type 与每部分自己的 Content-Range 判断收到哪些范围，不依赖请求了什么 | `Holds206`、`gen206_read` |
| 每个字节的位置与表示一致 | `pieces_true` |
| 边界串不出现在任何部分里时，multipart 正文只有一种分法 | `multi_unique`、`gen206_apart` |
| 不能处理 multipart 就不要多个范围；升序；不要合起来比单个范围更费的多个范围 | `RangeAsk`、`range_ask_ok` |
| If-Range 只与 Range 同用；不用弱标签；没有任何标签且日期是强验证器时才用日期 | `IfRangeOk` |
| 更新已存的响应时，If-None-Match 列出全部标签 | `Revalidates`、`revalidates_all` |
| 强验证器相同才合并；合并后的字段来源；得到整个表示时按完整的 200 处理 | `MayCombine`、`joined_true`、`combined_whole`、`combined_must` |

Accept-Ranges 不是 `RangeAsk` 与 `Learns` 的参数：收没收到它，客户端都可以要范围，也都只能从实际的响应判断得到了什么。

**URI（HF36）。** `parse_ref` 与 `print_ref` 互逆（`print_parse`、`parse_print`）。`remove_dots` 的结果不含 `.` 与 `..` 段，再做一次不变。重定向目标没有片段时继承原 URI 的片段（`redirect_fragment`），201 的 Location 不继承（`created_no_fragment`）；§10.2.2 的两个例子见 `rfc9110_location`。

**自动重定向（HF37）。** `Redirects` 细化 HF-I-B 的 `Follows`（`redirects_follow`），规定目标与 Host、方法、正文，以及字段：用户代理自己生成的字段重新生成，描述正文的字段随正文去掉，其余保留。不安全的请求只有在用户同意，或改成读取时才能自动重定向（`unsafe_redirect`）。循环：`Intervenes` 要求在有限个地址里转圈的重定向必在有限步内停下；记住去过的地址和限制次数都满足（`visited_intervenes`、`limit_intervenes`），一直跟随不满足（`always_loops`）。

**错误响应（HF38）。**

| 内容 | 表达 |
| --- | --- |
| 正文说明错误是什么、是暂时还是永久 | `Explains`；格式由应用决定，用参数 `reads` 表示 |
| 201、406、409、505，以及不合约束的 PUT 要说明的内容 | `Tells` |
| 显示给用户 | `ReactOk`、`user_learns` |
| 可以再次发送：401、403、407、408、411、413、417、421 | `Recovers`；方法、目标与正文都不变（`recovers_same_ask`） |
| 403 之后不自动用同样的凭据重发 | `forbidden_not_again` |
| 401、403、407、411、413 之后重发，第一次没有被执行 | `recovers_not_applied` |

## 5. 经一个代理的往返（HF39）

`Relay` 由四条消息组成：客户端发送、代理转发请求、源服务器回答、代理转发响应。每条消息由任意 profile 的接收方读取，1xx 随最终响应一起转发。

| 定理 | 内容 |
| --- | --- |
| `relay_asks`、`relay_safe` | 源服务器被要求做的事就是客户端要求的；安全请求经过代理仍然安全 |
| `relay_sees` | 客户端看到源服务器的最终响应：状态、正文，以及所有端到端字段 |
| `relay_interim` | HTTP/1.1 客户端收到的 1xx 与源服务器发出的一样多（代理没有自己要求 100 时）；HTTP/1.0 客户端只收到最终响应 |
| `relay_nonempty` | 代理能转发的请求都能完成这一往返，各方遵守全部 SHOULD |

`relay_nonempty` 的前提：代理的名字是一个 token；对读到的请求，`relay_req` 有结果；源服务器有一个能写成 HTTP/1.1 的回答，它不是 426，也没有在 Connection 里点名 Allow、WWW-Authenticate、Proxy-Authenticate。`direct_nonempty` 只要求源服务器有能写成 HTTP/1.1 的回答。

## 6. 解释决定与旧定义的修正

以下解释请在评审时裁定：

| 编号 | 问题 | 选择 |
| --- | --- | --- |
| HF-Q17 | SHOULD 显示错误正文，与允许自动恢复是否冲突 | 客户端按状态码允许的方式继续时，不要求显示；401 重复同一个质询、且已尝试过认证时，仍要求显示（§15.5.2） |
| HF-Q18 | GET 的目标没有表示时，条件是否还要求值 | 不求值，回答 404。404 在处理正文之前就能决定，属于 §13.2.1 的「正常检查」。因此 `If-Match: *` 得到 404，不是 412 |
| HF-Q19 | Connection 点名了不得修改或必须重写的字段怎么办 | 移除优先：被点名的 Allow 等字段去掉。Max-Forwards 去掉收到的，仍发送更新后的。Host 被点名时不能转发 |
| HF-Q20 | §7.6 的「防止无限循环」用什么机制 | RFC 没有规定。这里要求不把 Via 中已有自己名字的请求再发给自己 |
| HF-Q21 | 多个范围何时「本质上更低效」 | 各部分的字节数加上每部分的固定开销，不小于覆盖它们的单个范围；开销是参数 |
| HF-Q22 | 任何边界串都会在数据中出现时怎么办 | 忽略 Range，发送完整的 200。这需要极大的数据，只为让关系在所有情形下都有回答 |

旧定义的偏差，回归在 `theories/HFRegress.v`：

| 编号 | 原偏差 | 修正 | 回归 |
| --- | --- | --- | --- |
| HF-D5 | `Gen206` 与参考算法接受任何 multipart 边界串，包括空串，也不要求它不出现在数据里（§14.6、RFC 2046 §5.1.1） | `HFProcessing.boundary_ok`；`exec` 在边界串不合用时忽略 Range；`exec_recommended` 与 `range_answer_allowed` 相应增加前提 | `hf_d5` |
| HF-D6 | `CacheMore.validation_fields` 在只有弱标签时把 Last-Modified 写进 If-Range（§13.1.5 的 MUST NOT） | 不再发送日期。RFC 9111 §4.3.1 对此只是 MAY，存储的响应也不能说明日期是强验证器 | `hf_d6` |

## 7. RFC 追溯与 HF-I 的收尾

编号同 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9110 的条目。

### 由 HF-I-A、HF-I-B、HF-I-C 转来的条目

| 条目 | § | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- | --- |
| 174、175 | 9.3.3 | 覆盖，含 201 正文的内容 | `A_act`、`HFAgent.Tells` | — |
| 178、179 | 9.3.4 | 覆盖，含错误说明 | `PutFits`、`HFAgent.Tells` | — |
| 207 | 10.1.1 | 覆盖 | `Rc_417` | — |
| 231、242 | 10.2.1、11.6.1 | 覆盖 | `fr_untouched` | — |
| 232 | 10.2.2 | 覆盖 | `redirect_to`、`redirect_fragment` | — |
| 263、283 | 13.1.1、13.1.4 | 覆盖：允许，不改变其他要求 | `may_prefer_412` | — |
| 266 | 13.1.2 | 覆盖 | `Revalidates` | — |
| 285、288、289 | 13.1.5 | 覆盖；日期是否为强验证器是客户端知道的事实 | `IfRangeOk` | — |
| 293 | 13.2.1 | 覆盖 | `Check`、`PreFrom` | — |
| 305、307 | 14.2 | 覆盖 | `RangeAsk` | — |
| 310、311 | 14.3 | 覆盖 | `RangeAsk`、`Learns` | — |
| 312 | 14.3 | 覆盖：允许，不约束 | `Origin.accept_ranges` | — |
| 313 | 14.3 | 未覆盖：在 trailer 中发送 | — | HF-III（trailer 的生成） |
| 314、318 | 14.4 | 覆盖：不认识的单位与无效的 Content-Range 没有位置，不能合并 | `placed`、`Kept` | — |
| 315 | 14.4 | 覆盖：转发与单位无关 | `fr_fields` | — |
| 317 | 14.4 | 覆盖：完整长度已知时 SHOULD 写明 | `Gen206` | HF-III（长度未知的流式响应） |
| 326 | 15.2 | 覆盖 | `FwdAll`、`interim_all_forwarded` | — |
| 330、344 | 15.3.7 | 覆盖 | `Holds206`、`Missing` | — |
| 335 | 15.3.7.2 | 部分：边界串已约束；正文只有一种规范写法，没有前导文字、空白填充与带引号的边界串 | `boundary_ok`、`multi_unique` | HF-II（media type 参数的一般写法） |
| 342 | 15.3.7.2 | 覆盖 | `RangeAsk` | — |
| 345–348 | 15.3.7.3 | 覆盖 | `MayCombine`、`joined`、`Combined` | — |
| 350 | 15.4 | 覆盖 | `Redirects` | — |
| 351 | 15.4 | 覆盖 | `Intervenes` | — |
| 355、380 | 15.4.1、15.5.7 | 覆盖；清单的格式由外部给出 | `MayChoose` | — |
| 364 | 15.4.5 | 覆盖：不带缓存的代理转发 304 | `FwdResp` | HF-IV（带缓存的代理） |
| 370、392 | 15.5、15.6 | 覆盖；说明的格式由外部给出 | `Explains` | — |
| 379、384、395 | 15.5.7、15.5.10、15.6.6 | 覆盖，同上 | `Tells` | — |
| 371、374、393 | 15.5、15.5.2、15.6 | 覆盖：是否显示；屏幕上的样子在模型之外 | `ReactOk` | — |
| 373、375、376、382、383、385、389 | 15.5 | 覆盖 | `Recovers` | — |

### 转发涉及的 §7.6、§7.7 条目

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 84 | 覆盖（HF-Q20） | `LoopOk`、`no_second_pass` | — |
| 85–87 | 覆盖 | `HopOk` | — |
| 88 | 部分：转发时只写代理自己的选项；哪些字段面向所有接收方由字段定义决定 | `HopOk` | HF-II（字段定义） |
| 89–92 | 覆盖 | `MfOk`、`max_forwards_zero` | — |
| 93、95、97、98、101、103 | 覆盖 | `ViaOk`、`ViaEdit` | — |
| 94 | 未覆盖：网关的义务与代理不同 | — | HF-II |
| 96、102 | 部分：没有表达缺省端口的解释，以及合并成员须属同一组织 | `ViaEdit` | HF-II |
| 99、100 | 未覆盖：防火墙入口的代理 | — | HF-II |
| 104 | 不补全主机名，是允许的行为之一 | `fq_host` | HF-II（补全的情形） |
| 105、106 | 覆盖 | `fq_host`、`next_target` | — |
| 107–109 | 覆盖；变换的内容不限定 | `fr_body`、`no_transform_kept`、`fr_fields` | — |
| 214 | 部分：代理转发带 Expect 的请求；没有表达先于正文转发 | `FwdReq` | HF-III（时机） |

### HF-I 之后的归属

| 归属 | 内容 |
| --- | --- |
| HF-II | 上两表中归 HF-II 的条目，以及 RFC 9110 其余各节 |
| HF-III | 连接复用、连接池、流水线、正文流式传输；Expect 的时机（204–206、209、211–215）；协议切换与隧道（118、187、189–191、193）；413 时终止连接（386）；trailer；chunked 的写出；RFC 9112 §9.3 的条目 96–109 |
| HF-IV | 时钟偏差（272、278）；由存储的 206 回答；带缓存的代理 |

HF 的终止条件不变：每条规范要求最终都必须完成形式化，或写明外部假设与不形式化的理由。`rfc-requirements.md` 是 S0 基线，由脚本生成，本轮没有改动它的状态栏。

### 已知限制

- 一次一个请求，一个代理，用 HTTP/1.1，正文用 Content-Length 定界。
- 代理不转发 trailer（§6.5.1 允许丢弃），不转发 Upgrade，因此没有经代理的协议切换；426 也不在 `relay_nonempty` 之内。
- 代理给下一个代理的凭据、它自己的质询不受约束。
- Location 不是合法的 URI-reference 时，§10.2.2 允许接收方尝试恢复；这里不定义恢复后的目标。
- 重定向只考虑 http 与 https。`Referer`、Cookie 等由用户代理生成的字段，其值是参数。

## 8. 独立性

导入闭包仍在 RFC 层内。白名单增加 `LastHop`、`SenderRules`、`Sender`、`Client206`，它们的闭包都不含安全概念、TD、实现模型或 Profile（`scripts/hf-imports.py`）。
