# HTTP 协议形式化 HF-I-D（HF31–HF40）：中间代理与客户端响应处理

HF-I-D 补上往返的后半程和中间一跳：代理可以怎样转发，客户端收到响应后可以怎样做。它同时收尾 HF-I：前三轮留给本轮的条目全部处理，第 7 节给出每一条的归属。

新增八个 Rocq 文件，共 222 条结论。HF 全部文件<!-- hf-count: HFAgent HFCheck HFClient HFConditional HFContext HFExchange HFMethod HFPartial HFProcessing HFProxy HFReceive HFRegress HFRelay HFStatus HFTarget HFTrip HFTurn HFUri = 512 -->共 512 条，全部闭合、不含公理（`scripts/check-hf.sh`）。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFCheck.v` | HF31 | 执行方法之前的检查 |
| `theories/HFProxy.v` | HF32–HF34 | 代理转发请求与响应 |
| `theories/HFReceive.v` | HF35 | 服务器写出、客户端读回；206 的读取 |
| `theories/HFUri.v` | HF36 | URI-reference 的解析与重定向目标 |
| `theories/HFAgent.v` | HF37、HF38 | 自动重定向、循环、错误响应 |
| `theories/HFRelay.v` | HF39 | 经一个代理的完整往返 |
| `theories/HFTrip.v` | HF31、HF39 | 接入前置检查的完整往返，以及它的非空性 |
| `theories/HFPartial.v` | HF35、HF40 | 客户端的条件请求与范围请求，部分响应的合并 |

## 0. 结论

1. **单个请求的往返完整了。** `HFReceive.Direct` 是客户端与源服务器之间的完整往返，`HFRelay.Relay` 是中间有一个代理的完整往返。两种情形下，客户端看到的最终响应都是源服务器所选的那一个（`direct_sees`、`relay_sees`；代理一侧允许的差别见第 3 节）。
2. **转发是关系。** RFC 允许代理做选择的地方，例如是否转发给代理的凭据、是否缩短 Via、是否屏蔽某些字段，`FwdReq` 与 `FwdResp` 都保留；参考算法 `relay_req`、`relay_resp` 遵守全部 SHOULD（`relay_req_ok`、`relay_resp_ok`）。
3. **「正常检查」成为关系。** HF-I-B 里由外部给出的 `l_pre` 现在可以由 `HFCheck.PreFrom` 推出；原来的前提 `PreOk` 成为定理（`pre_from_ok`），往返的非空性不再需要它。接入检查的往返是 `HFTrip.CheckedDirect` 与 `HFTrip.CheckedRelay`：检查针对源服务器实际收到的请求，最终回答使用同一个检查结果。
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

`HFTrip` 把检查接到完整往返。`CheckedDirect` 与 `CheckedRelay` 各带两个显式参数：源服务器实际收到的请求，以及检查对它得出的状态 `n`；回答由以 `n` 为 `l_pre` 的 `Exchange` 产生。它们都是一般关系 `Direct`、`Relay` 的特例（`checked_direct`、`checked_relay`），后者的定理因此全部适用。

| 定理 | 内容 |
| --- | --- |
| `checked_direct_decided`、`checked_relay_decided` | 检查已经决定的请求，客户端看到的就是某个检查的状态；经变换代理时 200 可以变成 203 |
| `checked_direct_nonempty`、`checked_relay_nonempty` | 这样的往返存在，前提见第 5 节 |
| `toy_answers`、`toy_through_proxy` | 前提可以满足：一个具体应用回答任何客户端请求；一条 GET 经具体的代理完成往返 |

## 3. 代理转发（HF32–HF34）

**请求（`FwdReq`）。**

| 义务 | 内容 |
| --- | --- |
| 目标 | 发给另一个代理时原样；发给源服务器时只留 path 与 query，空路径写成 `/`，OPTIONS 写成 `*` |
| Host | 目标带 authority 时由它重写，否则不变 |
| Connection | 移除它点名的字段，再移除或替换它自己；已知只管一跳的字段 SHOULD 移除，不论是否被点名。同名字段若再次出现，值必须是代理自己的配置 `px_gen` 给出的，并由代理自己的 Connection 点名（`Own`） |
| 其他字段 | 值与顺序不变，除非代理配置为屏蔽它；Authorization 不得修改 |
| Via | 旧成员之后加上自己；可以去掉注释、用假名、合并协议相同的相邻成员，但记录过的协议都还在（`via_protocols`） |
| Max-Forwards | TRACE、OPTIONS：0 不转发；否则减一，且不超过代理支持的最大值。没有这个字段时不生成 |
| 循环 | 不把 Via 里已有自己名字的请求再发给自己（`no_second_pass`） |

转发后的每个字段都有来源（`Source`、`fwd_sources`）：

| 来源 | 含义 |
| --- | --- |
| 收到的端到端字段 | 值不变，且收到的 Connection 没有点名它 |
| 代理自己的字段 | 值由代理配置给出，与收到的值无关。被点名的字段只能以这种方式再次出现（`named_is_own`、`named_is_own_resp`） |
| 协议要求重算的字段 | Connection、Host、Via、Max-Forwards、Content-Length |
| 配置为屏蔽或改写的字段 | `px_blocks` |

不管经过多少个代理，带 Max-Forwards 的 TRACE 与 OPTIONS 最多转发那么多次（`hops_bounded`）。HF-I-A 要求转发时保留条件字段与 Range（`FwdKeeps`），由 `FwdReq` 推出（`fwd_keeps_conditions`）。

**响应（`FwdResp`、`FwdAll`）。** 状态不变，只有变换代理可以把 200 改成 203。Allow、WWW-Authenticate、Authentication-Info 不得修改。标了 `no-transform` 的正文不变（`no_transform_kept`）。HEAD 与 304 的 Content-Length 或者原样转发，或者去掉。1xx 全部转发（`interim_all_forwarded`），两种例外是 HTTP/1.0 客户端，以及代理自己要求的 100。后一种由两条实际的请求决定：转发出去的请求期待 100，而收到的没有（`proxy_asked`）。这样的 Expect 只能来自代理的配置（`asked_own`）；不改写也不生成 Expect 的代理没有这个例外（`never_asked`），参考算法就是这样。

参考算法遇到不能转发的消息会停下：请求由代理自己回答，响应换成 502。例如 `Connection: host` 会使转发后的请求没有 Host。

## 4. 客户端（HF35–HF38）

**接收（HF35）。** `Writes` 把所选的响应写成 HTTP/1.1，`Sees` 是任何客户端 profile 的读取。读法只有一种（`sees_unique`）。临时响应不影响最终响应；不认识的状态码按类别处理（`direct_class`）。

**206 与范围请求。**

| 义务 | 定理 |
| --- | --- |
| 从 Content-Type 与每部分自己的 Content-Range 判断收到哪些范围，不依赖请求了什么 | `Holds206`、`gen206_read` |
| 每个字节的位置与表示一致 | `pieces_true` |
| 边界串不出现在任何部分里时，multipart 正文只有一种分法 | `multi_unique`、`gen206_apart` |
| 不能处理 multipart 就不要多个范围；升序；不要合起来比单个范围更费的多个范围（严格更费才禁止；`plan` 在相等时也选单个范围，是更保守的策略） | `RangeAsk`、`range_ask_ok` |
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
| 显示给用户：一般应当显示；自动继续时可以推迟，这是客户端策略 `defer` | `ReactOk`、`user_learns` |
| 推迟的说明不会丢：恢复最终以错误告终时，用户看到最后那个错误的说明 | `Episode`、`episode_shown`；不推迟的客户端每一个都显示（`episode_all_shown`） |
| 417 之后去掉期待并重发，是 SHOULD，不只是允许 | `ReactOk` 的第二条、`retry_417`、`episode_417` |
| 可以再次发送：401、403、407、408、411、413、417、421 | `Recovers`；方法、目标与正文都不变（`recovers_same_ask`） |
| 403 之后不自动用同样的凭据重发 | `forbidden_not_again` |
| 401、403、407、411、413 之后重发，第一次没有被执行 | `recovers_not_applied` |

## 5. 经一个代理的往返（HF39）

`Relay` 由四条消息组成：客户端发送、代理转发请求、源服务器回答、代理转发响应。每条消息由任意 profile 的接收方读取，1xx 随最终响应一起转发。

| 定理 | 内容 |
| --- | --- |
| `relay_asks`、`relay_safe` | 源服务器被要求做的事就是客户端要求的；安全请求经过代理仍然安全 |
| `relay_sees` | 客户端看到源服务器的最终响应：状态、正文，以及所有端到端字段 |
| `relay_interim`、`relay_interim_all` | HTTP/1.1 客户端按顺序看到源服务器发出的每个 1xx 状态码；只有代理自己要求过 100 时，才可能少 100。HTTP/1.0 客户端只收到最终响应 |
| `relay_complete` | 存在可转发的请求和适当的源服务器回答时，代理与客户端可以用这个回答完成该次往返，各方遵守全部 SHOULD |

`relay_complete` 对源服务器的每一个适当的回答都成立。「适当」指：字段能合法写成 HTTP/1.1，不是 426，没有在 Connection 里点名 Allow、WWW-Authenticate、Proxy-Authenticate。

**存在性前提。** `checked_direct_nonempty` 与 `checked_relay_nonempty` 不再假设存在适当的回答，它由应用自身数据的合法性推出（`exchange_wire`）：条件、范围与检查的处理都保持「可以发送」（`exec_wire`）。剩下的前提不能从协议规则推出：

| 前提 | 为什么保留 |
| --- | --- |
| `AppOk` | 应用对每个请求都有动作可做，例如 PUT 能保存，或者有理由拒绝 |
| `AppWire` | 当前表示的字段、允许的方法、OPTIONS 的附加字段在写成字段行时合法。允许的方法不能为空：空的 Allow 合法，但已有的写出函数不生成它 |
| 副作用关系是全的 | 写日志等动作不会使服务器卡住 |
| `PxFields` | 代理的名字与时钟能写成合法字段，对具体代理可以计算验证 |
| `relay_req` 对收到的请求有结果 | 代理可以合法地拒绝转发，例如 Max-Forwards 为 0 |
| 客户端经代理发送（`c_direct` 为假） | 只影响能否带没有定义含义的正文 |

这里说的是一次往返，不是 HTTP/1.1 传输的一般结论；连接复用与流式传输归 HF-III。

## 6. 解释决定与旧定义的修正

以下解释经评审裁定（2026-12-24）：

| 编号 | 问题 | 裁定后的表达 |
| --- | --- | --- |
| HF-Q17 | SHOULD 显示错误正文，与允许自动恢复是否冲突 | 一般义务是显示。自动继续时推迟显示是一种具体策略（参数 `defer`），不是 RFC 给出的例外；恢复最终失败时仍须显示。401 重复同一个质询、且已尝试过认证时，不能推迟（§15.5.2） |
| HF-Q18 | GET 的目标没有表示时，条件是否还要求值 | 两个命题分开：已决定回答 404 时，前置条件不能把它改成 412（`decided_ignores_conditions`）；目标没有当前表示时，404 是允许的回答之一（`check_effect`），这不表示它是唯一的回答 |
| HF-Q19 | Connection 点名了不得修改或必须重写的字段怎么办 | 移除优先。之后以同名出现的字段必须是代理自己生成的（第 3 节的来源表）。Max-Forwards 去掉收到的，仍发送更新后的。Host 被点名时不能转发 |
| HF-Q20 | §7.6 的「防止无限循环」用什么机制 | 用 Via 识别自己，是一种具体机制，不是唯一的一种。它成立的条件见条目 84；其他机制需要写成外部契约 |
| HF-Q21 | 多个范围何时「本质上更低效」 | 各部分的字节数加上每部分的固定开销，严格多于覆盖它们的单个范围。固定开销是模型参数，只覆盖按字节计成本这一种解释，不计时间与服务器的工作 |
| HF-Q22 | 任何边界串都会在数据中出现时怎么办 | 忽略 Range，发送完整的 200。是否存在合用的边界串在数学上可判定（`boundary_dec` 枚举 70 个字符以内的全部串），这只用于证明，不是可用的实现 |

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
| 207 | 10.1.1 | 覆盖：417 之后 SHOULD 去掉期待并重发 | `ReactOk`、`retry_417`、`episode_417` | — |
| 231、242 | 10.2.1、11.6.1 | 覆盖：没有被 Connection 点名时不变；被点名时移除，再出现的只能是代理自己的 | `fr_untouched`、`named_is_own_resp` | — |
| 232 | 10.2.2 | 覆盖 | `redirect_to`、`redirect_fragment` | — |
| 263、283 | 13.1.1、13.1.4 | 覆盖：允许，不改变其他要求 | `may_prefer_412` | — |
| 266 | 13.1.2 | 覆盖 | `Revalidates` | — |
| 285、288、289 | 13.1.5 | 覆盖；日期是否为强验证器是客户端知道的事实 | `IfRangeOk` | — |
| 293 | 13.2.1 | 覆盖：检查针对实际收到的请求，并接入完整往返 | `Check`、`PreFrom`、`CheckedDirect`、`CheckedRelay` | — |
| 305、307 | 14.2 | 覆盖 | `RangeAsk` | — |
| 310、311 | 14.3 | 覆盖 | `RangeAsk`、`Learns` | — |
| 312 | 14.3 | 覆盖：允许，不约束 | `Origin.accept_ranges` | — |
| 313 | 14.3 | 未覆盖：在 trailer 中发送 | — | HF-III（trailer 的生成） |
| 314、318 | 14.4 | 覆盖：不认识的单位与无效的 Content-Range 没有位置，不能合并 | `placed`、`Kept` | — |
| 315 | 14.4 | 覆盖：转发与单位无关 | `fr_fields` | — |
| 317 | 14.4 | 覆盖：完整长度已知时 SHOULD 写明 | `Gen206` | HF-III（长度未知的流式响应） |
| 326 | 15.2 | 覆盖：例外由代理实际发出的请求决定 | `FwdAll`、`proxy_asked`、`relay_interim` | — |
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
| 371、374、393 | 15.5、15.5.2、15.6 | 覆盖：显示是一般义务；推迟只按 HF-Q17 的策略，且最终失败时仍显示；屏幕上的样子在模型之外 | `ReactOk`、`Episode` | — |
| 373、375、376、382、383、385、389 | 15.5 | 覆盖 | `Recovers` | — |

### 转发涉及的 §7.6、§7.7 条目

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 84 | 有条件覆盖（HF-Q20）：代理能认出自己的名字与全部别名（`px_self`）；Via 中的身份保持可识别；途中没有步骤抹去这些记录 | `LoopOk`、`no_second_pass` | 其他机制：HF-II，作为外部契约 |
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
- 代理不转发 trailer（§6.5.1 允许丢弃），不转发 Upgrade，因此没有经代理的协议切换；426 也不在 `relay_complete` 之内。
- multipart/byteranges 只覆盖一种规范写法，所证明的唯一分法不能推广到全部合法写法（条目 335）。
- 代理自己生成的字段取什么值是配置，不受约束，例如它给下一个代理的凭据、它自己的质询。
- Location 不是合法的 URI-reference 时，§10.2.2 允许接收方尝试恢复；这里不定义恢复后的目标。
- 重定向只考虑 http 与 https。`Referer`、Cookie 等由用户代理生成的字段，其值是参数。

## 8. 评审整改（HF-F21–F27）

| 编号 | 要求 | 整改 |
| --- | --- | --- |
| HF-F21 | 前置检查接入完整往返 | 第 2 节：`CheckedDirect`、`CheckedRelay` 及非空性。`Direct`、`Relay` 保留为一般关系，经过的消息成为显式参数（`DirectVia`、`RelayVia`） |
| HF-F22 | 重新生成字段的来源 | 第 3 节：代理增加配置 `px_gen`；`HopOk` 区分收到的与自己的；`fwd_sources`、`named_is_own` |
| HF-F23 | `asked` 对应实际转发的请求 | 自由参数删除，改为由两条请求算出的 `proxy_asked`；`relay_interim` 从个数加强到逐个状态码 |
| HF-F24 | 417 的重试义务；显示与自动恢复 | `ReactOk` 增加 SHOULD 义务；`Episode` 把每次反应与实际发出的下一个请求连起来 |
| HF-F25 | 范围成本与边界串 | `wasteful` 改为严格比较；解释写入 HF-Q21、HF-Q22 与已知限制 |
| HF-F26 | `relay_nonempty` 的表述与存在性前提 | 改为 `relay_complete`，表述见第 5 节；适当回答的存在性改由 `AppWire` 推出；剩余前提逐条列出 |
| HF-F27 | 覆盖表 | 第 7 节已逐条更新：84、207、231、242、293、326、371、374、393；335 归 HF-II，214 归 HF-III |

## 9. 独立性

导入闭包仍在 RFC 层内。白名单增加 `LastHop`、`SenderRules`、`Sender`、`Client206`，它们的闭包都不含安全概念、TD、实现模型或 Profile（`scripts/hf-imports.py`）。
