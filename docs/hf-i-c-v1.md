# HTTP 协议形式化 HF-I-C（HF21–HF30）：请求生成、方法执行与客户端重试

HF-I-C 补上请求一侧。[HF-I-A](hf-i-a-v1.md) 与 [HF-I-B](hf-i-b-v1.md) 说明服务器可以怎样回答；本轮说明客户端可以发什么、何时可以再发一次，并把 PUT、OPTIONS、TRACE 中原来由应用概括的义务写进协议定义。

Rocq 文件是新增的 `theories/HFTarget.v`、`theories/HFClient.v`、`theories/HFTurn.v`，共 51 条结论；`theories/HFMethod.v` 相应扩展。HF 全部文件<!-- hf-count: HFClient HFConditional HFContext HFExchange HFMethod HFProcessing HFRegress HFStatus HFTarget HFTurn = 270 -->共 270 条，全部闭合、不含公理（`scripts/check-hf.sh`）。

## 0. 结论

1. **请求生成是关系。** `HFClient.ClientReq lv c q` 表示：知道事实 `c` 的客户端可以发送 `q`。报文本身的要求复用已有的 `client_ok`，新增的是依赖方法与外部事实的要求。
2. **GET、HEAD、DELETE 的正文没有含义。** 客户端只有直接连接源服务器、且对方声明支持时才 SHOULD 发送（`client_no_content`）；服务器一侧，成功的回答与正文无关（`content_no_meaning`）。
3. **幂等请求的重试在意图层面无害。** 每次丢失的尝试或者没有改变资源，或者完成了所要求的变化时，再执行一次所要求的变化，与只执行一次相同（`retry_as_asked`）。这是关于 `Asked` 的结论，不包括只执行了一部分的尝试；后者见 `retry_after_partial`，应用实际做的事见 `retried_turn`。POST 没有这一性质（`retry_post_doubles`）。
4. **客户端与代理的重试规则分开。** 代理按方法判断，不自动重试非幂等的方法（`retry_post_proxy`）；这是对 RFC 的保守解释，见 HF-Q13。客户端 SHOULD NOT，除非它知道更多（`retry_post_client`）。
5. **PUT 的约束进入协议定义。** 成功意味着存下的表示符合目标的约束，且不含服务器不认识的字段（`put_fits`）；要改到别处的 PUT 必须得到重定向（`put_moved_redirects`）；部分 PUT 有了单独的语义（`patched_spec`）。
6. **双向合并。** `HFTurn.Turn` 把请求生成、读取与 `Exchange` 连成一次往返。在第 5 节的前提下，客户端可以发送的每个请求都能被读懂，并有遵守全部 SHOULD 的回答（`turn_nonempty`）。

与前两轮一样，这些关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 1. 三类内容分开

| 类别 | 例子 | 位置 |
| --- | --- | --- |
| 协议规则 | 何时可以重试、何时必须重定向 | `ClientReq`、`MayRetry`、`Answers`、`MovedOk` |
| 应用的选择 | 目标的约束、是否支持部分 PUT、哪些字段算敏感 | `app` 的新字段 `a_rules`（记录 `rules`） |
| 外部事实 | 服务器是否声明过支持正文、用户是否已被提示、原请求是否确实没有执行、目标的参数选择什么动作 | `client`、`trigger`、`knowledge`、`purpose` |

客户端、源服务器、中间代理的义务也分开：代理的重试规则由 `role` 区分；代理对 Max-Forwards 的处理沿用 `Proxy.v`。

## 2. 客户端（HF21–HF25）

**请求生成（HF21、HF22）。** `ClientReq` 是五项的合取：

| 项 | 内容 | 级别 |
| --- | --- | --- |
| `client_ok` | 已有的单个请求的要求：Host、TE、Upgrade、Expect、If-Range、TRACE 没有正文等 | MUST |
| `ContentOk` | GET、HEAD、DELETE 带正文的条件 | SHOULD |
| `TraceOk` | TRACE 不含敏感字段 | MUST |
| `OptionsOk` | 带正文的 OPTIONS 有一个合法的 media-type；`client_ok` 只要求字段存在 | MUST |
| `MaxForwardsOk` | Max-Forwards 若有，是一个十进制数 | 语法 |

每个标准方法都有任何客户端都能发送的请求（`client_nonempty`，前提是 Host 不算敏感字段）。

为了不引入安全概念，`client_ok` 及其直接引理从 `Client.v` 移到新文件 `ClientReq.v`，内容不变；`Client.v` 重新导出它，已有的使用者不受影响。

**安全方法（HF23）。** 用户代理提供不安全的动作时，SHOULD 让用户事先知道（`MayPerform`）；屏幕上显示什么在模型之外，是否提示在模型之内。只发送安全请求的自动程序不要求任何变化（`crawl_harmless`）。由目标参数选择的不安全动作必须由资源所有者对安全方法禁用（`OwnerOk`、`owner_disables`）；没有禁用时，GET 仍是安全方法，却会造成删除（`careless_owner`）。

**重试（HF24、HF25）。**

| 谁 | 方法幂等 | 方法不幂等 |
| --- | --- | --- |
| 客户端 | 可以自动重试 | SHOULD NOT，除非知道请求的语义是幂等的，或知道原请求没有执行 |
| 代理 | 可以自动重试 | 不重试（保守解释，见 HF-Q13） |
| 两者 | 自动重试失败后 SHOULD NOT 再自动重试（`no_retry_of_retry`）；用户手动重试不受限制 | 同左 |

重试为什么无害：

| 前提 | 结论 | 定理 |
| --- | --- | --- |
| 标准的幂等方法；每次丢失的尝试或者没有执行，或者完整执行 | 所要求的变化与执行一次相同，次数不限 | `retry_as_asked` |
| DELETE，或整体替换的 PUT；丢失的尝试只执行了一部分，但只触及目标 | 同上 | `retry_after_partial` |
| 任何方法；原请求没有执行，且动作只取决于资源的状态 | 同上 | `retry_unapplied` |
| POST，没有上述知识 | 可能执行两次 | `retry_post_doubles` |

这些结论针对请求所要求的变化。应用实际做了什么见 `retried_turn`（第 4 节）。

## 3. 源服务器（HF22、HF26–HF29）

**PUT（HF26、HF27）。**

| 义务 | 表达 | 定理 |
| --- | --- | --- |
| 存下的表示符合目标的约束，可以靠转换或修改配置做到 | `PutFits` 在存储之后的状态上判断约束，因此两种做法都算 | `put_fits` |
| 做不到时，答错误并说明原因（建议 409、415） | 不能以成功回答 | `put_misfit_refused` |
| 不认识的字段 SHOULD 不保存 | `PutFits` 的第二项 | `put_fits` |
| 转换过的数据不带验证器 | HF-I-B 已有 | `put_success` |
| 部分 PUT：目标支持时，要求只替换 Content-Range 指明的一段 | `PutAsks`、`patched` | `patched_spec`、`patched_inside` |
| 部分 PUT 的成功确实做了这一替换 | 应用契约 `PartialPut` | `partial_put_success`、`partial_put_exact` |
| 目标不支持部分 PUT 时 SHOULD 答 400 | `RefusalCode` | `partial_put_unsupported` |
| 要应用到别的资源时必须答适当的重定向，状态不变 | `MovedOk` | `put_moved_redirects`、`moved_keeps_put` |
| 成功的 PUT 只改变目标；由服务器挑选 URI 的服务应当用 POST | — | `put_only_target` |

**部分 PUT 的边界（HF-F14）。** 表示长度为 `len`，范围从 `a` 到 `z`：

| 位置 | 条件 | 所要求的变化 |
| --- | --- | --- |
| 内部替换 | `z < len` | 总有定义；长度不变 |
| 从末尾追加 | `a = len` | 只在有约定时（`r_extends`） |
| 替换并扩展 | `a < len ≤ z` | 只在有约定时 |
| 起点超出末尾 | `a > len` | 没有定义，会留下空隙 |

Content-Range 若声明完整长度，它必须等于所要求的表示的长度：内部替换时就是当前长度，扩展时是新的长度（`length_ok`）。边界由 `place_boundaries` 逐一检查。

**意图与实际成功（HF-F15）。** `patched_spec` 只说明请求要求什么。应用满足 `PartialPut R` 时，成功才意味着这一替换确实完成：对部分 PUT 存下的内容与 `patched` 只差允许的偏差 `R`，且没有定义所要求的变化时不存储任何内容。`R` 取相等时，成功恰好完成所要求的变化（`partial_put_exact`）；`R` 取 `SameData` 时，允许元数据（如新的 ETag）不同，数据必须准确。没有定义所要求的变化时，这样的应用不会以完成的成功回答（`partial_put_undefined`）。

**适当的重定向（HF-F17）。** `MovedOk` 只接受 301、302、307、308：客户端跟随时重复 PUT，正文不变，目标是服务器所指的资源（`moved_keeps_put`）。303 要求改为读取，跟随它不会重复 PUT（`see_other_no_put`）；300 只表示有多个选择；其他 3xx 客户端可能不认识。这三种都不算适当。

部分 PUT 所要求的变化仍是幂等的（`splice_twice`、`put_asks_again`），所以 `standard_idempotent` 对它也成立。这修正了 HF-I-B 的一处不足：原来带 Content-Range 的 PUT 也被当作整体替换。

HF-I-B 的 `AppOk` 要求每个 PUT 都能执行，这对有约束的目标过强；现在改为能以符合约束的方式执行，或者有理由答 409、415。

**OPTIONS（HF28）。** 目标是 `*` 时针对整个服务器，不要求 Allow。目标是资源时 SHOULD 带正确的 Allow。两种情形都 SHOULD 带上说明可选功能的字段（`r_options`、`options_shows`），并且都不改变资源（`options_no_action`）。

**TRACE（HF29）。** 成功的回答 SHOULD 是 200，正文是请求的映像。`ReflectOk` 对映像有两项要求：知道格式的读者能从中读出去掉敏感字段后的请求（`r_read_image`）；映像不依赖敏感字段。因此空内容或无关内容不满足 `A_trace`，只在敏感字段上不同的两个请求得到相同的正文（`trace_reflects`、`trace_hides`）。`message_http` 是满足要求的一种格式（`message_http_reflects`）。收到的请求无法反射时，服务器可以答 400。

## 4. 双向合并（HF30）

`Turn lv c p s q s' r` 由四步组成：`ClientReq` 允许客户端发送 `q`；`q` 按 `H1Ser.ser` 写出；某个 profile 的服务器把它读成 `q'`；`Exchange` 允许服务器对 `q'` 回答 `r`。

| 定理 | 内容 |
| --- | --- |
| `turn_nonempty` | 客户端可以发送的请求总能完成一次往返，双方遵守全部 SHOULD |
| `turn_framed` | 回答按客户端所发的方法分帧，并带有状态码要求的字段 |
| `turn_safe` | 安全请求只留下副作用 |
| `retried_turn` | DELETE，或转换稳定的 PUT：第一次成功的回答丢失后，客户端与代理都可以自动重试；第二次成功之后，资源与第一次之后相同 |

## 5. 前提与解释决定

| 定理 | 前提 |
| --- | --- |
| `content_no_meaning` | 正文不参与选择目标资源（`ContentFree`）。有私下约定的请求只在 SHOULD 级满足；回答是 202 以外的成功 |
| `turn_nonempty` | `AppOk`；每个读到的请求满足 `PreOk`；副作用关系是全的 |
| `retried_turn` | 副作用不改变资源；服务器不使用「变更看来已完成」的例外（`l_applied`）；两次都是 202 以外的成功 |

以下解释已由评审裁定，表中是裁定后的读法：

| 编号 | 问题 | 选择 |
| --- | --- | --- |
| HF-Q13 | 代理知道某个 POST 实际幂等时，能否自动重试 | 取保守解释，按方法判断，不重试。RFC 对客户端说的是「非幂等的方法」，对代理说的是「非幂等的请求」，因此没有明确禁止代理重试语义上幂等的 POST。这一解释排除的正是这种行为（`proxy_reading_gap`） |
| HF-Q14 | 「不要自动重试失败的自动重试」是否也约束代理 | 是，代理向上游发送时是客户端 |
| HF-Q15 | 重定向 PUT 时「适当的 3xx」是否必须带 Location | 不强制；若带 Location，必须指向那个资源。状态码只能是 301、302、307、308，它们仍 SHOULD 带 Location |
| HF-Q16 | Content-Range 无效或超出当前表示时，部分 PUT 要求什么 | 没有定义所要求的变化，除非有扩展的约定；服务器怎样回答由应用决定 |

## 6. RFC 追溯

编号同 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9110 的条目。

| 条目 | § | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- | --- |
| 160 | 9.2.1 | 覆盖：用户事先知情的义务；具体界面属于外部环境 | `MayPerform` | — |
| 161 | 9.2.1 | 覆盖，依赖外部假设：`OwnerOk` 是应用契约，目标的参数选择什么动作（`purpose`）不能由协议判定 | `OwnerOk`、`owner_disables` | — |
| 162 | 9.2.2 | 覆盖 | `MayRetry`、`retry_post_client` | — |
| 163 | 9.2.2 | 覆盖，按方法的保守解释（HF-Q13） | `MayRetry`、`proxy_history` | — |
| 164 | 9.2.2 | 覆盖 | `History`、`no_retry_of_retry` | — |
| 165、171、185 | 9.3.1、9.3.2、9.3.5 | 覆盖 | `ContentOk`、`client_no_content` | — |
| 166、172、186 | 9.3.1、9.3.2、9.3.5 | 覆盖，含 HEAD | `ContentFree`、`content_no_meaning` | — |
| 178、179 | 9.3.4 | 部分：错误说明是否充分只检查有正文 | `PutFits`、`put_fits`、`put_misfit_refused` | HF-I-D（错误正文） |
| 180 | 9.3.4 | 覆盖 | `PutFits` | — |
| 182 | 9.3.4 | 覆盖：PUT 不能表达由服务器挑选 URI | `put_only_target` | — |
| 183 | 9.3.4 | 覆盖 | `MovedOk`、`put_moved_redirects`、`moved_keeps_put` | — |
| 194 | 9.3.7 | 覆盖 | `ShowsOptions`、`options_shows` | — |
| 195 | 9.3.7 | 覆盖 | `MaxForwardsOk` | — |
| 196 | 9.3.7 | 覆盖，已有定义 | `Proxy.mf_not_generated` | — |
| 197 | 9.3.7 | 覆盖 | `OptionsOk`、`media_type` | — |
| 199、201 | 9.3.8 | 覆盖；哪些数据敏感是外部事实 | `TraceOk`、`client_trace` | — |
| 200 | 9.3.8 | 覆盖 | `ReflectOk`、`trace_hides` | — |
| 316 | 14.4 | 覆盖，已有定义 | `put_kind`、`Origin.content_range_ignored_unless_put` | — |
| 320 | 14.5 | 覆盖 | `RefusalCode`、`partial_put_unsupported` | — |

其余未完成的条目及归属见 HF-I-A 与 HF-I-B 的追溯表。RFC 9112 §9.3.2 关于流水线的重试（条目 105–107、109）归 HF-III。

### 已知限制

- 每次往返之间没有其他用户代理的请求；并发修改不在重试定理之内。
- `Turn` 只覆盖直接连接：请求经过代理转发后的往返没有合并，代理只出现在重试规则与 `Proxy.v` 中。归 HF-I-D。
- 请求按 `H1Ser.ser` 写出，用 Content-Length 定界；chunked 请求与 HTTP/2、HTTP/3 的写法归相应的 RFC 轮次。
- 执行方法之前的检查仍由环境参数 `l_pre` 给出，归 HF-I-D。

## 7. 独立性

HF 新增文件的导入闭包在 RFC 层内；白名单增加了 `ClientReq`。`Client.v` 本身依赖流与组合层，HF 不导入它。

## 8. 评审整改对照

| 编号 | 处理 |
| --- | --- |
| HF-F14 | 第 3 节「部分 PUT 的边界」 |
| HF-F15 | 第 3 节「意图与实际成功」 |
| HF-F16 | HF-Q13；`proxy_reading`、`proxy_reading_gap` |
| HF-F17 | 第 3 节「适当的重定向」 |
| HF-F18 | `content_no_meaning` 现在包括 HEAD |
| HF-F19 | 第 3 节 TRACE；`ReflectOk`、`trace_reflects` |
| HF-F20 | 第 0 节第 3 条、第 6 节 |
