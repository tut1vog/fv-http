# HTTP 协议形式化 HF-I-B（HF11–HF20）：请求方法与响应状态码

HF-I-B 处理 RFC 9110 §9（请求方法）与 §15（状态码），并把它们接到 [HF-I-A](hf-i-a-v1.md) 的规范关系上。HF-I-A 中的 `x_pre`、`x_base` 原来是自由参数，现在由方法语义约束。

Rocq 文件是新增的 `theories/HFStatus.v`、`theories/HFMethod.v`、`theories/HFExchange.v`，共 100 条结论（含 HF-I-C 对 `HFMethod.v` 的扩展），全部闭合、不含公理（`scripts/check-hf.sh`）。RFC 原文来源与 HF-I-A 相同。

## 0. 结论

1. **方法语义是关系。** `HFMethod.MethodSem lv A s q s' r` 表示：应用为 `A`、状态为 `s` 时，RFC 允许服务器以 `r` 回答 `q`，并处于状态 `s'`。状态类型是抽象的，资源做什么由应用决定。
2. **请求的效果与实际副作用分开。** Safe 与 Idempotent 只约束「请求所要求的变化」`Asked`，不约束日志等副作用，也不要求响应相同（`safe_may_log`、`idempotent_answers_differ`）。
3. **标准方法的分类表是准确的。** 表中的方法在任何应用上都有相应性质（`standard_safe`、`standard_idempotent`）；表外的方法在一个具体应用上没有（`unsafe_exact`、`not_idempotent_exact`）。
4. **每个标准错误状态都有适用情形与响应义务**（`situation_of`、`Holds`、`ErrorOk`）。
5. **HF-I-A 的良构条件成为推论。** 由应用、状态与请求构造的上下文 `method_ctx` 自动良构（`method_ctx_wf`），前提见第 6 节。
6. **所有最终响应都正确分帧**（`exchange_framed`），不论方法是否执行。
7. **HF-I-A 允许的结果都能实现**（`processing_realized`）；在第 6 节的前提下，总有遵守全部 SHOULD 的回答（`exchange_nonempty`）。
8. **条件保护状态。** If-Match 不成立时，方法对资源没有影响，只剩副作用（`if_match_protects`）；If-None-Match 对应 `if_none_match_protects`。

与 HF-I-A 一样，这些关系对 RFC 文字的忠实性不是定理，依据是第 7 节的追溯与评审。

## 1. HF11：盘点与复用

| 已有内容 | 位置 | HF-I-B 的用法 |
| --- | --- | --- |
| 不安全方法的判定 | `Cache.unsafe` | `is_safe` 是它的否定，不另立一份 |
| GET、HEAD 的可缓存判定 | `Conditional.get_or_head`、`Cache.may_store` | `stored_method_cacheable`：已有缓存只存 HF 判为可缓存的方法 |
| 启发式可缓存的状态码 | `Cache.heur_status` | `heur_standard` |
| 隧道与无正文响应 | `Response.tunnel`、`RSer.bodiless`、`RSer.no_cl` | 直接用于 `Framed` 与 `mode_after` |
| 服务器写出的 HTTP/1.1 响应 | `Server.server_ok`、`Server.one_ok` | `one_ok_framed`、`one_ok_interim`、`server_ok_replies`：都满足 HF 的要求 |
| 状态码要求的字段 | `Server.required_fields` | 只要求字段出现；HF 还要求至少一个 challenge、Allow 列出正确的方法（`error_required`） |
| CONNECT 的端口检查 | `Spec.port_ok` | `A_connect` 的前提 |
| 部分 PUT、TRACE 与 OPTIONS 的 Max-Forwards | `Origin.request_content_range`、`Proxy.v` | 由 [HF-I-C](hf-i-c-v1.md) 接入 |

## 2. HF12：方法分类

`Asked A s q s1` 是请求所要求的变化：

| 方法 | 要求的变化 | Safe | Idempotent | Cacheable |
| --- | --- | --- | --- | --- |
| GET、HEAD | 无 | 是 | 是 | 是 |
| OPTIONS、TRACE | 无 | 是 | 是 | 否 |
| PUT | 目标资源变为正文定义的状态 | 否 | 是 | 否 |
| DELETE | 目标资源不再有表示 | 否 | 是 | 否 |
| POST | 由资源自己定义（`a_act`） | 否 | 否 | 是（有显式新鲜度等条件，见 RFC 9111） |
| CONNECT | 由服务器定义 | 否 | 否 | 否 |

- `Safe`：所要求的变化不改变任何资源的表示。
- `Idempotent`：再次提出同一请求，不再改变资源。`idempotent_repeat` 由此推出重复任意次与一次的效果相同。
- 扩展方法的性质来自其注册（`classify`、`RegOk`、`classify_sound`）；未知方法不假定任何性质。

安全方法的回答不论状态码如何，本身都不改变资源（`safe_effect`）。副作用 `a_side` 由应用声明，协议不约束它。

## 3. HF13–HF15：各方法的回答

`Answers` 对每种回答方式有一条规则。

| 方法 | 允许的成功 | 主要定理 |
| --- | --- | --- |
| GET | 200，正文是当前表示的数据，验证器属于该表示；数据为空时可用 204；203 只限转换代理 | `get_200` |
| HEAD | 由对应 GET 的响应得到：状态相同、没有正文，Content-Length 若有则等于 GET 正文长度；状态码要求的字段保留，其余字段 SHOULD 相同 | `head_like_get` |
| PUT | 目标原来没有表示时只能是 201，否则是 200 或 204；只有数据原样保存时才能带验证器 | `put_success` |
| DELETE | 成功后目标没有表示；SHOULD 为 200 或 204 | `delete_success` |
| POST、扩展方法 | 一般 2xx，或 201（须有新建的资源，由 Location 或目标指明）；创建了资源时 POST SHOULD 答 201 并带 Location；POST 可答 303 | `post_exceptions` |
| OPTIONS | 2xx；目标不是 `*` 时 SHOULD 带正确的 Allow | 规则 `A_options` |
| TRACE | 2xx；SHOULD 为 200，正文是请求的映像 | 规则 `A_trace` |
| CONNECT | 2xx，端口必须有效；没有正文、Content-Length 与 Transfer-Encoding | `connect_success` |

**执行进度（HF-F09）。** `progress` 区分尚未开始、进行中、已完成。202 只表示「已接受、未完成」（`accepted_not_completed`）：服务器可能还没有开始，也可能已经改变了一部分资源（`accepted_may_have_begun`）；进行中可能留下什么状态由应用的 `a_partial` 给出。

**处理阶段（HF-F08）。** `stage` 区分「方法分派之前」与「已分派」。405、501 的 SHOULD 只约束已分派的请求；在此之前，服务器可以因独立的原因（应用的 `a_early`）以其他重定向或错误结束，此时资源不变。未实现或不允许的方法不会成功；SHOULD 级的回答是 501、405，或这样的早期回答（`refused`）。

**要求与实际执行（HF-F11）。** `Asked` 是客户端要求的变化，PUT 用 `a_defined`（部分 PUT 用 `patched`，见 HF-I-C）；`Done` 是应用实际做的，PUT 用 `a_put`，允许合法的转换。

| 情形 | 结论 | 定理 |
| --- | --- | --- |
| PUT、DELETE 成功且不是 202 | 动作已按应用的方式完成 | `success_done` |
| 原样保存 | 实际变化就是所要求的变化 | `done_as_asked` |
| 有转换 | 两者差一个转换，且只改变目标资源 | `done_up_to` |
| DELETE；或转换稳定（`Stable`）的 PUT | 重复执行后资源不再变化 | `done_idempotent` |
| 转换不稳定的 PUT | 要求仍是幂等的，实际执行不是 | `unstable_put` |

这些结论只谈资源，不要求副作用幂等。

**通用服务器（HF-F12）。** 应用用 `a_general` 声明自己是否为通用服务器；通用服务器必须实现 GET 与 HEAD（`ServerOk`、`general_knows_get`），专用服务器不受此约束。

**模式切换接口。** `mode_after` 给出最终响应之后连接的模式：继续 HTTP、隧道、或切换到 101 列出的协议。它与 HS 使用同一个判定 `Response.tunnel`（`mode_after_http`）。HF 只定义模式，何时可以安全地切换由 HS 研究。

## 4. HF16–HF19：状态码

**总体（HF16）。** 五类状态码由首位数字决定。接收方把不认识的状态码当作该类的 x00（`interpret`）；不论它认识哪些状态码，类别都不变（`interpret_class`），临时响应与最终响应的区分也不变（`interpret_interim`）。100–599 以外的值按 5xx 处理。

**1xx、2xx（HF17）。** `Framed` 汇总由状态与方法决定的正文与长度约束。`InterimOk` 要求请求版本至少是 1.1；101 只能选择客户端提出的协议。`Replies` 是「若干临时响应，再加一个最终响应」。

**3xx（HF18）。** 服务器一侧是 `RedirectOk`：Location 至多一个，且必须是合法的 URI-reference（`uri_reference`，RFC 3986 §4.1）；303 必须有，301、302、307、308 SHOULD 有。客户端一侧是 `Follows`：303 改为 GET 或 HEAD；301、302 只允许把 POST 改为 GET；其余保持方法不变。定理有 `follow_keeps_method`、`follow_changes_post`；重定向不会把安全请求变成不安全请求（`follow_safe`）。

**4xx、5xx（HF19）。** 适用情形有两种来源：

| 来源 | 状态码 |
| --- | --- |
| 可由请求、应用状态或服务器角色判定（全部或部分） | 400（CONNECT 端口无效）、404（目标没有表示，也可用来隐藏 403）、405、407（只限代理）、411（请求没有 Content-Length）、416（请求有 Range）、417（请求有 Expect）、421（代理不得产生）、501、502 与 504（只限网关或代理） |
| 由应用或服务器的限制决定（`a_sit`） | 401、403、406、408、409、410、412、413、414、415、422、426、500、503、505 |

**4xx 与资源状态（HF-F07）。** 不从 4xx 这一类推出资源不变，分四种情况：

| 情况 | 结论 | 定理 |
| --- | --- | --- |
| 条件失败，禁止执行方法 | 所要求的变化没有发生 | `if_match_protects`、`if_none_match_protects` |
| 状态码的定义表明请求未被执行或被拒绝：401、403、405、407、411–416、426、501、505（`not_applied`） | 没有发生 | `not_applied_same`、`exchange_not_applied` |
| 其他 4xx | 由应用决定，可能留下部分变化，但动作没有完成 | `error_may_leave_traces`（409 的见证） |
| 其他 5xx | 可能未开始、部分完成或已完成 | 规则 `A_error` |

安全方法在任何状态码下都不改变资源（`safe_effect`）。

`not_applied_same` 依赖模型对执行阶段的解释：RFC 对这些状态码说的是拒绝处理请求，没有规定底层应用事务的原子性。

字段义务：401、407 至少一个 challenge；405 的 Allow 恰好列出当前支持的方法；426 有 Upgrade；临时的 413 SHOULD 有 Retry-After；除 HEAD 外 SHOULD 有说明正文。402、418 与未定义的状态码只表达其类别（`unknown_error_situation`）。

### 解释决定

以下是研究者的解释，不是唯一读法。

| 编号 | 问题 | 选择 |
| --- | --- | --- |
| HF-Q8 | 4xx 是否表示方法没有执行 | 不作一般规则。按上表分情况处理；`not_applied` 收录哪些状态码是研究者对各状态码定义的解读 |
| HF-Q9 | 未实现的方法 SHOULD 答 501，此时能否先答 401、503 等 | 501、405 的 SHOULD 只适用于已进入方法分派的请求；分派之前的独立错误仍可表达 |
| HF-Q10 | 303 是否必须带 Location | RFC 没有用 MUST，但 303 的定义依赖 Location，按必须处理；值须是合法的 URI-reference |
| HF-Q11 | HEAD 的响应能否省略状态码要求的字段（如 401 的 WWW-Authenticate） | 不能。状态码要求的字段集中在 `required_table`，HEAD 保留的字段由它导出；以后增加一行，错误响应与 HEAD 自动受约束（`effect_required`、`exchange_required`） |
| HF-Q12 | PUT 成功能否使用 200、201、204 以外的 2xx | 完成的 PUT 只能是 201（新建）或 200、204（替换）；202 表示已接受、未完成 |

这五项已由评审裁定，上表是裁定后的读法。

## 5. HF20：接入 HF-I-A

`method_ctx` 构造源服务器的上下文：

- `x_base` 是去掉条件字段与 Range 后的请求（`bare`）在方法语义下的回答；
- `x_data`、`x_rep` 取自目标资源的当前表示；
- `x_pre` 仍由环境参数 `l_pre` 给出；当它表示早期的重定向或错误时，必须是某个允许的回答的状态（`PreOk`）。检查本身由 HF-I-D 写成关系 `HFCheck.Check`，`PreOk` 由它推出（条目 293）。

`Exchange lv s q s' r` 是合并后的关系，同时给出响应与之后的状态：

| 情形 | 状态变化 |
| --- | --- |
| 执行方法 | `MethodSem` |
| 304、412，或「变更已完成」的 2xx | 只有副作用 |
| 206、416 | 只有副作用 |
| 拒绝无效的 Range | 只有副作用 |

HF-I-A 中的抽象结果 `OReject` 在此细化为 `RejectOk`：它是一个 4xx，且情形成立；无效的字段值属于客户端错误，所以 400 总适用；416 不适用。

早期的重定向或错误优先于条件（`early_exchange`）。

**分帧（HF-F10）。** 任何路径给出的最终响应都满足由原请求的方法与状态码决定的分帧约束：

```
Theorem exchange_framed : forall lv s q s' r,
  Exchange lv s q s' r -> Framed (req_method q) r.
```

原来 `Processing` 的 304、412、2xx 例外、206、416 没有这一约束，例如允许 HEAD 的 412 带正文；现在各构造子都要求 `Framed`。逐项核对如下，`processing_realized` 的陈述不变，仍然成立。

| 状态 | 约束 |
| --- | --- |
| 204 | 没有正文、Content-Length 与 Transfer-Encoding |
| 205 | 没有正文 |
| 304 | 没有正文；Content-Length 若有，按 `Length304` |
| 412、416 | 按方法分帧；SHOULD 有说明正文，HEAD 除外（`Explained`） |
| 条件失败但变更已完成的 2xx | 按方法与状态分帧；不能是 206 |

HEAD，以及 204、205、304，都没有正文（`exchange_no_content`）。

## 6. 前提

| 定理 | 前提 |
| --- | --- |
| `effect_nonempty` | `AppOk`：通用服务器实现 GET 与 HEAD；DELETE、POST 与扩展方法总能执行，PUT 能以符合目标约束的方式执行，或者有理由答 409、415（HF-I-C 放宽）；新建资源可由某个合法的 Location 指明；允许的方法名是合法的列表元素 |
| `method_ctx_wf` | `AppOk` 与 `PreOk` |
| `processing_realized` | 副作用关系是全的（总有一个后继状态） |
| `exchange_nonempty` | 以上全部 |
| `if_match_protects`、`if_none_match_protects` | 请求已准入；后者还要求没有 If-Match、If-Unmodified-Since，且方法不是 GET、HEAD |

`x_base` 只含至多一个 Content-Type 的响应。

## 7. RFC 追溯

编号同 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9110 的条目。「部分」与「未覆盖」的条目都是待完成的工作，最后一列写明由哪一轮负责。界面显示、自然语言理解这类要求可以依赖外部环境，但其中的协议行为仍要尽量形式化。

| 条目 | § | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- | --- |
| 118 | 7.8 | 未覆盖：新协议能否承载请求语义 | — | HF-III |
| 135 | 8.6 | 覆盖 | `HeadOf`、`head_like_get` | — |
| 137、138、192 | 8.6、9.3.6 | 覆盖 | `Framed`、`connect_success` | — |
| 156 | 9.1 | 覆盖 | `ServerOk`、`general_knows_get` | — |
| 157–159 | 9.1 | 覆盖 | `a_implemented`、`RefusalCode`、`refused` | — |
| 160、162–164 | 9.2.1、9.2.2 | 覆盖（HF-I-C） | `MayPerform`、`MayRetry`、`History` | — |
| 161 | 9.2.1 | 覆盖（HF-I-C）；副作用是否有害由应用负责 | `safe_effect`、`OwnerOk` | — |
| 165、166、171、172、185、186 | 9.3.1、9.3.2、9.3.5 | 覆盖（HF-I-C） | `ContentOk`、`content_no_meaning` | — |
| 167、173 | 9.3.1、9.3.2 | 分类已覆盖，使用条件见 `Cache.v` | `standard_props` | — |
| 168–170 | 9.3.2 | 覆盖 | `HeadOf` | — |
| 174、175 | 9.3.3 | 覆盖（201 正文的内容见 HF-I-D） | `A_act`、`A_see_other`、`Tells` | — |
| 176、177、181 | 9.3.4 | 覆盖 | `A_put`、`put_success` | — |
| 178–180 | 9.3.4 | 覆盖（HF-I-C） | `PutFits`、`put_fits` | — |
| 182、183 | 9.3.4 | 覆盖（HF-I-C） | `put_only_target`、`MovedOk` | — |
| 184 | 9.3.5 | 覆盖 | `A_delete`、`A_accepted` | — |
| 188 | 9.3.6 | 覆盖 | `A_connect`、`connect_success` | — |
| 187、189–191、193 | 9.3.6 | 未覆盖：客户端、隧道关闭与端口策略（部分已有其他模块） | — | HF-III |
| 194 | 9.3.7 | 覆盖（HF-I-C） | `A_options`、`options_shows` | — |
| 195–197 | 9.3.7 | 覆盖（HF-I-C） | `MaxForwardsOk`、`Proxy.mf_not_generated`、`OptionsOk` | — |
| 198、200 | 9.3.8 | 覆盖，映像由应用给出 | `a_reflect`、`A_trace` | — |
| 199、201 | 9.3.8 | 覆盖（HF-I-C） | `TraceOk`、`client_trace` | — |
| 202 | 10.1.1 | 覆盖 | `Holds`（417） | — |
| 230 | 10.2.1 | 覆盖 | `ErrorFields` | — |
| 231、242 | 10.2.1、11.6.1 | 覆盖（HF-I-D） | `fr_untouched` | — |
| 232 | 10.2.2 | 覆盖（HF-I-D） | `Follows`、`redirect_to` | — |
| 240、244、372、378、381、391 | 11、15.5 | 覆盖 | `ErrorFields` | — |
| 321、322 | 15 | 覆盖 | `interpret`、`recv_class` | — |
| 323、327 | 15.2 | 覆盖 | `InterimOk` | — |
| 324、325 | 15.2 | 读取一侧已有（`Response.Exchange`） | `interpret_interim` | — |
| 326 | 15.2 | 覆盖（HF-I-D） | `FwdAll` | — |
| 328 | 15.3.1 | 覆盖 | `A_get` | — |
| 329 | 15.3.6 | 覆盖 | `Framed` | — |
| 349、353、357、358、360、361、365、367、369 | 15.4 | 覆盖 | `Follows`、`MethodFollows` | — |
| 350 | 15.4 | 覆盖（HF-I-D） | `Follows`、`Redirects` | — |
| 351、355 | 15.4 | 覆盖（HF-I-D） | `Intervenes`、`MayChoose` | — |
| 352、354、356、359、366、368 | 15.4 | 覆盖 | `RedirectOk`、`OneLocation`（值必须是合法的 URI-reference） | — |
| 370、379、384、392、395 | 15.5、15.6 | 覆盖（HF-I-D）；说明的格式由外部给出 | `ErrorOk`、`Explains`、`Tells` | — |
| 371、373–376、380、382、383、385、389、393 | 15.5、15.6 | 覆盖（HF-I-D） | `ReactOk`、`Recovers`、`MayChoose` | — |
| 377 | 15.5.4 | 覆盖 | `Holds`（404） | — |
| 386 | 15.5.14 | 未覆盖：终止连接 | — | HF-III |
| 387、394 | 15.5.14、15.6.4 | 覆盖；503 的 Retry-After 是可选的，因此不约束 | `ErrorFields` | — |
| 390 | 15.5.20 | 覆盖 | `Holds`（421） | — |

### 已知限制

- 只构造了源服务器的上下文；缓存与代理的状态变化留给后续轮次。
- 203 只对 GET、HEAD 表达。GET 不能得到 RFC 9110 以外的 2xx（例如 226）。
- 方法对资源的影响用当前表示来比较；不能由表示观察到的变化不计入。
- Expect 的时机（何时发 100）没有建模。
- 响应正文的含义（错误说明、201 的描述）在本轮只检查是否存在；HF-I-D 的 `Explains`、`Tells` 补上了内容。

## 8. 独立性

HF 新增文件的导入闭包在 RFC 层内；白名单增加了 `Server`，它的导入闭包也全部在白名单内。

## 9. 评审整改对照

| 编号 | 要求 | 处理 |
| --- | --- | --- |
| HF-F07 | 去掉「所有 4xx 都保持状态」 | 第 4 节「4xx 与资源状态」；`not_applied_same`、`error_may_leave_traces` |
| HF-F08 | 405、501 的适用阶段 | 第 3 节「处理阶段」；`stage`、`StageOk` |
| HF-F09 | 202 区分已接受、未开始、进行中、已完成 | 第 3 节「执行进度」；`progress`、`accepted_not_completed` |
| HF-F10 | `exchange_framed` | 第 5 节「分帧」 |
| HF-F11 | `Asked` 与实际执行的对应 | 第 3 节「要求与实际执行」 |
| HF-F12 | 通用服务器支持 GET、HEAD；Location 合法；HEAD 继承必需字段 | `ServerOk`、`uri_reference`、`required_table` |
| HF-F13 | 追溯表按最终终止条件维护 | 第 7 节与 HF-I-A 报告第 7 节的「归属」列 |
