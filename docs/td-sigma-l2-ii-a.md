# TD-L2-II-A：解释方法能否复用（TDL2-11–TDL2-20）

第一份报告（L2-1，CL.0，[`td-sigma-v0.6.md`](td-sigma-v0.6.md)）对一项已有充分理论积累的主张做了逐项解释。本轮把同一套候选理论和报告方法换到三项证据结构不同的已有主张上（L2-2、L2-3、L2-4），检验它能否复用。不读封存材料，不重新计算历史评分，各类的 H1–H5 不变。

登记在 [`evidence/td-sigma/l2-ii-a.json`](../evidence/td-sigma/l2-ii-a.json)，由 `make check-td-sigma` 检查，每份报告与 L2-1 用同一段检查；事实编号只在 `historical-correspondence.json` 的 `l2_traces`（Σ-P1）。新定理在 [`theories/TSL2X.v`](../theories/TSL2X.v)。

**阶段性评价（TDL2-20）：PARTIAL。** 解释方法可以复用：同一报告结构、同一检查、同一套等级在四项主张上都给出了有区别的结果（三项条件解释、一项描述）。理论只部分复用：共同的是 HTTP/1.1 读方语义，各项的写方都是专门的模型，四个见证用三种执行词汇陈述，没有共同的定理形式。按用户的标准，现在得到的更接近一组共享读方语义的形式化案例研究，还不是统一 Profile。

按 TD-L2-R1 的方法（[`td-sigma-l2-r1.md`](td-sigma-l2-r1.md)）重新登记后，三项的机制解释分别是 M3、M0、M2（第 10 节，已按 #600 评审整改 TDL2-F05–F09）。旧的 TD 内部等级保留不改。

| 主张 | 类 | 来源 | D | M | E | G | TD 内部等级（旧） |
|---|---|---|---|---|---|---|---|
| L2-2（CL-009） | HC-04 | SRC-K2021 | `PARTIAL` | `M3`（FIXED_INSTANCE） | `INSUFFICIENT` | `NOT_TESTED` | `CONDITIONAL_EXPLANATION` |
| L2-3（CL-102） | HC-06 | SRC-WATCHFIRE2005 | `PARTIAL` | `M0`（FIXED_INSTANCE） | `INSUFFICIENT` | `NOT_TESTED` | `DESCRIPTION` |
| L2-4（CL-070） | HC-OUT | SRC-CRLF2026 | `PARTIAL` | `M2`（FIXED_INSTANCE） | `PARTIAL` | `NOT_TESTED` | `CONDITIONAL_EXPLANATION` |

下一步：下一步最有价值的数学工作是一个共同陈述：写方意图的请求数与读方读出的请求数之差，在 be_stream、Stream.stream、ngx_rd 三种执行之上统一，先证明三者在 HTTP/1.1 字节上一致。

## 本轮的五个问题

- **RQ-1：第二份和第三份报告能否沿用第一份报告的理论结构？** 报告结构能：三份都按 L2-1 的结构登记，由同一段检查（claim_report）检查。理论结构只部分能：L2-3 沿用 L2-1 的偏差词汇，L2-2、L2-4 各用自己的执行词汇。
- **RQ-2：每解释一个新的历史主张，是否都需要引入专用定义？** 本轮新增定义只有一个载荷（TSL2X.w_get_cl）。但 L2-2、L2-4 依赖的写方模型（H2Stream、NgxNgx.uri_write）当初是为这些现象写的，专用定义早已加入，只是不在本轮。
- **RQ-3：哪些结论可以通过已有定理直接获得？** L2-2 与 L2-4 的主要结论直接是已有定理（TSL2X.h2_progressive 只是并列三个已有计算）；L2-3 需要一个新实例，用的是已有词汇。
- **RQ-4：哪些解释失败源于历史材料不足？** L2-2 的 P4（连接结构）、L2-3 的 P3（没有独立的中间观察）、L2-4 的写方与解码没有 C 证明（实现证据不足）。
- **RQ-5：哪些解释失败确实源于候选 Profile 的表达能力？** L2-3 的后果（响应方向与缓存）和代理写方；L2-2 的 HTTP/2 前端在 D1 执行接口之外，属于接口损失。

## TD-L2 的五个核心问题

- **TD-Q1：本轮产生或实质改善了哪个具体候选理论？** 没有新的候选理论；BodyDev 的解释在 GET 上有了充要实例（TSL2X.get_iff_skip），检查器的报告规则改成对每份报告通用。
- **TD-Q2：本轮对已有历史研究的形式化解释获得了什么新证据？** 三份逐项报告：L2-2、L2-4 的后果是模型内的条件解释，L2-3 只到描述；预先登记的目标中有两项没有覆盖。
- **TD-Q3：相比上一版本，哪些解释结论获得了更强的独立依据？** L2-4 的解码一步有与来源无关的实现依据，是四份报告中独立性最强的一项；其余前提仍同源。
- **TD-Q4：哪些结论仍然只是描述、条件性解释或未经验证的假说？** L2-3 是描述；L2-2、L2-4 是条件解释；四份报告都没有独立解释；共同陈述缺失（REUSE 最后一项）。
- **TD-Q5：本轮新增数学工作解决了哪个实际存在的必要依赖？** L2-3 的已有定理用 POST，主张是 GET：get_iff_skip、get_rfc_all 补上 GET，并定位偏差在代理一侧。

## 任务

| 编号 | 状态 | 位置 |
|---|---|---|
| TDL2-11 | DONE | #597（TDL2-F01–F04） |
| TDL2-12 | DONE | 第 1 节 |
| TDL2-13 | DONE | 第 2 节 |
| TDL2-14 | DONE | 各报告的事实表 |
| TDL2-15 | DONE | 各报告的事实表与五项审查 |
| TDL2-16 | DONE | 第 3–5 节 |
| TDL2-17 | DONE | 第 6 节 |
| TDL2-18 | DONE | 第 7 节 |
| TDL2-19 | DONE | 第 8 节 |
| TDL2-20 | DONE | 开头与第 9 节 |

## 1. 选择规则（TDL2-12）

规则在看任何候选主张的解释结果之前固定，选出的主张按规则登记理由；解释失败也是有效结果。

1. **来源。** 只从已公开、已登记的开发材料中选：EVAL round-6 的推导拆分（`evidence/eval/round-6/splits.json`）中有行的主张，主张与事实取自 `evidence/eval/claims.json`、`evidence/eval/evidence.json`。不读封存评价材料，不重新计算历史评分。
2. **排除。** 已做的 L2-1（CL.0）及与它同一现象的主张。
3. **可审计。** 主张至少有一条机制事实；主张的部分能拆成前提与结果。
4. **证据结构不同。** 选出的主张两两在下列至少一项上与 L2-1 和彼此不同：
   - 机制事实与主张是否同源；
   - 已有定理是固定见证还是一般定理；
   - 现象是否在 D1 之内（请求方向、两跳、HTTP/1.1）；
   - 主张的后果是否在已有定理的结论中（round-6 的 `uncovered` 是否为空）。
5. **按类分散。** 不从同一个 kettle-mapping 类选两项。
6. **不按结果挑。** 不因预期能得到较高的解释等级而选；选择理由只引用以上各条。

## 2. 选出的主张与预先登记的评价目标（TDL2-13）

候选池是 round-6 推导拆分中的十三行，排除 L2-1 所在现象后剩十二行、十项主张。按第 1 节第 4、5 条，选三项，两两在至少两项证据结构上不同，且分属三个类：

| 编号 | EVAL 主张 | 类 | 来源 | 已有定理 | 与 L2-1 和彼此的不同 |
| --- | --- | --- | --- | --- | --- |
| L2-2 | CL-009 | HC-04（HTTP/2 降级） | SRC-K2021 | `H2Trans.ex_cl_verbatim_smuggles`、`H2Stream.ex_progressive_smuggles` | 前端一侧在 D1 之外；同一主张有两条已有定理；机制事实里有一条指名具体实现 |
| L2-3 | CL-102 | HC-06（0.CL） | SRC-WATCHFIRE2005 | `BodyDev.zero_cl_hops_disagree` | 机制事实与结果事实是来源中分开的两条；主张的后果不在已有定理的结论中（`uncovered` 非空） |
| L2-4 | CL-070 | HC-OUT（十类之外） | SRC-CRLF2026 | `NgxNgx.ngx_ngx_uri_var_smuggles` | 机制在一个实现的配置上（nginx 的 `proxy_pass` 含变量）；后端不是偏差而是注入；后果不全在结论中 |

没有选的：同一类已选一项的行（第 5 条）；与 L2-1 同源且同为 D1 内固定见证、结构相同的行（第 4 条）；没有归入类的两行在同一来源上只有一条机制事实，留作后备。

预先登记的评价目标（只写主张要解释的结果，事实编号见 `historical-correspondence.json` 的 `l2_traces`，在 TDL2-14 登记）：

| 编号 | 评价目标 | 不作为目标 |
| --- | --- | --- |
| L2-2 | 降级时不核对 content-length，后端按错误的长度提前结束，剩余数据成为下一个请求的开头 | 能给任意他人的请求加前缀（只作背景） |
| L2-3 | 代理认为 GET 没有内容、服务器按 Content-Length 读，两跳对内容边界的读法不同 | 代理把另一资源的内容当作响应（缓存投毒）：先登记为目标，预期不覆盖，如实报告 |
| L2-4 | 解码后的换行进入转发请求，使上游读出攻击者控制结构的请求 | “完全控制其结构”的一般形式：只评价已有定理的固定输入 |

## 3. L2-2：CL-009（SRC-K2021）

**主张**（量词 `exists`）：讲 HTTP/2 的前端降级时不核对 content-length，后端按不正确的长度提前结束，剩余数据成为另一个请求的开头。选择理由：选择规则第 4 条：前端一侧在 D1 之外；同一主张有两条已有见证；机制事实指名一个实现，并有厂商的追溯。

**解释等级：`CONDITIONAL_EXPLANATION`。** P3 在模型内由 F ∧ C 推出，四项条件做了五项审查并有共同见证；三项条件的依据只是部分的。后果在模型中成立；它需要“核对之前已经转发”，不需要后端偏差。

| 部分 | 内容 | 等级 | 说明 |
|---|---|---|---|
| P1 | 前端降级时不核对 content-length，照原样转发 | `ACCEPTED_PREMISE` | 同源 |
| P2 | 后端只能按 Content-Length 或 Transfer-Encoding 定界 | `ACCEPTED_PREMISE` | RFC 内 |
| P3 | 后端按不正确的长度提前结束，剩余数据成为另一个请求的开头 | `CONDITIONAL_EXPLANATION` | 模型内条件推导成立 |
| P4 | 能给下一个请求（不论由谁发出）加任意前缀 | `NOT_COVERED` | 多个客户端不在模型内 |

事实（TDL2-14、15）：

| 编号 | 作用 | 用法 | 与主张同源 | 内容 | 部分 |
|---|---|---|---|---|---|
| FA2-1 | mechanism | PREMISE | 是 | 讲 HTTP/2 的前端几乎总用 HTTP/2 内置的长度，接收降级请求的后端只能用 Content-Length 或 Transfer-Encoding | P2 |
| FA2-2 | mechanism | PREMISE | 是 | 一个具体前端降级时不核对 content-length | P1 |
| FA2-3 | outcome | TARGET | 是 | 因 content-length 不正确，后端提前结束，剩余数据被当作另一个请求的开头 | P3 |
| FA2-4 | outcome | CONTEXT | 是 | 可以给下一个请求（不论由谁发出）加上任意前缀 | P4 |
| FA2-5 | context | CONTEXT | 是 | 厂商把问题追溯到两个具体组件，并有漏洞编号 | P1 |

FA2-2（由结果推断：POSSIBLE）：来源是黑盒测试，机制是从观察到的去同步推断的；厂商随后把问题追溯到具体组件（FA2-5），这一确认也由同一来源转述，所以仍是同源的条件性机制假设。

建模假设：

| 编号 | 内容 | 状态 | 依据 | 限制 |
|---|---|---|---|---|
| AS2-1 | 前端是逐步转发的 HTTP/2 到 HTTP/1.1 转换器：照抄消息声明的 content-length，内容到达就转发，不截断（H2Stream.front_progressive，cap = false） | `MODEL_ONLY` | `H2Stream.front_progressive`、`H2Stream.serialize_progressive` | 模型按 RFC 9113 §8.1.1 写成，不是按历史组件的代码；来源没有说该组件是逐步转发还是根本不核对，模型只覆盖“核对之前已经转发”这一种 |
| AS2-2 | 后端用 lenient Profile 的连接读方（Stream.stream），按 Content-Length 定界 | `ACCEPTED_FROM_SOURCE` | `Stream.stream` | 后端是 RFC 内的读法，不需要偏差；lenient 包含 strict，结论在两者上都成立的部分没有分开证明 |
| AS2-3 | 消息声明 content-length: 0，内容是一条完整请求（H2Stream.fl_cl0、H2Trans.evil_request） | `SPECIAL_CASE` | `H2Stream.fl_cl0`、`H2Trans.evil_request` | 一个固定消息；来源没有给出具体的长度值 |
| AS2-4 | 一条后端连接，只有这一条转换后的消息 | `CONDITION` | `H2Stream.ex_progressive_smuggles` | 多路复用、多个客户端共享后端连接都不在内 |

数学结论：

| 编号 | 定理 | 本轮新证 | 类型 | 语义 | 内容 |
|---|---|---|---|---|---|
| MC2-1 | `TSL2X.h2_progressive` | 是 | WITNESS | EXECUTION | 前端最终发现消息不合法，但内容已经转发；后端读出两条请求，第二条是攻击者的；把转发的内容截到声明的长度，后端只读出一条 |
| MC2-2 | `H2Stream.at_end_forwards_nothing` | 否 | NECESSARY | RELATION | 等到消息结束再转发的前端，对不合法的消息什么都不转发 |
| MC2-3 | `DowngradeAgree.trans_agree_h2`、`DowngradeAgree.from_data_reads_one` | 否 | NECESSARY | RELATION | 等到结束、按数据重算长度的转换，在严格的 HTTP/1.1 渲染下，每个后端都恰好读出转换后的请求 |

事实对应：

| 部分 | 对应 | 前提事实 | 评价目标 | 结论 | 假设 | 说明 |
|---|---|---|---|---|---|---|
| P1 | `ACCEPTED_PREMISE` | FA2-2、FA2-5 | — | MC2-1 | AS2-1 | 主张的机制，从同源事实接受；模型是一般的逐步转发转换器，不是历史组件 |
| P2 | `ACCEPTED_PREMISE` | FA2-1 | — | — | AS2-2 | RFC 内的后端读法，不需要偏差 |
| P3 | `DERIVED` | FA2-1、FA2-2 | FA2-3 | MC2-1、MC2-2、MC2-3 | AS2-1、AS2-2、AS2-3、AS2-4 | 模型内的条件推导：逐步转发、声明长度不对，后端读出第二条请求；MC2-2、MC2-3 说明等到结束或重算长度就不会，所以机制中“核对之前已经转发”是这一后果在模型中需要的那一步 |
| P4 | `NOT_COVERED` | — | — | — | — | 前缀加到另一个客户端的请求上，需要多个客户端共享后端连接，模型没有；FA2-4 只作背景 |

附加条件的五项审查（JDC 4.4）：

| 条件 | 假设 | 内容 | SEMANTICS | GROUND | NON_CIRCULAR | SATISFIABLE | SCOPE |
|---|---|---|---|---|---|---|---|
| C2-FRONT | AS2-1 | 前端是逐步转发、照抄 content-length 的转换器 | MET：转换器的定义不提后端 | PARTIAL（SAME_SOURCE）：同源事实 FA2-2 与 FA2-5；模型按 RFC 写成，不按组件代码 | MET：条件不提第二条请求 | MET：H2Stream.front_progressive 在 fl_cl0 上有结果 | CHANGED：一般转换器代替具体组件 |
| C2-BACK | AS2-2 | 后端用 lenient 读方按 Content-Length 定界 | MET：RFC Profile 的定义 | MET（CROSS_SOURCE）：RFC 9112 的定界规则；同源事实 FA2-1 | MET：不提前端 | MET：Stream.stream 可计算 | MET：后端是任意符合 RFC 的读方 |
| C2-PAYLOAD | AS2-3 | 声明 content-length: 0，内容是一条完整请求 | MET：一个固定消息 | PARTIAL（SAME_SOURCE）：来源没有给出长度值 | MET：不提后端 | MET：H2Stream.fl_cl0 | CHANGED：一个消息 |
| C2-CONN | AS2-4 | 一条后端连接只有这一条消息 | MET：Stream.stream 读一段字节 | PARTIAL（SAME_SOURCE）：来源描述的是共享连接，模型只有一条消息 | MET：不提偏差 | MET：H2Stream.ex_progressive_smuggles | CHANGED：一条连接、一条消息 |

联合可满足性（MODEL，`TSL2X.h2_progressive`）：同一次计算中四项条件同时成立，后端读出两条请求。模型层；没有历史组件的模型，也没有实现级证明。

不是独立解释的原因：P1 的机制从同源事实接受，可能由结果推断；前端模型是一般转换器，不是历史组件；载荷是特例，来源没有给出长度值。

未决部分：

- OP2-1（P1）：历史组件的实际行为：没有它的模型。
- OP2-2（P4）：多个客户端共享后端连接时前缀加到他人请求上。
- OP2-3（—）：前端在 D1 之外：TD-Σ 的 D1 执行接口（TSIV、TSET）不接收 HTTP/2 一侧，这项解释只在 H2 层的模型中。

## 4. L2-3：CL-102（SRC-WATCHFIRE2005）

**主张**（量词 `exists`）：代理认为 GET 请求没有内容，Web 服务器按 Content-Length 等待内容；代理因此把另一资源的内容当作所请求页面的响应。选择理由：选择规则第 4 条：机制事实与结果事实在来源中是分开的两条；主张的后果不在已有定理的结论中。

**解释等级：`DESCRIPTION`。** 能推出的部分只是机制的重述；主张真正的后果（P4）不在模型内。MC3-1、MC3-2 是新增的数学内容，但它们说明的是哪一跳偏离，不是后果。TD-Σ 对这项主张只能描述机制，不能解释后果。

| 部分 | 内容 | 等级 | 说明 |
|---|---|---|---|
| P1 | 代理认为 GET 请求没有内容 | `ACCEPTED_PREMISE` | 同源 |
| P2 | 服务器按 Content-Length 读内容 | `ACCEPTED_PREMISE` | RFC 内 |
| P3 | 两跳对内容边界的读法不同 | `DESCRIPTION` | 目标是前提的合取 |
| P4 | 代理把另一资源的内容当作所请求页面的响应 | `NOT_COVERED` | 响应与缓存 |

事实（TDL2-14、15）：

| 编号 | 作用 | 用法 | 与主张同源 | 内容 | 部分 |
|---|---|---|---|---|---|
| FA3-1a | mechanism | PREMISE | 是 | 代理认为 GET 请求没有内容（代理片段） | P1 |
| FA3-1b | mechanism | PREMISE | 是 | 服务器按 Content-Length 等待内容（服务器片段） | P2 |
| FA3-2 | outcome | TARGET | 是 | 代理把另一资源的内容当作所请求页面的响应 | P4 |

FA3-1a（由结果推断：UNKNOWN）：来源把这一点作为对代理行为的说明给出，没有说明是观察还是推断；按同源、条件性的机制假设处理。

建模假设：

| 编号 | 内容 | 状态 | 依据 | 限制 |
|---|---|---|---|---|
| AS3-1 | 代理的读法是 BodyDev 的内容偏差 cl0_methods [GET]：跳过 GET 的内容 | `ACCEPTED_FROM_SOURCE` | `BodyDev.cl0_methods`、`TSL2X.get_iff_skip` | 偏差词汇是为 HC-05 加入的（G-SAME），这里换了参数；MC3-1 是充要条件 |
| AS3-2 | 服务器用 strict Profile 读 | `ACCEPTED_FROM_SOURCE` | `TSL2X.get_rfc` | 任意 RFC Profile 都读内容（MC3-2） |
| AS3-3 | 载荷是带 Content-Length: 31 的 GET，内容是一条完整请求（TSL2X.w_get_cl） | `SPECIAL_CASE` | `TSL2X.w_get_cl` | 一个固定字节串；来源没有给出字节 |
| AS3-4 | 比较的是两跳对同一段字节的读法 | `CONDITION` | `TSL2X.get_hops_disagree` | 不是转发对：代理转发出去的字节与它收到的不同，没有代理写方的模型；响应方向与缓存不在内 |

数学结论：

| 编号 | 定理 | 本轮新证 | 类型 | 语义 | 内容 |
|---|---|---|---|---|---|
| MC3-1 | `TSL2X.get_iff_skip` | 是 | IFF | EXECUTION | 带任意内容偏差的一跳，读出无内容的 GET 并把内容留在连接上，当且仅当它跳过这一请求的内容；否则读出带内容的 GET |
| MC3-2 | `TSL2X.get_rfc_all`、`TSL2X.get_rfc` | 是 | NECESSARY | RELATION | 对这一固定输入，所有接受它的 RFC Profile 都读出内容、不留剩余：分歧的一方是代理的偏差 |
| MC3-3 | `TSL2X.get_hops_disagree` | 是 | WITNESS | EXECUTION | 跳过 GET 内容的代理与 strict 服务器对同一字节的内容边界不同 |
| MC3-4 | `BodyDev.zero_cl_hops_disagree` | 否 | WITNESS | EXECUTION | round-6 用的已有定理：方法是 POST，不是主张里的 GET |

事实对应：

| 部分 | 对应 | 前提事实 | 评价目标 | 结论 | 假设 | 说明 |
|---|---|---|---|---|---|---|
| P1 | `ACCEPTED_PREMISE` | FA3-1a | — | MC3-1 | AS3-1 | 主张的机制，从同源事实接受 |
| P2 | `ACCEPTED_PREMISE` | FA3-1b | — | MC3-2 | AS3-2 | RFC 内的读法；MC3-2 说明它是唯一的 RFC 读法 |
| P3 | `DERIVED` | FA3-1a、FA3-1b | — | MC3-3、MC3-1、MC3-2 | AS3-1、AS3-2、AS3-3、AS3-4 | 预先登记的目标，但它就是两条前提的合取：推导只是在模型中重述。新增的内容是 MC3-1、MC3-2 定位出偏差在代理一侧 |
| P4 | `NOT_COVERED` | — | FA3-2 | — | — | 响应方向与缓存不在 TD-Σ 的执行模型内；预先登记为目标，没有覆盖 |

附加条件的五项审查（JDC 4.4）：

| 条件 | 假设 | 内容 | SEMANTICS | GROUND | NON_CIRCULAR | SATISFIABLE | SCOPE |
|---|---|---|---|---|---|---|---|
| C3-PROXY | AS3-1 | 代理跳过 GET 的内容 | MET：bd_skip 的定义不提第二跳 | PARTIAL（SAME_SOURCE）：同源事实 FA3-1a；BodyDev 是为另一类加入的词汇 | PARTIAL：P3 的目标就是两条前提的合取，条件几乎直接给出结论 | MET：cl0_methods [GET] | CHANGED：只有这一个方法与目标 |
| C3-SERVER | AS3-2 | 服务器用 strict 读 | MET：RFC Profile | MET（CROSS_SOURCE）：RFC 9112 的定界规则；同源事实 FA3-1b | MET：不提代理 | MET：TSL2X.get_rfc | MET：任意 RFC Profile |
| C3-PAYLOAD | AS3-3 | 固定的 GET 载荷 | MET：一个固定字节串 | PARTIAL（SAME_SOURCE）：来源没有给出字节 | MET：不提读法 | MET：TSL2X.w_get_cl | CHANGED：一个载荷 |
| C3-SAME | AS3-4 | 两跳读同一段字节 | MET：两个读法函数作用于同一输入 | PARTIAL（SAME_SOURCE）：没有代理写方的模型 | MET：不提结果 | MET：TSL2X.get_hops_disagree | CHANGED：比较读法，不是转发对 |

联合可满足性（MODEL，`TSL2X.get_hops_disagree`）：四项条件在同一字节上同时成立。模型层；只有读法，没有转发与响应。

不是独立解释的原因：P3 的推导只是重述；P4 没有覆盖。

未决部分：

- OP3-1（P4）：响应方向与缓存：TD-Σ 的执行模型只有请求方向。
- OP3-2（P1）：代理写方：没有模型，所以无法说明代理转发了什么。
- OP3-3（P3）：round-6 的定理用的是 POST，主张是 GET：本轮补了 GET 的实例。

## 5. L2-4：CL-070（SRC-CRLF2026）

**主张**（量词 `exists`）：nginx 的 proxy_pass 含 $uri 时会对路径做 URL 解码（包括 %0d%0a），再用于发往上游的请求，因此可以向转发的请求注入换行。选择理由：选择规则第 4 条：机制在一个实现的配置上；后端不需要偏差；主张的一般形式不在已有定理中。

**解释等级：`CONDITIONAL_EXPLANATION`。** P2 在模型内由 F ∧ C 推出，五项条件做了五项审查并有共同见证；解码一步的依据与来源无关，是四份报告中独立性最强的一项。后果在模型中成立，而且需要带变量的配置；不说明任何部署。

| 部分 | 内容 | 等级 | 说明 |
|---|---|---|---|
| P1 | 含 $uri 的 proxy_pass 解码路径并把它用于上游请求 | `ACCEPTED_PREMISE` | 有实现依据 |
| P2 | 解码出的换行进入转发请求，上游读出攻击者安排的第二条请求 | `CONDITIONAL_EXPLANATION` | 模型内条件推导成立 |
| P3 | 完全控制转发请求的结构（一般形式） | `NOT_COVERED` | 一般形式未证明 |

事实（TDL2-14、15）：

| 编号 | 作用 | 用法 | 与主张同源 | 内容 | 部分 |
|---|---|---|---|---|---|
| FA4-1 | mechanism | PREMISE | 是 | proxy_pass 含 $uri 时，nginx 对路径做 URL 解码（包括 %0d%0a），再用于发往上游的请求 | P1 |
| FA4-2a | outcome | TARGET | 是 | 可以向转发给上游的请求注入换行（注入片段） | P2 |
| FA4-2b | outcome | CONTEXT | 是 | 完全控制其结构（一般片段） | P3 |

FA4-1（由结果推断：UNLIKELY）：这是关于 nginx 代码的陈述，可以对源码核对；本项目的解码模型 NgxUri.ngx_norm 是读源码独立写成的，与来源无关。

建模假设：

| 编号 | 内容 | 状态 | 依据 | 限制 |
|---|---|---|---|---|
| AS4-1 | nginx 的读方接受客户端请求（NgxReq.ngx_req） | `MODEL_ONLY` | `NgxReq.ngx_req` | 手写读方模型；请求行的 C 证明（parse_request_line）不在这项解释里引用 |
| AS4-2 | $uri 是解码、规范化后的路径（NgxUri.ngx_norm） | `MODEL_ONLY` | `NgxUri.ngx_norm` | 读源码写成，没有 C 证明（ngx_http_parse_complex_uri 不在 VST 单元中） |
| AS4-3 | 带变量的 proxy_pass 把 $uri 原样写进请求行，后面是 Host 与 Connection: close（NgxNgx.uri_write） | `MODEL_ONLY` | `NgxNgx.uri_write` | 手写；BridgeProxyRequest 的 C 合同只覆盖不带变量的默认配置，所以 CX 类接入在这里不适用 |
| AS4-4 | 上游也是 nginx，默认配置（NgxNgx.rd1） | `MODEL_ONLY` | `NgxNgx.rd1` | 不需要偏差；上游换成 RFC 读方没有在本轮证明 |
| AS4-5 | 客户端目标是一个固定的编码串（NgxNgx.uri_t） | `SPECIAL_CASE` | `NgxNgx.uri_t` | 一个载荷 |

数学结论：

| 编号 | 定理 | 本轮新证 | 类型 | 语义 | 内容 |
|---|---|---|---|---|---|
| MC4-1 | `NgxNgx.ngx_ngx_uri_var_smuggles` | 否 | WITNESS | EXECUTION | 前端接受请求；解码后的目标含 CR LF，不是 slash_safe；上游读出 GET /a 与 GET /admin 两条请求 |
| MC4-2 | `NgxNgx.pair_ngx_ngx_x` | 否 | NECESSARY | RELATION | 不带变量的转发下，nginx 上游读出的就是转发请求的前缀：第二条请求需要变量这一配置 |

事实对应：

| 部分 | 对应 | 前提事实 | 评价目标 | 结论 | 假设 | 说明 |
|---|---|---|---|---|---|---|
| P1 | `ACCEPTED_PREMISE` | FA4-1 | — | MC4-1 | AS4-1、AS4-2、AS4-3 | 主张的机制；解码一步有与来源无关的实现依据（读源码的模型） |
| P2 | `DERIVED` | FA4-1 | FA4-2a | MC4-1、MC4-2 | AS4-1、AS4-2、AS4-3、AS4-4、AS4-5 | 模型内的条件推导：解码、原样写入、上游读出第二条请求；MC4-2 说明不带变量时没有这一后果 |
| P3 | `NOT_COVERED` | — | — | — | — | 对任意攻击者字符串的一般形式没有证明；它可以在现有词汇中表达 |

附加条件的五项审查（JDC 4.4）：

| 条件 | 假设 | 内容 | SEMANTICS | GROUND | NON_CIRCULAR | SATISFIABLE | SCOPE |
|---|---|---|---|---|---|---|---|
| C4-READ | AS4-1 | nginx 读方接受客户端请求 | MET：读方模型不提上游 | PARTIAL（IMPLEMENTATION）：手写模型，差分测试核对 | MET：不提结果 | MET：MC4-1 第一项 | CHANGED：nginx 1.31.10 |
| C4-NORM | AS4-2 | $uri 是解码后的路径 | MET：ngx_norm 的定义不提转发 | MET（IMPLEMENTATION）：读源码独立写成，与来源无关 | MET：不提上游 | MET：MC4-1 第二项 | MET：所有含 $uri 的配置 |
| C4-WRITE | AS4-3 | 带变量的 proxy_pass 原样写入 $uri | MET：写方不读回字节 | PARTIAL（IMPLEMENTATION）：读源码的手写模型，没有 C 合同 | MET：不提上游 | MET：NgxNgx.uri_write | CHANGED：带变量的配置 |
| C4-BACK | AS4-4 | 上游是默认配置的 nginx | MET：读方模型 | PARTIAL（IMPLEMENTATION）：手写模型 | MET：不提前端 | MET：NgxNgx.rd1 | CHANGED：上游限定为 nginx |
| C4-PAYLOAD | AS4-5 | 固定的编码目标 | MET：一个固定字节串 | PARTIAL（SAME_SOURCE）：来源给出的是形状，不是这串字节 | MET：不提读法 | MET：NgxNgx.uri_t | CHANGED：一个载荷 |

联合可满足性（MODEL，`NgxNgx.ngx_ngx_uri_var_smuggles`）：同一个定理的四个合取项在同一输入上同时成立。模型层；写方与解码都没有 C 证明。

不是独立解释的原因：写方与解码是读源码的手写模型，没有 C 证明；载荷是特例；上游限定为 nginx。

未决部分：

- OP4-1（P1）：写方与解码的 C 证明：现有 VST 单元不覆盖带变量的配置与 parse_complex_uri。
- OP4-2（P3）：对任意注入字符串的一般定理。
- OP4-3（P2）：上游换成 RFC 读方或其他实现。

## 6. 各报告实际使用的定义、参数和假设（TDL2-17）

| 报告 | 用到的定义 | 参数 | 本轮新增定义 | 以前为这一现象加入的 |
|---|---|---|---|---|
| L2-1 | Spec（strict）；ReqFwd（qwrite、be_stream）；Pair.ngx_fwd；BodyDev（be_xspec、bd_skip）；Kettle（w_cl、w_prefix）；SpecUpstream、SpecProxyRequest | 方法 POST、目标 /x；偏差 d（任意）；Profile strict | TSL2.kw（由已有定义算出） | BodyDev 是为 HC-05 加入的；Kettle 的载荷 |
| L2-2 | H2Msg（HTTP/2 消息）；H2Trans（转换器）；H2Stream（逐步转发）；Stream.stream（lenient）；DowngradeAgree | cap；content-length 0；Profile lenient | 无 | H2Stream 是为候选见证 2 写的 |
| L2-3 | Spec（strict）；ReqFwd.be_spec；BodyDev（be_xspec、cl0_methods）；Kettle.w_prefix | 方法 GET；偏差 cl0_methods [GET] | TSL2X.w_get_cl（载荷） | BodyDev（同 L2-1） |
| L2-4 | NgxReq；NgxUri.ngx_norm；NgxNgx（uri_write、rd1）；ReqFwd.qwrite | proxy_pass 带变量；上游 nginx 默认配置 | 无 | NgxNgx.uri_write 是为这一现象写的 |

## 7. 可复用的理论组成部分（TDL2-18）

| 组成部分 | 用到的报告 | 类型 | 说明 |
|---|---|---|---|
| 报告结构（事实拆分、假设、结论、对应、五项审查、联合见证、等级） | L2-1、L2-2、L2-3、L2-4 | `METHOD` | 四份报告用同一结构、同一检查（check-td-sigma 的 claim_report） |
| HTTP/1.1 读方语义（Spec 的 Profile、strict 与 lenient） | L2-1、L2-2、L2-3 | `THEORY` | L2-4 的上游用 nginx 读方模型 |
| 内容偏差 BodyDev | L2-1、L2-3 | `THEORY` | 同一词汇，参数从 POST 换成 GET；两处都是 G-SAME |
| 转发写方 qwrite 与 be_stream | L2-1、L2-4 | `THEORY` | L2-4 的写方是另一个手写写方 |
| HTTP/2 转换层 | L2-2 | `CASE_SPECIFIC` | 只有 L2-2 用 |
| nginx 的 $uri 解码与带变量写方 | L2-4 | `CASE_SPECIFIC` | 只有 L2-4 用 |
| “一个写方意图一条、读方读出两条”的共同陈述 | — | `MISSING` | 四个见证分别用 be_stream、Stream.stream、ngx_rd 三种执行词汇陈述，没有共同的定理形式 |

## 8. 失败的来源（TDL2-19）

| 类 | 含义 |
|---|---|
| `MATERIAL` | 历史材料或实现证据不足 |
| `EXPRESSION` | 候选理论的表达能力不足 |
| `INTERFACE` | 评价接口造成的损失 |
| `UNPROVED` | 可以表达，本轮没有证明 |

| 报告 | 部分 | 类 | 说明 |
|---|---|---|---|
| L2-2 | P4 | `MATERIAL` | 来源说的是任意他人的请求，模型需要多客户端共享连接；材料只给出结论，没有给出连接结构 |
| L2-2 | — | `INTERFACE` | 前端在 D1 之外，TD-Σ 的执行接口不接收 HTTP/2 一侧 |
| L2-3 | P4 | `EXPRESSION` | 响应方向与缓存不在 TD-Σ 的执行模型中 |
| L2-3 | P1 | `EXPRESSION` | 没有代理写方，无法说明代理转发了什么 |
| L2-3 | P3 | `MATERIAL` | 预先登记的目标就是机制的合取，材料中没有独立的中间观察 |
| L2-4 | P3 | `UNPROVED` | 一般形式可以表达，没有证明 |
| L2-4 | P1 | `MATERIAL` | 写方与解码没有 C 证明：实现一侧的证据不足，不是理论表达不足 |

## 9. 阶段性评价（TDL2-20）

PARTIAL。解释方法可以复用：同一报告结构、同一检查、同一套等级在四项主张上都给出了有区别的结果（三项条件解释、一项描述）。理论只部分复用：共同的是 HTTP/1.1 读方语义，各项的写方都是专门的模型，四个见证用三种执行词汇陈述，没有共同的定理形式。按用户的标准，现在得到的更接近一组共享读方语义的形式化案例研究，还不是统一 Profile。

下一步最有价值的数学工作是一个共同陈述：写方意图的请求数与读方读出的请求数之差，在 be_stream、Stream.stream、ngx_rd 三种执行之上统一，先证明三者在 HTTP/1.1 字节上一致。

## 10. 按 TD-L2-R1 的方法重新登记

按 TD-L2-R1 的方法（l2-r1.json）重新登记三份报告；旧的 TD 内部等级保留在各报告的 level 里，不改。准入条件与五项要求见 [`td-sigma-l2-r1.md`](td-sigma-l2-r1.md)，由同一段检查检查。

### L2-2：M3

- D：`PARTIAL`。P4（任意下一请求加前缀，多个客户端）写不出
- 评价目标 Q：P3。P1 `MECHANISM` → `FORMALIZED`；P2 `MECHANISM` → `FORMALIZED`；P3 `PRE_REGISTERED` → `DERIVED`；P4 `BACKGROUND` → `UNCOVERED`（预先登记为只作背景）
- M：`M3`，范围 `FIXED_INSTANCE`。见证 `MC2-1`；推导 `MC2-1`。
  - 依赖（目标现象）：`CONTRAST`，定理形式 `B<=>Q`（MC2-1，`FIXED_INSTANCE`）。B：前端不把转发的内容截到声明的长度；观察：lenient 后端读出两条请求，第二条的目标是 /evil
    - 保持不变：消息模型 H2Msg.p_loose；转换 H2Trans.t_base；字段 fl_cl0（content-length 0）；数据 [H2Trans.evil_request]、无尾部字段；后端 Stream.stream lenient。变化：front_progressive 的 cap 参数
    - cap = false：前端事后发现消息不合法（detected），但内容已转发；后端读出两条请求，第二条的目标是 /evil（得到目标现象）
    - cap = true：后端只读出一条请求（得不到目标现象）
  - 只到机制，不计入 M：`IMPOSSIBLE`，定理形式 `B=>notQ`（MC2-2，`MODEL_FAMILY`，H2Msg.accept 的任意消息 Profile p、字段、数据与尾部字段，只要投影成功且 content-length 与数据不一致）。B：前端用 H2Msg.accept（等到消息结束才转发）；观察：content-length 与数据不一致的消息什么都不转发。定理只说 H2Msg.accept 返回 None；从“什么都不转发”到“后端读不出第二条请求”这一步没有形式化，所以登记为机制，不作为 Q 的依赖
  - 安全一侧，不计入 M：`IMPOSSIBLE`，定理形式 `B=>notQ`（MC2-3，`MODEL_FAMILY`，DowngradeAgree 的转换描述 d，只要 d 的内容定界是 BfClFromData）。B：转换等到结束、按数据重算长度（BfClFromData）；观察：严格 HTTP/1.1 渲染下，每个后端都恰好读出转换后的请求。这是另一模型（DowngradeAgree 的转换）上的安全一侧结论，不是 L2-2 目标现象的必要条件
  - LOCALITY `PASS`：前端是一般的逐步转发转换器（H2Stream），后端是 lenient 的 RFC 读方；两条请求是读方算出的
  - PROPERTY_INDEPENDENCE `PASS`：现象是 Stream.stream 的输出，未为这一主张修改
  - NON_CIRCULAR `PASS`：FA2-3 只作 TARGET；FA2-2 是假设
  - JOINT_SAT `PASS`：TSL2X.h2_progressive：四项条件的共同见证
  - SCOPE `PASS`：M3 只来自固定消息上的对照；MC2-2 只登记为机制，MC2-3 是另一模型上的安全一侧结论
- E：`INSUFFICIENT`。前端行为 FA2-2 只有同源陈述，可能由结果推断；前端模型是一般转换器，不是历史组件
- G：`NOT_TESTED`
- 来源：FA2-1 `REPORTED`；FA2-2 `REPORTED`（假设）；FA2-3 `OBSERVED`；FA2-4 `REPORTED`；FA2-5 `REPORTED`；4 项 AS 都是 `EXTERNAL_ASSUMPTION`
- 与 SD 1.0：MC2-1 `OBSERVATION_ONLY`（`LRSigma.h2_refuted`）。TS-Σ 的 MH2 成员用的是 H2Trans 的转换模型，它的 SD 反例已证；逐步转发的 H2Stream 不是成员，两种模型的对应没有证明，所以这里只有读方观察
- 整改：TDL2-F05：MC2-1 原登记为“截断”的 SUFFICIENT，方向错了（截断 ⇒ ¬Q）；改为写明不变条件与两个观察的 CONTRAST。MC2-2 对齐到 H2Msg.accept 的量化范围并改为机制；MC2-3 移到安全一侧

### L2-3：M0

- D：`PARTIAL`。机制（P1–P3）写得出；主张的后果 P4（响应与缓存）写不出
- 评价目标 Q：P3、P4。P1 `MECHANISM` → `FORMALIZED`（组件行为的形式化：通过）；P2 `MECHANISM` → `FORMALIZED`（局部机制的数学分析（MC3-1、MC3-2）：有实质成果）；P3 `PRE_REGISTERED` → `RESTATEMENT`（预先登记的目标，但它就是 P1 与 P2 的合取：作为独立后果，推导只是前提的重述，不计入有效推导）；P4 `REGISTERED_UNCOVERED` → `UNCOVERED`（历史后果：M0，在表达范围之外）
- M：`M0`，范围 `FIXED_INSTANCE`。见证 —；推导 —。评价目标由预先登记的 P3 与预先登记为不覆盖的 P4 组成。P3 只是前提的重述，P4 不在模型内，所以 M0。MC3-1、MC3-2 有区分力，但区分的是哪一跳偏离，登记为机制，不计入 M。这里不扩展响应或缓存语义，先明确 TD 对请求方向的解释责任边界。
  - 只到机制，不计入 M：`IFF`，定理形式 `B<=>Q`（MC3-1，`FIXED_INSTANCE`，固定输入上的任意内容偏差）。B：一跳跳过这一 GET 请求的内容；观察：这一跳读出无内容的 GET，内容留在连接上
  - 只到机制，不计入 M：`NECESSARY`，定理形式 `notB=>notQ`（MC3-2，`FIXED_INSTANCE`，接受这一输入的所有 RFC Profile）。B：一跳偏离 RFC；观察：内容留在连接上
- E：`INSUFFICIENT`。代理行为只有同源陈述
- G：`NOT_TESTED`
- 来源：FA3-1a `REPORTED`（假设）；FA3-1b `REPORTED`；FA3-2 `OBSERVED`；4 项 AS 都是 `EXTERNAL_ASSUMPTION`
- 与 SD 1.0：没有推导，不登记
- 整改：TDL2-F07：原登记把 Q 写成 P4，与第 2 节预先登记的目标（P3）不一致；改为逐部分登记角色与结果，P3 为重述，P4 为预先登记的不覆盖目标

### L2-4：M2

- D：`PARTIAL`。P3（完全控制转发请求结构的一般形式）没有证明
- 评价目标 Q：P2。P1 `MECHANISM` → `FORMALIZED`；P2 `PRE_REGISTERED` → `DERIVED`；P3 `BACKGROUND` → `UNCOVERED`（预先登记为只评价已有定理的固定输入）
- M：`M2`，范围 `FIXED_INSTANCE`。见证 `MC4-1`；推导 `MC4-1`。
  - 安全一侧，不计入 M：`IMPOSSIBLE`，定理形式 `B=>notQ`（MC4-2，`MODEL_FAMILY`，满足 ngx_front_x 谓词的写方模型序列（经 NgxTomcat.ngx_fwd_set 组装、set_ok 的配置））。B：写方属于 ngx_front_x；观察：nginx 上游读出转发请求的前缀。定理只对 ngx_front_x 这一类写方成立。它是否覆盖所有不带变量的 nginx 配置、带变量的 uri_write 是否在类外，都没有证明，所以推不出“带变量是必要条件”
  - LOCALITY `PASS`：解码是 NgxUri.ngx_norm，写方把解码结果放进请求行（FA4-1 本身）；两条请求是上游读方 rd1 算出的。写方的组装是手写的
  - PROPERTY_INDEPENDENCE `PASS`：现象是 rd1 的输出，未为这一主张修改
  - NON_CIRCULAR `PASS`：FA4-2a 只作 TARGET
  - JOINT_SAT `PASS`：NgxNgx.ngx_ngx_uri_var_smuggles：五项条件的共同见证
  - SCOPE `PASS`：固定载荷、上游限定为 nginx；MC4-2 只登记为 ngx_front_x 类上的安全一侧结论
- E：`PARTIAL`。解码一步有源码依据，与来源无关；写方与解码是读源码的手写模型，没有 C 证明
- G：`NOT_TESTED`
- 来源：FA4-1 `REPORTED`；FA4-2a `OBSERVED`；FA4-2b `REPORTED`；5 项 AS 都是 `EXTERNAL_ASSUMPTION`
- 与 SD 1.0：MC4-1 `SHAPE_ONLY`（`TSL2B.l24_shape`、`TSL2B.excess_refutes`、`NgxNgx.pair_ngx_ngx_x`）。TD-L2-II-B 补上了 SD 形状的反例：见证的这一条写出由 nginx 后端（be_ngx）读出两条请求，所以只含这一写出的类不满足 Refine.NoSmuggle（TSL2B.l24_shape）。这是成员之外的系统，类也只有一个写出；ngx_front_x 一类写方满足同形的前缀性质（pair_ngx_ngx_x，安全的一侧）。nginx 对 nginx 不是 TS-Σ 成员，所以不是 SD 结论
- 整改：TDL2-F06：MC4-2 原描述为对所有不带变量的 nginx 配置成立，并登记带变量为必要条件，超出 pair_ngx_ngx_x 的量化范围（ngx_front_x）；改为安全一侧结论，M3 降为 M2

### 复用的度量

统计单位是 Rocq 定理（Theorem、Lemma、Example），一条结论的 ref 与 also 分别计。新增：TSL2X 中为这项主张证明的；复用：结论直接引用的已有定理；证明依赖：新增定理的证明实际用到、但结论没有引用的其他模块定理（TDL2-F09）。

| 报告 | 新增定理 | 复用定理 | 证明依赖 | 专用假设（AS） | 新定义 |
|---|---|---|---|---|---|
| L2-2 | 1：`TSL2X.h2_progressive` | 3：`H2Stream.at_end_forwards_nothing`、`DowngradeAgree.trans_agree_h2`、`DowngradeAgree.from_data_reads_one` | 3：`H2Stream.ex_progressive_capped_safe`、`H2Stream.ex_progressive_detects`、`H2Stream.ex_progressive_smuggles` | 4 | 0 |
| L2-3 | 4：`TSL2X.get_iff_skip`、`TSL2X.get_rfc_all`、`TSL2X.get_rfc`、`TSL2X.get_hops_disagree` | 1：`BodyDev.zero_cl_hops_disagree` | 3：`Main.spec_complete`、`Mono.Req_mono`、`Mono.profile_le_lenient` | 4 | 1 |
| L2-4 | 0：— | 2：`NgxNgx.ngx_ngx_uri_var_smuggles`、`NgxNgx.pair_ngx_ngx_x` | 0：— | 5 | 0 |

| 定义 | 用到的报告 | 说明 |
|---|---|---|
| BodyDev 的内容偏差（bd_skip、be_xspec） | L2-1、L2-3 | 直接复用，L2-3 只加了 GET 的载荷 |
| Spec / Exec.spec 的 HTTP/1.1 读方（strict、lenient） | L2-1、L2-2、L2-3 | 共同的读方语义 |
| Refine.NoSmuggle 的形状 | L2-1、L2-4 | L2-1 是成员系统的 SD 反例；L2-4 只有安全一侧 |
| 前端写方模型 | — | 三项各用一种：Pair.ngx_fwd、H2Stream、NgxNgx 的手写写方；没有共享 |

四项主张合计（L2-1 见 [`td-sigma-l2-r1.md`](td-sigma-l2-r1.md)）：4/4 至少部分表达历史材料，3/4 有实质机制解释（M2 及以上），2/4 登记为 M3，1/4 用同一见证建立 SD 对应，0/4 完成泛化验证。开发案例的阶段性结果（L2-1 见 l2-r1.json），不能外推为全部历史研究的解释覆盖率。L2-2 的 M3 是按 TDL2-F05 修正后的固定实例对照，评审第三节已认可。

独立于案例编号的统一语义：`NO`。有共同的 HTTP/1.1 读方语义，没有独立于案例的统一执行：见证分别用 be_stream、Stream.stream、rd1 陈述。

## 11. 检查

| 检查 | 状态 | 执行者 | 说明 |
|---|---|---|---|
| theories/TSL2X.v（dune 与 CI 的公理检查） | CI | GitHub checks | 本地编译通过，五项定理不含公理 |
| check-td-sigma 与检查器测试 | CI | GitHub checks 与本地 | 本地 0 错误 |

## 暂缓

L3、完整实现精化、通用判定算法、新的元理论建设，以及 TD-Σ v0.6 第 12 节所列各项。
