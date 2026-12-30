# HSD-F05、F09：空闲 408 见证的 RFC 合规核对

PR 1015 的复验（2026-12-30）发现，`TRNeed.stray_` 的报文缺少 HF 模型之外的四项 RFC 义务。本阶段补一条满足这四项的见证，竞争时序与失步机制都和原来相同。没有引入公理（`HSDIdle2.idle2_verdict`、`idle2_both`、`idle2_unread`、`idle2_fields` 与 `HSDClose` 的主定理的 `Print Assumptions` 都是 “Closed under the global context”）。

## 一、见证

`HSDIdle2.idle2_`：客户端 `HFMultiEx.cl2` 开始并写出请求 `qu`；服务器 `HFMultiEx.origin_idle` 什么也没读到，因空闲写出 408，写完后停在 `WLast`，只剩关闭；408 到达客户端，客户端把它读作唯一在途请求的响应。事件次序与 `TRNeed.stray_` 逐项相同，只换了两条报文：

```
GET /a HTTP/1.1
Host: a
User-Agent: hsd-witness/1

HTTP/1.1 408 Request Timeout
Date: Wed, 30 Dec 2026 05:00:00 GMT
Connection: close
Content-Type: text/plain; charset=utf-8
Content-Length: 185

Request Timeout: the server received no request on this connection within the time it was prepared to wait. This condition is temporary; the request may be repeated on a new connection.
```

## 二、四项义务

四项都由见证直接满足，没有一项靠适用例外。

| 规范 | 要求 | 见证 | 例外或适用条件 | 依据 |
| --- | --- | --- | --- | --- |
| RFC 9110 §6.6.1 | 有时钟的源站 MUST 为 2xx、3xx、4xx 生成 Date | `Date: Wed, 30 Dec 2026 05:00:00 GMT`，§5.6.7 要求生成的 IMF-fixdate 格式 | 只约束有时钟的源站；本见证取有时钟的情形 | `idle2_fields` |
| RFC 9110 §8.3 | 生成带内容的报文时 SHOULD 生成 Content-Type | `Content-Type: text/plain; charset=utf-8` | 例外是发送方不知道媒体类型，未使用 | `idle2_fields` |
| RFC 9110 §10.1.5 | 用户代理 SHOULD 在每个请求中发送 User-Agent | `User-Agent: hsd-witness/1`，一个产品标识加版本 | 例外是特别配置为不发送，未使用 | `idle2_fields` |
| RFC 9110 §15.5 | 4xx SHOULD 带一份表示，说明错误情况以及它是临时还是永久 | 正文说明未在等待时间内收到请求、这是临时情况、请求可以在新连接上重发 | 例外是答复 HEAD，未使用（请求是 GET） | `idle2_fields` 给出正文的字节（`why_v`，185 字节）；这段文字是否构成说明由阅读判断 |

**模型表达不了的内容。** 用户在 2026-12-30 的复验中接受把下面三项登记为模型外事实：源站有符合要求的时钟，Date 与生成时间一致，用户代理读取后显示错误说明。

- **Date 的值是否就是响应的生成时间。** HF 的执行只有事件次序，没有时刻。定理只说明响应带有这个字段和这个值，不说明它等于生成时间。§6.6.1 另有一条 SHOULD：Date 的值应是生成时间的最佳近似。它在模型内既不能证明也不能否定。执行中没有任何内容与“响应恰在这一刻生成”矛盾，所以把见证读作标准级反例时，取的是在该时刻生成响应的那次执行；这是解读，不是定理。
- **服务器是否有时钟。** 同样是对执行的假设。没有时钟的源站 MUST NOT 生成 Date，所以本见证只对应有时钟的源站。
- **用户代理是否向用户显示正文。** §15.5 同一段还有一条 SHOULD：用户代理应向用户显示响应所含的表示。这是连接之外的行为，模型不表达。见证与它不冲突：客户端完整读取了正文。

本文核对的是复验列出的四项，以及核对时在同一节读到的上述附带要求，不是对 RFC 9110、RFC 9112 全部 SHOULD 的穷举。

## 三、其余结论不变

| 项 | 定理 |
| --- | --- |
| 单连接执行可达 | `HSDIdle2.idle2_xrun`、`idle2_jrun` |
| 在 `DomBoth` 与 `ExecRfc` 中 | `HSDIdle2.idle2_both`、`idle2_rfc`（经 `HSDIdle.rfc_path`） |
| 冻结 SD 2.0 失步、核心不成立 | `HSDIdle2.idle2_desync1`、`idle2_not_core` |
| 失步机制 | `HSDIdle2.idle2_desync`：`DA_none`，即服务器在没有遇到请求时作出这条响应（`H_unasked`），客户端把它用作请求 0 的答复（`H_used`） |
| 失步来自客户端的使用：去掉读取（前 6 个事件）后没有失步 | `HSDIdle2.idle2_unread`，对应 `TRNeed.unread_fine` |
| 以上各项与四项义务的报文内容合在一起 | `HSDIdle2.idle2_verdict` |

## 四、HSD-F09：连接关闭义务

RFC 9112 §9.6：发送 `close` 选项的服务器 MUST 在发出含有它的响应之后发起连接关闭，并且 MUST NOT 处理该连接上之后收到的请求；收到 `close` 的客户端 MUST 停止发送请求，并在读完该响应后关闭连接。

**原见证的缺口。** `idle2_` 结束时服务器在 `WLast`，正文已全部写出（`HSDClose.idle2_open`）。`WLast` 的含义是“写完后要关闭”：此后服务器自己能做的只有关闭（`HFServerConn.closing_ends`），但这不等于已经关闭。本报告此前写的“结束写”不准确，已改正，[`hs-domain-ii-v1.md`](hs-domain-ii-v1.md) 中同样的两处一并改正。

**延伸。** `HSDClose.closed_` 是 `idle2_` 再加五步，次序是 §9.6 描述的分阶段关闭：

| 步 | 事件 | 含义 |
| --- | --- | --- |
| 8 | `XsShut` | 服务器关闭写方向，此时 408 已完整写出 |
| 9 | `XcEnd EFin` | 客户端看到服务器的结束 |
| 10 | `XsArrive gu2` | 在途的请求到达服务器，不被处理 |
| 11 | `XsEnd EFin` | 服务器看到客户端的结束 |
| 12 | `XsGone` | 服务器完全关闭 |

| 义务或结论 | 定理 |
| --- | --- |
| 延伸是 HF 的执行，仍是同一条连接 | `HSDClose.closed_run` |
| 响应发出之后才发起关闭：`XsShut` 之前输出恰为整个 408，没有剩余 | `HSDClose.closed_shut` |
| 不处理之后收到的请求：到达的请求字节全部未取用，日志只有空闲那一条，只作出一条响应 | `HSDClose.closed_end` |
| 客户端读完后关闭，两端最终都已关闭 | `HSDClose.closed_end`（`MClosed`、`WGone`） |
| 仍在 `DomBoth` 与 `ExecRfc` 中 | `HSDClose.closed_both`、`closed_rfc` |
| 冻结 SD 2.0 失步仍成立，核心仍不成立 | `HSDClose.closed_desync1`、`closed_not_core` |
| 合在一起 | `HSDClose.closed_verdict` |

两条报文与 `idle2_` 相同，所以第二节的四项义务不受影响。客户端的关闭没有单独的事件：读取含 `close` 的最终响应这一步（`XcRead`）直接把它置为 `MClosed`，第 11 步要求客户端确已结束（`HFConn.FinFrom`）。

## 五、接入 HSD-III-A 的多解释准入

`HSDInterp.AdmitZ` 按服务器能否为零字节的等待作出 408 分 S₀（一律允许）、S₁（只允许连接上的首个记录）、S₂（不允许）。新见证的准入条件与旧见证相同：`HSDClose.closed_zadmit` 证明它被准入当且仅当解释不是 S₂ 且客户端宽松。

| 服务器解释 | 客户端宽松，MUST | 客户端宽松，SHOULD | 依据 |
| --- | --- | --- | --- |
| S₀（`ZAny`） | **NO** | **NO** | `HSDClose.closed_zcounter` |
| S₁（`ZFirst`） | **NO** | **NO** | `HSDClose.closed_zcounter` |
| S₂（`ZNone`） | OPEN | OPEN | 见证被排除，不能推出安全 |

客户端严格时见证同样被排除，这些格仍为 OPEN。表中的 NO 是形式化模型上的结论。多解释审计从此可以引用 `closed_`，不再依赖报文义务不完整的 `TRNeed.stray_`。

## 六、正式裁决（2026-12-30）

| 执行域 | MUST | SHOULD |
| --- | --- | --- |
| HF 形式化执行域 | **NO** | **NO** |
| 原批准解释下的完整 RFC 合规域 | **NO** | **NO** |
| 所有规范解释的统一结论 | OPEN | OPEN |

用户复审通过 HSD-F09，批准把第二行从 NO 候选升级为 NO。HSD-F05、HSD-F09 关闭。这是 HS 首次正式归档的 HTTP/1.1 标准级否定结果。第五节的多解释判定同步确认。

这两格 NO 引用时必须同时写明四项限定：

1. 采用已批准的空闲 408 规范解释（[`hs-domain-ii-v1.md`](hs-domain-ii-v1.md) 第二节 2.4）；其他规范解释的统一结论仍为 OPEN。
2. 失步指冻结的 SD 2.0。
3. 源站有时钟、Date 与响应生成时间一致、用户代理向用户显示错误说明，是已接受的模型外事实，不是定理。
4. 完整 RFC 合规性包含人工规范审查，尚未全部转化为 Rocq 定理。

**含义。** 在已批准的解释下，遵守 MUST 和 SHOULD 仍不足以保证不存在 SD 2.0 定义的失步。这是否构成必须修改 HTTP 标准的设计缺陷，本文不作判断，还要结合其他规范解释和失步的独立安全意义。它不是请求走私，也不涉及任何真实实现。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDClose HSDIdle HSDIdle2 HSDInterp HSDOne HSDTwo HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3199 -->
