# HSD-F05：空闲 408 见证的 RFC 合规核对

PR 1015 的复验（2026-12-30）发现，`TRNeed.stray_` 的报文缺少 HF 模型之外的四项 RFC 义务。本阶段补一条满足这四项的见证，竞争时序与失步机制都和原来相同。没有引入公理（`HSDIdle2.idle2_verdict`、`idle2_both`、`idle2_unread`、`idle2_fields` 的 `Print Assumptions` 都是 “Closed under the global context”）。

## 一、见证

`HSDIdle2.idle2_`：客户端 `HFMultiEx.cl2` 开始并写出请求 `qu`；服务器 `HFMultiEx.origin_idle` 什么也没读到，因空闲写出 408 并结束写；408 到达客户端，客户端把它读作唯一在途请求的响应。事件次序与 `TRNeed.stray_` 逐项相同，只换了两条报文：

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

**模型表达不了的内容。**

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

## 四、请求复验

如果这条见证通过复验，完整 RFC 合规域上 HTTP/1.1 的 MUST、SHOULD 两格就可以从“NO 候选”改为 NO。改动等复验之后再做；在此之前，报告 [`hs-domain-ii-v1.md`](hs-domain-ii-v1.md) 的归档表保持不变。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDIdle HSDIdle2 HSDOne HSDTwo HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3092 -->
