# HS-V-A：整条连接的响应区间列表（HS459）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjIg HSProjReq HSProjResp HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1439 -->

新文件 `theories/HSProjIg.v`，8 条，无公理、无 `Admitted`。

## 1. 用哪个把手

HS458 只处理一个组。`ig` 是整条连接的列表：服务器写出的每条响应一条，按写出顺序，各带它回答的请求序号。合适的把手是 `HFMulti.GTexts`——它正是「已写出的那些组」的响应流的归纳说明，一组一条 `HFDuplex.Wrote`。在它上面做归纳，列表就一组一组地建起来，**每组的起始偏移由归纳本身给出，不需要我们自己算偏移**。

## 2. 规范与定理

```coq
Definition IgSpec (qs : list request) (rs : list (list response)) (v : bytes)
                  (g : list (span * option nat)) : Prop :=
  (forall sp, ~ In (sp, None) g) /\
  (forall sp i, In (sp, Some i) g -> i < length rs) /\
  Seq (map fst g) /\
  (forall sp i, In (sp, Some i) g -> fst sp < snd sp /\ snd sp <= length v) /\
  (forall i ws, nth_error rs i = Some ws -> length (inst_at g i) = length ws) /\
  (forall i q ws j sp, nth_error qs i = Some q -> nth_error rs i = Some ws ->
     nth_error (inst_at g i) j = Some sp ->
     exists r u, nth_error ws j = Some r /\ RspText (req_method q) r u /\
       snd sp - fst sp = length u /\ firstn (length u) (skipn (fst sp) v) = u).

Theorem gtexts_ig qs rs v : GTexts qs rs v -> exists g, IgSpec qs rs v g.
```

六个条件各自的含义：没有一条被标成 `None`（连接级响应不在此列，见下）；每个标签指向真实存在的组；区间是对连接的顺序使用（`RHccI.Seq`：不重叠、非空）；区间都落在流里；`RHccI.inst_at` 取回的条数恰等于该组响应的条数；每个区间上的字节确实是该条响应的文本。

标签不是猜的：就是组自己的序号；组内的划分是 `HFDuplex.Wrote` 自己的划分（`HSProjResp.wrote_chunks`）。归纳步里新组的区间从 `length v` 起算，`RHccI.Seq` 的保持靠两条——旧区间都结束于 `length v` 之前（第四个条件），新区间都从 `length v` 之后开始（`H1Joint.spans_of_ge`）；旧区间上的字节不因后面继续写而改变（`slice_app`）。

`resp_span_ig`：`HSAnswer.RespSpan` 本来就携带「它之前那些组」的 `GTexts`，所以那些组立刻就有了一份忠实的 `ig`。

## 3. 明确没有做的事

| 项 | 状态 |
| --- | --- |
| 连接级响应（标 `None`，不属于任何请求） | 未处理。`IgSpec` 的第一个条件直接要求列表里没有 `None`，也就是说**本文的结论只覆盖那些没有连接级响应的情形**，不是把它们当作某个请求的响应混进去。单独处理是 HS462 |
| 尚未写完的那一组（`HFServerConn.s_pre`） | 未处理。`GTexts` 只说已写出的组 |
| 客户端的响应记录 `ic` | 未开始（HS460） |
| `RHccI.LRespI` | 未证。它要 `ig` 与 `ic` 两侧都投完才谈得上 |

这四项都写在前提或条件里，没有一项是通过「悄悄丢掉」来让候选更容易成立的。

## 4. 本轮四问

1. **从 HF 协议执行本身新增证明了什么？** 从 `HFMulti.GTexts`（HF 对已写出响应流的归纳说明）出发，证明整条连接的响应区间列表存在且忠实：按写出顺序、互不重叠、非空、落在流内，每组的区间条数等于该组响应条数，每个区间上的字节就是那条响应的文本。
2. **消除了 HCC 的哪一项具体证明义务？** 消除了 `RHccI.CompatRI` 第三项（`inst_at (ig o) j = resp_of H j`）的**写方一侧构造障碍**：现在有了一份能按序号取回正确条数与内容的 `ig`。尚未消除 `LRespI` 本身——那要等 `ic`（HS460）。
3. **是否改变了任何安全命题的 YES/NO/OPEN 判定？** 没有。与 HS458 一样，这一轮改变的是能力判定（「整条连接的响应区间列表能否忠实构造」从 OPEN 变为 YES，限于无连接级响应的情形），不是安全判定。
4. **距离协议自身的 HCC 安全判定还剩哪些直接障碍？** (a) 连接级响应与未写完的组（HS462）；(b) 客户端响应记录 `ic`，必须来自客户端真实读取事件（HS460）；(c) `ObsWF` 与 `Known` 在整条连接上的组合（HS461–462）；(d) 完整性与两组回归（HS463–465）；(e) 请求侧部分读取时的 `ip`（HS457 剩余）。
