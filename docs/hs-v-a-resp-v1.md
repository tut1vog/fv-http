# HS-V-A：响应实例的区间（HS458）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjReq HSProjResp HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1431 -->

新文件 `theories/HSProjResp.v`，12 条，无公理、无 `Admitted`。

## 1. 这一轮补的是哪个缺口

`HSAnswer.RespSpan` 只给整个响应**组**一个区间，HS-F96 当时就把缺的东西写在注释里了：「组里的单个响应还没有自己的区间」。而候选 `RHccI.HCCI` 是**按响应实例**的——`ig` 每个响应一条，按写出顺序，各带自己的区间——所以这个缺口不补上，响应侧根本无法投影。SD-II 的 F152 也是同一件事：`RHcc.LResp` 只要求响应记录落在回答它的那个组里，不固定组如何划分、响应有几条、顺序如何。

## 2. 划分来自字节本身，不是本轮的选择

`HFDuplex.Wrote` 本来就是按组归纳定义的：每条中间响应（1xx）贡献自己的文本，最后一条贡献其余部分。`wrote_chunks` 把这条归纳取出来：

```coq
Lemma wrote_chunks m up ws w d kk : Wrote m up ws w d kk ->
  exists us, w = concat us /\ length us = length ws /\
    (forall j r u, nth_error ws j = Some r -> nth_error us j = Some u -> RspText m r u).
```

区间就是 `H1Joint.spans_of` 跑在这些文本的长度上——按构造就是首尾相接的。`Seq`（互不重叠且非空）成立，因为响应文本从不为空：`HFExpect.rspoctets_nonempty` 管 `HFOctets.RspOctets` 那一侧，本文的 `byclose_nonempty` 管 `HFOctets.ByClose` 那一侧（它的头部 `h <> []`）。

## 3. 主定理

```coq
Theorem resp_instance_spans k s i a b : RespSpan k s i a b ->
  exists q ws us, nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
    length us = length ws /\
    Seq (H1Joint.spans_of a (ilens us)) /\
    a + list_sum (ilens us) = b /\
    (forall j r u, nth_error ws j = Some r -> nth_error us j = Some u -> RspText (req_method q) r u) /\
    (forall j u, nth_error us j = Some u ->
      exists sp, nth_error (H1Joint.spans_of a (ilens us)) j = Some sp /\
        a <= fst sp /\ snd sp <= b /\ snd sp - fst sp = length u /\
        firstn (length u) (skipn (fst sp) (c_all k)) = u /\
        firstn (length u) (skipn (fst sp) (s_out s)) = u).
```

也就是：在组的区间 `(a, b)` 内，`s_said` 的每条响应都有自己的区间；区间按写出顺序排列、互不重叠、都不为空；它们恰好铺满 `(a, b)`；每个区间上的字节确实就是那条响应的文本——在服务器写出的流里和客户端已收到的流里是**同一个区间**。

按候选自己的访问器再说一遍（`group_inst_count`）：用 `tagged i` 把这些区间标上组号之后，`RHccI.inst_at` 取回的正是这些区间，条数等于组里响应的条数，别的序号取回空表，并且整体满足 `Seq`。标签不是本轮挑的，就是组自己的序号。

## 4. 判定表

| 命题 | 判定 | 依据 |
| --- | --- | --- |
| 组内每条响应都有自己的字节区间 | YES | `resp_instance_spans` |
| 这些区间互不重叠、非空、按写出顺序 | YES | `spans_of_seq` ＋ `H1Joint.spans_of_excl` |
| 区间上的字节在两端流里是同一段 | YES | `resp_instance_spans` 后两个合取项 |
| 区间条数＝组内响应条数（F152 留下的问题） | YES | `group_inst_count` |
| `ig` 作为整条连接的列表（跨组拼接、连接级响应标 `None`） | 未完成（HS459） | 本文只处理单个组，不作整条连接的断言 |
| `ic`（客户端响应记录的区间） | 未开始（HS460） | — |

## 5. 本轮四问

1. **从 HF 协议执行本身新增证明了什么？** 从 `HSAnswer.RespSpan`（HF 的组区间）出发，证明了组内每条响应都有自己的字节区间，而且这个划分就是 `HFDuplex.Wrote` 已经做的划分；区间按序、不重叠、非空、铺满整组，且区间上的字节在服务器写出流与客户端接收流里是同一段。
2. **消除了 HCC 的哪一项具体证明义务？** 消除了响应侧投影的前置障碍：候选按响应实例计数，而此前 HS 只有组级区间（HS-F96 明确登记为缺口，SD-II F152 同指）。现在 `RHccI.inst_at` 能取回正确条数与顺序的区间。这还不是 `LRespI`，`LRespI` 要等 `ig`（HS459）与 `ic`（HS460）都投完。
3. **是否改变了任何安全命题的 YES/NO/OPEN 判定？** 没有改变任何安全命题的判定。改变的是一项**能力判定**：「组内单个响应有没有自己的区间」从 NO 变为 YES。这一点应当如实记：本轮是基础设施，不是安全结论。
4. **距离协议自身的 HCC 安全判定还剩哪些直接障碍？** (a) 把单组的实例区间拼成整条连接的 `ig`，并单独处理连接级响应（标 `None`，不能当成某个请求的响应）与那些需要 `Steady`／`Framings` 前提的组；(b) 客户端侧 `ic`（HS460），必须来自客户端真实读取事件，不能把 `c_got` 无条件当成已完成的读取；(c) `ObsWF` 与 `Known`（HS461–462）；(d) 完整性与两组回归（HS463–465）。另外 (e) 请求侧仍欠部分读取时的 `ip`（HS457 剩余）。
