# HS-V-A：整条连接的一份观察，以及它何时是完整的（HS463）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjIc HSProjIg HSProjNone HSProjReq HSProjResp HSProjWf HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1466 -->

新文件 `theories/HSProjConn.v`，6 条定理 ＋ 1 个定义，无公理、无 `Admitted`。

## 1. 拼装

零件都齐了：请求区间（HS454–457）、响应实例（HS458）、整条连接的 `ig`（HS459）、客户端记录（HS460）、良构性与 `Known`（HS461）、`None` 标签及其代价（HS462）。本文把它们拼成**一次执行的一份观察**。

- `respspan_gtexts`：把第 `n` 组上的 `HSAnswer.RespSpan` 扩成 `0..n` 组的 `HFMulti.GTexts`（用 `GT_snoc` 把该组自己的 `HFDuplex.Wrote` 接上去）。于是只要 `S n = s_done s` 且没有正在写的组（`s_pre s = []`），HS459 的构造就覆盖了服务器写出的每一组。
- `ic_of`：客户端那一侧从同一张列表读出来——条目保持写出顺序、携带同一批区间。

## 2. 主定理与判定

`conn_projection` 给出观察 `o`（`iw`／`ir` 是请求侧投影、`ip = None`、`ig` 是 HS459 的列表、`ic = ic_of ig`），并证明：`RHccI.ObsWF`、`RHccI.Known`、`HSProjNone.IgTagOk`（每个标签指向服务器真的读到过的请求）、每组的区间条数等于该组响应条数、两侧按序号取回同一张表，以及 **`RHccI.HCCI` 成立**。`conn_projection_safe` 把它读成候选的裁决 `HSHccFix.HSafe`。

这是本研究线第一次在**忠实投影**出来的 HF 执行上拿到候选的正面裁决。

客户端那一侧的忠实性是证出来的，不是设出来的：对每个 `i <= n`，`length (got_of i (c_got k)) = length (recs_at (ic o) i)`，依据是 `HSParse.resp_span_parsed` 的逐条 `HFDuplex.SentAs` 对应。

## 3. 条件，一条都不是摆设

（F213 的整改：下表原来漏了 `conn_projection` 实际要求的五个前提，又把 `s_pre s = []` 写进了前提里，而主定理并不要求它。两处都已改正。）

| 条件 | 为什么必须 |
| --- | --- |
| `HFConn.JRun`、`HSRefuse.HeadKnown`、`HFMulti.Steady`、`HFClientConn.reads`、第 `n` 组上的 `HSAnswer.RespSpan` | 主定理的五个前提：执行本身、HEAD 框架一致、稳态、客户端在读、该组有区间 |
| `S n = s_done s` | 服务器恰好写完了这些组 |
| `S n <= c_owner k` | 客户端已经读完这些组；否则 `ic` 把没读的也算进去 |
| 每个 `i <= n` 的日志项都是 `Took` | 没有 `Idled`、没有 `Refused`。**有一条就会翻向另一边**（HS462：那种观察判 `¬HCCI`，按 SD-II 属 R-III-7 候选误判） |
| `NoPartial s` | 服务器没有读了一半的请求，`ip = None` 才忠实（HS457 的限制） |
| `forall j r, In (j, r) (c_got k) -> j <= n` | **完整性**：客户端没有在覆盖范围之外归档过记录。注意这一条**候选的判定并不需要**——它需要的是「不漏」，因为一份漏掉了客户端记录的观察可能被错判为安全。所以它作为前提写明，HF 层的依据是 `HFClientConn` 不变式里的 `i <= c_owner s`（`ki_owns`），精确推导留待后续 |

不满足其中任何一条的执行，本文不作断言；也没有把任何一类执行悄悄移出域外。

`s_pre s = []` 不是主定理的前提，而是**完整性读法**的条件：尚未进入 `s_said` 的提前响应自成一组（`HSProjFix.pre_group_beyond`：它就在 `vgroups` 的第 `s_done s` 项上），而本文的 `ig` 只覆盖 `0..n`，所以 `s_pre s <> []` 时 `ig` 漏掉了一条已经写出的响应。条件表原先把它和 `S n = s_done s` 并列为前提，是错的。

**F208 的整改（最高优先级，归 HS468–HS470）**：本文的 `ic_of` 只接受 `ig` 作为输入，客户端那一侧的区间是从服务器那一侧算出来的，所以 `recs_at (ic o) i = inst_at (ig o) i` 由构造保证，不是证据。上面「客户端那一侧的忠实性是证出来的」这句话只对**条数**成立（逐条 `HFDuplex.SentAs` 的对应），对**区间**不成立：没有任何前提说这一次客户端读取实际消费的字节恰好就是这段区间。整改按用户指的路线做，用 `SORead.cpos`、`SORead.jlab`、`SORead.STRun`、`SORead.recs` 与 `SOResp.InstAttribRV` 从客户端自己的转换事件独立取出区间，再在现有受限域上证明它与 `ic_of (ig o)` 相等，以保住已完成的证明。在那之前，本文关于 `ic` 的部分只是条件定理的一个分量，不构成「两个组件的观察各自独立」的证据。

## 4. 本轮四问

1. **从 HF 协议执行本身新增证明了什么？** 对一条「所有组都被当作请求读到、都已写完、客户端都已读完、没有部分读取」的连接，忠实投影出的观察满足 `RHccI.ObsWF`、`RHccI.Known`、标签忠实、两侧区间一致，并且 `RHccI.HCCI` 成立；客户端记录条数与服务器写出条数逐组相等也是证出来的。
2. **消除了 HCC 的哪一项具体证明义务？** 消除了「整条连接的 `ig`／`ic` 拼装」与「`RHccI.LRespI` 的全序号形态」这两项，并把 `HCCI` 在该类执行上的判定从 OPEN 变成 YES。
3. **是否改变了任何安全命题的 YES/NO/OPEN 判定？** 改变了一项：「忠实投影的 HF 执行能否被候选判为安全」从 OPEN 变为 YES，限定在上表的条件内（`conn_projection_safe`）。这是 HS-V 第一个正面安全判定，但它只是**一类**执行；有 `Idled`／`Refused` 的执行仍按 HS462 判 `¬HCCI`（候选误判）。
4. **距离协议自身的 HCC 安全判定还剩哪些直接障碍？** (a) 满足上表条件的具体执行见证（HS464）；(b) 差异回归，按 SD-II 的裁决核对 `HFMultiEx.idle_crosses`（HS465）；(c) 部分读取时的 `ip`（HS457 剩余）；(d) `Refused` 组的投影（与 `Idled` 同属标签问题，尚未单独处理）；(e) 候选换到 `HCCv1` 后重新核对（等它合入 main）。
