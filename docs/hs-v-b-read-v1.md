# HS-V-B 第二轮：客户端的区间由客户端自己给出（HS468–HS470，F208）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjMeet HSProjNone HSProjRead HSProjReq HSProjResp HSProjWf HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1492 -->

F208 是用户在 HS-V-A 评审里定的最高优先级：客户端的区间必须由客户端实际读取事件独立得到，而不是从服务器那一侧算出来。本轮做完了它的主体。两个新文件：`theories/HSProjRead.v`（5 条）与 `theories/HSProjMeet.v`（5 条），无公理、无 `Admitted`。

## 1. 问题

HS463 的 `HSProjConn.ic_of` 只接受 `ig` 作为输入，于是 `RHccI.recs_at (ic o) i = RHccI.inst_at (ig o) i` 由构造保证。它不是弱证据，是没有证据：读取这一侧根本没有进入过输入。候选要比较的是两个组件各自的观察，这样做等于只有一个组件。

## 2. 读取这一侧，从读取事件来

仓库里已经有现成的事件模型，用户也指了路：`SORead.cpos` 是客户端已消费的字节数，`SORead.jlab` 在每一步上记下这一步新增的记录属于哪个请求，以及该步前后的 `cpos`——也就是这一次读取**实际消费的区间**；`SORead.STRun` 是带事件表的运行，与 `HFMulti.Steady` 等价（`SORead.strun_steady`、`SORead.steady_strun`）。

- `ic_ev l` 把事件表直接变成观察的 `ic`：标签是记录所属的请求，区间是该步的 `cpos` 前后。
- `ic_ev_recs`：观察在请求 `i` 名下的记录，就是运行在 `i` 名下的记录事件，一条对一条、一段对一段。
- `ic_ev_labels`：标签序列就是客户端自己的归档序列 `c_got`（经 `SOResp.recs_got`）。
- `ic_ev_count`：每个请求名下的条数与 `HFMulti.got_of` 一致。

## 3. HS469：只用客户端的事件能证到什么

`ic_ev_spec`：对每个 `i < c_owner k`，存在服务器在该组写出的响应表 `ws`，使得

- 该请求名下的记录条数等于 `length ws`；
- 每段区间非空（`fst sp < snd sp`），且 `snd sp <= length (c_all k)`——落在客户端已经收到的字节之内；
- 后一段不早于前一段结束（`SOResp.rv_increasing`）。

这些正是 HS463 从服务器那一侧拿来的性质，现在从读取这一侧证出来。依据是 `SOResp.inst_attrib_rv`：它给出每条记录对应的 `SOResp.Piece`，即该组文本被逐条响应切开后的第 `n` 块，区间是 `length v0 + length p` 到 `length v0 + length p + length t`。

## 4. HS470：两侧相遇

`ic_meets_group`：在同一条完成的组上（`HSAnswer.RespSpan k s i a b`，`i < c_owner k`，`i < s_done s`），存在该组的文本切分 `us`，使得

```
RHccI.recs_at (ic_ev l) i = H1Joint.spans_of a (ilens us)   且   a + list_sum (ilens us) = b
```

也就是说，客户端实际消费的那些区间，正好是该组文本按响应切开后的那些区间，起点是组的起点、终点是组的终点。关键的一步是 `piece_chunks`：`SOResp.Piece` 的第 `n` 块就是 `HSProjResp.wrote_chunks` 的第 `n` 段文本，它之前的块就是它之前的那些段。证明靠 `HFMulti.rsp_text_unique` 逐段消去，中间响应不可能是以连接关闭定界的（`byclose_not_interim`：1xx 没有内容，而 `HFOctets.ByClose` 要求 `no_body` 为假）。

两侧的对齐（同一个请求、同一组 `ws`、同一段前缀 `v0`、同一段文本 `w`）是证出来的，不是设出来的：`v0` 由 `HFMulti.gtexts_unique` 从两个 `GTexts` 得出，`w` 由 `HFMulti.wrote_unique` 从两段都是 `c_all k` 的同一位置的前缀得出。

## 5. 还差什么

`ic_meets_group` 给出的是「存在一种切分」。要把它接到 HS459 构造的 `ig` 上，还需要切分的唯一性（同一段文本、同一组响应的两种切分相等），这是 HS471–HS472 的事。在那之前，本轮的结论是：**读取这一侧已经是独立的**，并且它与写出这一侧在同一条完成的组上确实重合。

## 6. 本轮四问

1. **从 HF 协议执行本身新增证明了什么？** 客户端在每个请求名下记录的条数、区间非空性、顺序、以及区间落在已收字节之内，全部只从客户端自己的读取事件证出（`ic_ev_spec`）；并且这些区间就是服务器该组文本按响应切开的区间（`ic_meets_group`）。
2. **消除了 HCC 的哪一项具体证明义务？** 消除了 F208 登记的那一项：`RHccI.LRespI` 所比较的两侧记录表，现在一侧来自服务器的写出事件、一侧来自客户端的读取事件，不再是同一批区间的两次使用。
3. **是否改变了任何安全命题的 YES/NO/OPEN 判定？** 「客户端区间由实际读取得到」从 NO 变为 YES（完成的组上）。「两侧独立产生的观察相等」仍是部分：相遇已证，接到 HS459 的 `ig` 还差切分唯一性（HS471–HS472）。
4. **距离协议自身的 HCC 安全判定还剩哪些直接障碍？** 切分唯一性与到 `ig` 的对接（HS471–HS472）；单连接执行进入 HCC v1 观察类型的装配（HS473）；请求与响应语义视图接入 `RField5.qview`、`RResp5.rview`（HS474–HS475）；五条回归（HS476–HS480）；任意有限长度正常连接的通用判定（HS481–HS490）。

## 7. 这一轮的结果

`theories/HSProjRead.v`：`recs_at_ev`、`ic_ev_recs`、`ic_ev_labels`、`ic_ev_count`、`ic_ev_spec`。

`theories/HSProjMeet.v`：`byclose_not_interim`、`piece_chunks`、`ilens_firstn`、`firstn_vgroups`、`ic_meets_group`。
