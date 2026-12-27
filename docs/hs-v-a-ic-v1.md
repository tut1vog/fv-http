# HS-V-A：客户端的响应记录与它读到的区间（HS460）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjIc HSProjIg HSProjReq HSProjResp HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1444 -->

新文件 `theories/HSProjIc.v`，5 条，无公理、无 `Admitted`。

## 1. 记录本身不等于已完成的读取

`ic` 是响应的写方一侧：客户端取到的每条响应一条，按取到的顺序，各带它记在哪个请求名下、以及它读了哪一段字节。记录本身在 `c_got` 里，但**一条记录本身并不等于一次已完成的读取**，所以本文不把它当成已完成的读取。

区间来自客户端**已经越过**的那些组：在 `i < c_owner k` 与 `i < s_done s`（加上 HF 层的 `HFMulti.Steady`、`HSRefuse.HeadKnown`、`reads`）之下，`HSParse.resp_span_parsed` 给出该组的字节位于 `c_all` 里、在未读尾巴 `c_in` 之前，并且服务器写出的那些响应**逐条按序**就是客户端记在第 `i` 个请求名下的那些（`HFDuplex.SentAs`——客户端读到的样子，不是相等，见 `HSRead.sent_as_not_eq`）。

所以客户端对请求 `i` 的第 `j` 条记录，拿的就是 HS458 给出的该组第 `j` 条实例区间，和服务器那一侧是同一个区间。

## 2. 主定理

`group_records_spans`（前提：`HFConn.JRun`、`HeadKnown`、`Steady`、`reads`、`i < c_owner k`、`i < s_done s`）给出：

- `Seq sps`：区间不重叠、非空；
- `length sps = length ws = length (got_of i (c_got k))`：三者条数一致——服务器写了几条、有几个区间、客户端记了几条；
- `recs_at (tagged_ic i sps) i = inst_at (tagged i sps) i`：两侧携带同一张区间表；
- `Prefix (recs_at …) (inst_at …)`：`RHccI.LRespI` 要的前缀条件；
- 别的序号两侧都取回空表；
- 每条区间上：服务器那条响应 `r`、客户端记下的 `r'`、`SentAs r r'`、`RspText` 给出 `r` 的文本 `u`、区间长度等于 `length u`、**区间在未读尾巴开始之前结束**（`snd sp + length (c_in k) <= length (c_all k)`，所以这是一次真的发生过的读取，不是待决的）、并且区间上的字节在 `c_all k` 与 `s_out s` 里都是 `u`。

`group_lrespi_at` 把其中两条单独挑出来，正是 `RHccI.LRespI` 在该序号上要的两个合取项（前缀，以及「写方已经往后走」时的相等）。

## 3. 明确没有做的事

| 项 | 状态 |
| --- | --- |
| 正在进行中的那一组 | 未覆盖。前提要求 `i < c_owner k` 且 `i < s_done s`，即两侧都已完成 |
| 整条连接的 `ic`（跨组拼接） | 未做。本文只给单组，和 HS459 的 `ig` 拼起来是 HS461–462 的事 |
| `RHccI.LRespI` 本身 | 未证。它对客户端写过的每个请求量化，要整条连接的两张表 |
| 连接级记录（客户端把响应记在连接上而非某个请求上） | 未处理，HS462 |
| 前提可满足性（非空见证） | 欠着。前提集与 `HSSpan.hs_conn_span` 用的是同一套，但本轮没给具体见证，留给 HS464 |

## 4. 本轮四问

1. **从 HF 协议执行本身新增证明了什么？** 对两侧都已完成的响应组，证明了客户端的记录与服务器写出的响应实例携带**同一张区间表**，条数一致、逐条对应（`SentAs`），且每个区间都在客户端的未读尾巴之前结束——也就是这些读取确实发生过。
2. **消除了 HCC 的哪一项具体证明义务？** 消除了 `RHccI.LRespI` 在**单个已完成组**上的两个合取项（`group_lrespi_at`）。整条连接的 `LRespI` 尚未证，因为它要整条连接的 `ig` 与 `ic` 两张表。
3. **是否改变了任何安全命题的 YES/NO/OPEN 判定？** 没有改变整体安全判定。这一轮第一次给出了响应归属在**字节区间层面**的双向一致（此前 HS 的响应归属结论停在记录层面，如 `HSAnswer.RespExact`），但只在单组上。
4. **距离协议自身的 HCC 安全判定还剩哪些直接障碍？** (a) 把单组的 `ig`／`ic` 拼成整条连接的两张表，并证 `RHccI.LRespI`；(b) 连接级响应与记录（HS462）；(c) `ObsWF`、`Known`（HS461–462）；(d) 完整性与两组回归，含非空见证（HS463–465）；(e) 请求侧部分读取时的 `ip`（HS457 剩余）。

## 整改（HS-V-B，F208）

本文的 `group_records_spans` 给出的是：两侧在已完成的组上携带**同一张**区间表、三个条数一致、区间在未读尾巴之前结束。它**没有**给出这一次客户端读取实际消费的起点和终点——那张区间表是从服务器那一侧算出来的（`HSProjConn.ic_of` 只接受 `ig`）。用户把这一条列为 F208、最高优先级：客户端区间必须由客户端实际读取事件独立得到。整改归 HS468–HS470，用 `SORead.cpos`、`SORead.jlab`、`SORead.STRun`、`SORead.recs` 与 `SOResp.InstAttribRV`、`SOResp.inst_attrib_rv` 重建，其中 `jlab` 已经按客户端转换前后的消费位置生成实际读取区间；先在现有受限域上证明事件投影与现结果相等，以保住已完成的证明。
