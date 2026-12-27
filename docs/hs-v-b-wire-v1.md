# HS-V-B：HS490 的条件安全定理（装配完成）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1657 -->

前六轮把 HS490 拆成了四块：运行两侧的请求视图一致（HS483–HS484）、HCC v1 的单连接判定归约到响应视图（HS487–HS489）、表给定时的判定（`safe_from_tables`）、运行的组数据（`group_data`）。本轮把后两块接上，给出 HS490 要的条件安全定理。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`theories/HSSafe4.v` 的 `run_hcc1_safe`：在 HS485–HS486 那一类运行上（`SORead.STRun` 与 `HFConn.JRun` 同时成立，写方知道自己写过的头、每条响应都有分帧判定、客户端在读、服务器没有半条读取、第 `n` 条响应有区间、恰好 `S n` 条响应已写出且客户端拥有这些位置），再加上本轮定下的域条件，HCC v1 判这条连接 `Safe`：

```
exists o' wv rv,
  RHccI.iw o' = Some (map (vrow (qvf cx g)) (iw_of k)) /\
  RHccI.ir o' = map (vrow (qvf cx g)) (ir_of k s) /\
  HCCv1.Safe (one o' [] rend [] wv rv)
```

`run_normal_safe` 把域条件收成一个谓词 `Normal`，读作 HS490 要的形状：**在 HF 的每一条执行上，只要那条连接是正常的，HCC v1 就判这份观察安全**。

按 HS-V-B 评审（F214–F216），这句话要照字面读，不能扩大：结论是**参数化请求视图上、满足所列条件的已覆盖响应组观察安全**，不是「整条连接安全」。三处限制写在这里：

- **请求视图是参数化的**（F214）。内容起点 `qs` 由外部函数 `g` 给出，两侧用同一个 `g`，所以「同一个请求值给出同一个起点」是定义带来的，不是从字节流证出来的。从客户端实际写出与服务器实际解析分别得到起点并证明一致，是 HS491–HS493。
- **连接结束标志是参数化的**（F215）。`rend` 是任意布尔值，两侧共用。`rclose` 表示哪一种事实（发送方决定关闭、接收方读后决定关闭、连接实际结束、消息在连接上的最终位置）要由 SD-II 的冻结解释定下，再从各自的运行数据推出，是 HS494–HS495。
- **覆盖范围是已完成的响应组**（F216）。`Normal` 没有要求 `c_left k = []`、`s_pre s = []`，也没有要求请求读取表无遗漏；`conn_projection_gs` 对已组合出的实例统一用 `Some i` 标签，陈述里没有要求对应位置都是 `Took`，也没有导出 `IgTagOk`。因此结论覆盖的是所列条件下已经覆盖到的那些响应组，不是连接上发生过的一切。补证或调整适用域是 HS496–HS498。


接线本身新增的事实有三件，都是关于运行自己的数据的：

- **标号对得上**（`conn_projection_gs`、`in_inst_at`、`in_recs_at`、`recs_at_in`）。`HSProjSeq.conn_projection_ev` 不导出它用过的分组，`conn_projection_gs` 是同一个构造，额外导出「第 `j` 组的区间正是客户端为第 `j` 个请求记下的读取」。有了它，一个区间落在第 `i` 组，就等于它在观察里带着标号 `Some i`；区间依次排开给出标号唯一（`HSAsm.seq_nodup`、`HSAsm.tag_unique`），于是两侧说的是同一个请求。
- **方法相符**。写方一侧用 `HSProjReq.ir_of_faithful` 与 `HFConn.conn_requests`：服务器读出的第 `j` 个请求与客户端发出的第 `j` 个请求 `SpRun.req_sim`，方法分量无条件相等。读方一侧 `iw_of` 的值与 `c_sent` 同源，直接相等。两侧的请求视图的方法分量因此都等于那一组响应的分帧方法（`HSQview.qv_faithful`）。
- **两张表相等**（`f2_both`、`f2_rv`、`forall2_map_same`）。每一组的两列响应按位置 `HFDuplex.SentAs`（`HFMulti.conn_responses`），再加上客户端拿到了内容的全部，`HSRok.sent_rv_eq` 给出两个组件对每条响应持有同一个视图，`HSAsm.gtable_ext` 于是给出两张表是同一个列表。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`HSHcc1.one_safe` 的十四项**在一条具体的运行上**全部消除。本轮之前，`safe_from_tables` 已经把十四项换成了关于表的条件，但那些条件还没有在运行上验证；本轮把每一条都从运行自己的数据上证了出来：区间与写方实例一致（`conn_projection_gs`）、每组响应条数等于区间条数、每组非空、分帧判定给出边界（域条件 `Framed`）、两侧视图的方法相符、两张表相等（域条件 `FullRead` 加 `SentAs`）、读方表的区间正是读方自己记下的读取。`run_hcc1_safe` 的结论不再是等价式，而是 `HCCv1.Safe`。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

是。`∀e∈𝓔_HF, Safe_HCCv1(α(e))` 在 `Normal` 这个域上从 OPEN 变为 **YES**：HS-V 第一次有了「协议执行本身在 HCC v1 下被判安全」的定理，而不是归约或等价式。整个 `𝓔_HF` 上的判定仍然 OPEN——`Normal` 是一个真子集，下面逐条说它排除了什么，以及每一条的消除计划。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

就是 `Normal` 的五个限制，按消除难度排列：

1. **`Framed`**：每条响应的分帧判定必须给出内容边界。`RResolve` 的 `KSwitch`（协议升级）与 `KFault`（分帧冲突）没有对应的 `bnd`，所以这两类连接不在域内。前者要 HCC v1 对升级后的连接说话（R-V-17 已登记），后者本来就是走私的来源，要的是 `Viol` 一侧的定理而不是 `Safe`。
2. **`FullRead`**：客户端必须拿到每条响应内容的全部。内容不完整时 `HSRok.sentas_bnd_nolen` 说明两侧仍然在种类、方法、角色、关闭上相符，只有按计数分帧的 `rbnd` 可能不同；这是否构成候选误判要交还 SD-II（已在 HS-V-B 的前一轮报告里提出）。
3. **`NoPartial`**、**第 `n` 条响应有区间**：服务器半条读取时的 `ip`、以及 `Refused` 读取侧三情形的投影仍然 OPEN（R-V-12、R-V-13）。
4. **值正规性 `QN`**：字段值里没有连续 SP。HS483–HS484 把它降到了「客户端一侧无 SP」这一档，彻底消除要的是 G3 那条核心命题（被 `Spec.strict` 接受的字节，任何 profile 读出的请求都相同），尚未证出。
5. **目标身份确定 `TargetDet`**：`Safe` 要求视图完整，完整性包含目标分量，所以这一条是 `Safe` 一侧固有的（SD-II-S-FINAL 的 F208 说明：`¬Viol` 不需要它，`Safe` 需要）。按 F208，这里没有给 `¬Viol` 的分支加这个前提。

## HS490 验收标准的五点

**(1) `Normal` 的清单明确、可满足。** 十二个合取项全部写在 `theories/HSSafe4.v` 的 `Normal` 里，每一项都是 HF 自己的谓词或本文件定义在运行数据上的谓词（`Framed`、`FullRead`）。可满足性：HS-V-A 的流水线见证（`HSPipe`、`HSGroups`）就是这样的连接——服务器按顺序读出若干个完整请求、为每个请求写出一条有内容边界的响应、客户端把它们读全。`Framed` 对一切 `KLen`／`KChunked`／`KNone`（含 `KEof` 之外的常规情形）的响应成立，`FullRead` 对读完的客户端成立，其余各项都是 HS485–HS486 那一类运行本来就有的。（按 F211 要交付的 `exists e o, HFExecution e /\ Projects e o /\ HCCv1.Safe o` 形式的存在性见证，是 HS476–HS480 的任务，仍未开工。）

**(2) `Normal` 不含任何待证的 HCC 一致性要求。** 十二项里没有 `HCCI`、`HCCIx`、`StrictAttrib`、`GotInv`、`FileOk`、`Safe` 或 HCC v1 的任何条件；候选的判断 `RHccI.HCCI qok` 是从 HF 的执行推出来的（`conn_projection_gs` 经 `HSProjConn.proj_align`／`proj_sem`，再经 HS483–HS484 的 `HSOne.hcci_qviews`），不是假设的。

**(3) 投影忠实。** `run_hcc1_safe` 的结论连同投影一起给出：`RHccI.iw o' = Some (map (vrow (qvf cx g)) (iw_of k))` 与 `RHccI.ir o' = map (vrow (qvf cx g)) (ir_of k s)`，即写方视图逐条取自客户端实际发出的请求（`c_sent`）、读方视图逐条取自服务器实际读出的请求（`s_log` 的 `Took`），区间取自实际的写入与读取位置。响应侧的两张表也都取自实际事件：`dat_of` 的响应是服务器为该请求决定的那些（`s_said`），`datr_of` 的是客户端实际记下的那些（`c_got`）；两者相等是证出来的，不是定义的。三项不可妥协要求因此都满足：没有用任何候选谓词的成立作为生成观察的依据，用的全是实际执行事件，也没有为了得到 YES 而改动 HCC——`Normal` 的每一条都写在运行数据上，可以逐条检验它排除了哪些执行。

**(4) 对任意有限长度成立。** 定理对任意 `n` 成立，连接上有 `S n` 对请求与响应；`rend` 也是任意的，即对写方自己的任何结束决定都成立。证明里没有对长度的上界，分组是按运行的 `s_done` 归纳建起来的（`HSProjSeq.gs_build`）。

**(5) 每个未覆盖条件都有消除计划。** 见上面第 4 问的五条，每条都指到了具体的下一步或已登记的局限编号。

## 这一轮的结果（`theories/HSSafe4.v` 9 条）

`conn_projection_gs`、`in_inst_at`、`in_recs_at`、`recs_at_in`、`forall2_map_same`、`f2_both`、`f2_rv`、`run_hcc1_safe`、`run_normal_safe`。

## 下一步

HS476–HS480 第二组：完整单请求与双请求流水线上的 `Safe` 见证（按 F211 交付存在性形式）、`idle_crosses` 的判定、HS274 见证的 `Viol`、目标不可确定时的 Gap。
