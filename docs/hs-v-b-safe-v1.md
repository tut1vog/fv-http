# HS-V-B：表给定时的判定与运行的组数据（HS490，装配第三部分）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1648 -->

装配还差两件事：把各项义务合起来（表给定时怎样判安全），以及把表的输入沿运行读出来。本轮做完这两件，剩下的只有把两者接上的簿记。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

**表给定时的判定**（`theories/HSSafe1.v`）。`safe_from_tables`：只要一条连接的观察良构、不记部分读取、写方表存在、每条响应都为某个请求生成、候选在请求视图上的判断成立、区间依次排开、请求视图完整，并且运行给出的两张视图表满足那几条关于自身数据的条件（区间与写方实例一致、每组响应条数等于区间条数、每组非空、分帧判定给出边界、视图的方法与请求视图的方法相符、两张表相等、读方表的区间正是读方自己记下的），HCC v1 就判这条连接 `Safe`。这里的每一条前提都是关于运行自己的数据的，没有一条是候选的条件，也没有一条把候选自己的判断当作前提。

**运行的组数据**（`theories/HSSafe3.v`）。`dat_of` 是写方第 `j` 组的数据：区间的起点与各条响应的文本取自投影自己的组，方法取客户端发出的第 `j` 个请求的方法，响应取服务器为它决定的那些；`datr_of` 是读方的：同样的区间与方法，响应取客户端自己记下的那些。两者都不看候选。`group_data` 给出装配要的那一条事实：在 HS485–HS486 那一类运行上，每一组的响应条数等于区间条数、至少有一条响应，而且两个组件的响应列表按位置两两 `HFDuplex.SentAs`——最后这一条是 HF 自己的（`HFMulti.conn_responses`）。

中间的簿记（`theories/HSSafe2.v`）：`HSProjJoin.ig_of` 的区间正是各组区间顺次接起来（`map_fst_ig_of`），按下标读数据与直接按列表读是一回事（`map_seq_map`、`nth_error_map_seq`、`in_map_seq`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`HSHcc1.one_safe` 的十四项在表给定时**全部**消除：`safe_from_tables` 的结论就是 `HCCv1.Safe`。剩下的不再是候选的义务，而是把 `group_data` 的输出接到 `safe_from_tables` 的前提上的簿记。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

还没有。`safe_from_tables` 是一条蕴含式，它的前提还没有在一条具体运行上验证完；HS490 的条件安全定理要等簿记接上。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

只剩接线，内容是：

- 区间的标号唯一（由 `HSAsm.seq_nodup` 加 `conn_projection_ev` 的「读方记录等于写方实例」），用来把「某个区间属于第 `i` 组」与候选表里的标号 `Some j` 对上，从而得到方法相符；
- 两侧请求的方法相同（由 `HFConn.conn_requests` 的 `SpRun.req_sim`，方法分量无条件相等）；
- 把每组的 `Forall2 SentAs` 加「客户端内容完整」变成「两个组件对每条响应持有同一个视图」（由 PR 792 的 `HSRok.sent_rv_eq`），再用 `HSAsm.gtable_ext` 得到两表相等。

域上的条件也随之定下来：每条响应的分帧判定必须给出边界（`KSwitch`／`KFault` 除外，已登记的局限），客户端必须拿到内容的全部（否则按 `HSRok.sentas_bnd_nolen` 只剩按计数分帧这一处可能不符），加上 HS483–HS484 的值正规性与 F179 的目标身份确定。

## 这一轮的结果（`theories/HSSafe1.v` 2 条、`theories/HSSafe2.v` 7 条、`theories/HSSafe3.v` 1 条）

`last_resp_lastsp`、`safe_from_tables`；`nth_error_seq`、`nth_error_map_seq`、`map_seq_map`、`length_map_seq`、`in_map_seq`、`map_fst_tagged'`、`map_fst_ig_of`；`group_data`。

## 下一步

把 `group_data` 接到 `safe_from_tables` 上，给出 HS490 的条件安全定理。
