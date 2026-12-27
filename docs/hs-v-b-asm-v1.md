# HS-V-B：按组造表（HS490，装配第二部分）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1638 -->

上一轮证了一张表走一列区间时的形状（`HSVtab.vtab`）。一条连接的区间是按组来的：第 `i` 组回答第 `i` 个请求，它的区间是该组各条响应文本的 `H1Joint.spans_of`，而结束决定落在最后一组的最后一条响应上。本轮把这个走法写出来（`gtable`），并证出 HCC v1 对这样一张表要的各项。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

本轮仍不取 HF 运行作前提，证的是装配层自身的事实，但其中一条是真正的新结果：**区间互不相同**。HCC v1 要表是区间的函数（`RResp5.FunV`），而两个组件的表都可能把同一个区间映到不同的视图——除非区间两两不同。`seq_nodup` 说明 `RHccI.Seq`（区间依次排开且非空）蕴含 `NoDup`：非空加依次排开，相邻两个的起点严格增，所以不可能相等。有了它，表是函数就与值无关（`tag_unique`、`gtable_fun`）。

其余各项：表的区间正是各组区间顺次接起来（`gtable_spans`）；每个表项是某一组的一个区间、那一组某条响应的视图、以及那一组请求的方法（`one_group_in`、`gtable_in`、`gtable_meth`）；每个视图在分帧判定给出边界处完整（`gtable_full`）；表的区间与写方实例一一覆盖（`gtable_within`、`gtable_onto`）；结束决定只落在最后一组的最后一个区间上（`gtable_close`，用上一轮的 `vtab_close` 与本轮的 `lastsp_app`、`nodup_app_disjoint`）。

**两张表相等。** 两个组件的表只在响应上不同，所以只要它们对每条响应持有同一个视图（上一轮的 `sent_rv_eq` 在内容完整时给出），两张表就是**同一个列表**（`vtab_ext`、`one_group_ext`、`gtable_ext`），于是 `RResp5.Agree rokc` 由表是函数加自反性得到（`gtable_agree`）。这比逐项比较省事，也更强：相符不是巧合，是同一张表。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`ConnFull` 的「每条响应都有视图且完整」、`EndWF` 的全部、`ConnWF` 的「表是函数」与「区间都是写方实例」四项，在装配层上证完，只剩运行要提供的输入。`Agree` 归结为「两个组件对每条响应持有同一个视图」。`ConnWF` 里「视图的方法与请求视图的方法相符」这一项还需要运行提供区间的标号（哪个区间属于哪个请求），本轮只证到「视图的方法就是那一组请求的方法」。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

把 `gtable` 的输入沿运行填上，只剩这一步：每组的起点与各响应文本取自 `HSProjSeq.gs_build`，响应写方取服务器自己的组、读方取客户端自己的 `c_got`，方法取对应请求的方法；两侧按位置两两 `HFDuplex.SentAs` 由 `HFMulti.conn_responses` 给出。要补的中间事实是：区间的标号唯一（由 `seq_nodup` 加 `HSProjJoin.ig_tags`）、每组响应条数等于区间条数（由 `H1Joint.length_spans_of` 与 `HSProjMeet.GroupChunks`）、客户端内容完整（否则按上一轮的 `sentas_bnd_nolen` 只剩按计数分帧这一处可能不符）。

## 这一轮的结果（`theories/HSAsm.v`，23 条）

区间互不相同与函数性：`seq_nodup`、`tag_unique`、`gtable_fun`。一组的表：`nth_error_repeat_some`、`one_group_spans`、`one_group_in`、`one_group_nonempty`。整张表：`gtable_spans`、`gtable_in`、`gtable_within`、`gtable_onto`、`gtable_meth`、`gtable_full`、`gtable_nonempty`。两张表相等与相符：`vtab_ext`、`one_group_ext`、`f2_at`、`gtable_ext`、`gtable_agree`。结束决定：`lastsp_app`、`lastsp_in`、`nodup_app_disjoint`、`gtable_close`。

## 下一步

把 `gtable` 沿运行填上，给出 HS490 的条件安全定理。
