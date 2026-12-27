# HS-V-B：响应视图接到冻结的 HCC v1（HS475）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjRead HSProjReq HSProjResp HSProjWf HSProto HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRview HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1535 -->

HCC v1 把一条响应看成 `RResp5.rview` 的五个分量：状态码、组件认为它答复的那条请求的方法、临时还是最终、该组件所取的内容边界、以及它是否认为连接在这条响应之后结束。本轮从 HF 自己掌握的东西把这个视图建出来（`rv_of`），并把两件事定下来。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

内容边界取自 HF 自己的分帧判定 `HFOctets.rsp_kind`（RFC 9112 §6.3 的条款顺序），不是另立一套：没有正文就是 `NoBody`（`rv_bnd_nobody`），既无 Transfer-Encoding 也无 Content-Length 就是 `ToClose`（`rv_bnd_close`），只有 Content-Length 就是 `Len`，长度取实际正文（`rv_bnd_len`）。由此证明临时响应的边界一定是 `NoBody`（`rv_interim_nobody`），中间两步是 1xx 必然 `Response.no_body` 为真（`interim_no_body`）且必然不是隧道（`interim_not_tunnel`，`Response.interim` 排除 101，CONNECT 的隧道要 2xx）。结束标志只落在服务器端决定所针对的那一条响应上（`rv_close_last`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RResp5.ConnWF` 要求「视图里的方法就是它所答复的那条请求的方法」，这一项由 `rv_meth_qv` 与 HS474 的 `HSQview.qv_of` 对接后消除。`RResp5.EndWF` 要求结束表示唯一（写方的结束视图等于它的结束决定，且只落在末响应上），`rv_close_last` 给出其中的构造部分；还差把它接到整张 `ig` 表的末项上，需要连接一级的装配。`RResp5.rfullc` 在边界可表示时成立（`rv_full`）。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变既有判定。新登记一项局限：`KSwitch`（101 或 CONNECT 的 2xx，连接离开 HTTP/1.1）与 `KFault`（分帧判不出来）这两种情形在 `RResp5.bnd` 里没有对应的值，视图因此不完整，按冻结时的规矩这只给出 `Gap` 的可能，不是 `Viol`。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

两侧视图表 `wv`、`rv` 还要沿整条连接装配起来，并证 `RResp5.ConnWF`、`RResp5.EndWF`、`RResp5.ConnFull`、`RResp5.Agree` 这四项（清单见 HS473 的 `HSHcc1.one_safe`）；请求侧的值类型替换也还没有在执行上落地；之后才是 HS476–HS480 的五组重新判定。

## 这一段差额是什么

HF 的 `HFDuplex.SentAs` 把「服务器决定好的响应」与「它的字节到目前为止拼出的响应」联系起来：版本、状态码、原因短语相同，字段相似，正文是前者的前缀。本轮证明它给出状态码、方法与角色，也就是候选里中继所需的那一部分（`sent_rfwdc`）；但它**不给** `RResp5.rokc`：按计数定界的响应，其边界是实际摆在那里的字节数，所以「决定好的响应」和「已写出的那一段」是同一区间上的两个视图（`sent_not_rokc`，见证是同一条 200 响应与它的空正文前缀）。

这正是用户在 HS-V 三项不可妥协要求里写的那条规矩的形式化内容：不能把服务器的 `s_said` 直接当成已经完整写出的响应字节。本轮没有说 HF 的执行会产生这样一对视图——那要看投影取的是哪一个，这是装配时必须明确选择的事，也是下一轮的义务。

## 这一轮的结果（`theories/HSRview.v`，13 条）

- 视图与忠实性：`rv_faithful`、`rv_close_last`、`rv_role`。
- 边界取自 HF 的分帧判定：`interim_not_tunnel`、`interim_no_body`、`rv_interim_nobody`、`rv_bnd_nobody`、`rv_bnd_close`、`rv_bnd_len`、`rv_full`。
- 与请求视图的方法对接：`rv_meth_qv`。
- 差额：`sent_rfwdc`、`sent_not_rokc`。

## 下一步

把 `wv`、`rv` 沿连接装配，证 `RResp5.ConnWF` 与 `RResp5.EndWF` 的其余分量；装配时必须说明每条响应取的是「决定好的」还是「已写出的」那一个视图，并给出依据。
