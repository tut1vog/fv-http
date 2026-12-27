# HS-V-C：两条见证进入执行域（HS531–HS535）

**文件**：`theories/HSDomRun.v`（17 条）。**任务**：把 HS478（零前缀）与 HS516（单请求前缀）两条运行放进执行域，并把域、投影与裁决写进同一条定理。

## 为什么要先做这件事

`HSPrefix.tail_safe` 是观察层的定理：给定五项条件，HCC v1 的裁决等价于两端视图的七项。到上一批为止，这两条运行只知道属于 `HSHccFix.ExecBase`（`HSAfter.after_exec_base`），而 HS478 的运行甚至只有 `SORead.STRun`——没有服务器状态序列，也就谈不上 RFC 义务。本批把两条运行都重建为 `HSClose.JPathG` 路径，路径自己带着经过的服务器状态表，于是更强的归属可以读出来。

## 归属

- `after_path`、`idle_path`：两条运行都是 `JPathG AnyStep RefusalStep` 路径。
- `after_exec_rfc`、`idle_exec_rfc`：两条都在 `HSHccFix.ExecRfc` 里。
- `after_dom_both`、`idle_dom_both`：两条都在 `HSBoth.DomBoth` 里——`ExecRfc` 加两端都在 `HFContext.Should`。这正是未决主命题所在的域。

**这里的 `RefusalStep` 要说清楚它的分量**：`HFLimits.RefusalEntry` 只约束 `Refused` 条目，而这两条运行记录的只有 `Took` 与 `Idled`。所以 `refusal_took`、`refusal_idled` 给出的是这项义务的**平凡情形**，不是「会拒绝的服务器把拒绝的框定写对了」的证据。`HFLimits.LimitsOk` 同理：`HFMultiEx.origin_idle` 不声明任何限制，用的是 `HFLimits.no_limits_ok`。

## HS-F231：标签、状态与视图从各自状态读出

整改的是「观察里的数据仍是手写常量」这一条。本批把除区间以外的部分都接回两侧自己的状态：

- **标签**：`tag_at` 从服务器自己的日志读——`Took` 条目的那一组答复该位置上的请求，其他条目的那一组不答复任何请求。`tags_srv s` 是整条日志的标签表。`tags_srv_tagok` 是一条**一般定理**：只要一张表的标签是服务器自己的，它就满足候选对标签的要求 `HSProjNone.IgTagOk`。`after_ig_tags`、`idle_ig_tags` 说明两条运行的 `ig` 标签恰是 `tags_srv`，推论给出 `IgTagOk`。
- **状态**：`after_responses_from_sides` 说明 `sts_after` 的状态是服务器自己那几组响应（`HFServerConn.s_said`）的 `rsp_status`，而客户端归档的响应（`c_got`）与服务器写出的那几条是同一批。
- **视图里的结束决定**：`after_views_from_sides` 把两侧视图的 `rend` 换成各自的函数——服务器用 `HSEnd.said_rclose` 算自己的写状态，客户端用 `HSEnd.got_rclose` 算自己的归档——结果与原来的常量视图**相同**。
- **方法**：`after_methods_from_client` 说明视图里的方法是客户端自己发出的那条请求的方法。

**仍未接回的是区间**：`HSAfter.oafter` 与 `HSSafe6.oidle` 里的 `sp200`、`sp408` 等区间还是常量，只通过 `HSAfter.after_iw`／`after_ir`／`after_ic` 与运行相连。要把服务器那几组响应在 `s_out` 上的区间布局也独立地算出来，需要一个允许连接级分组（标签为 `None`）的 `HSProjIg.IgSpec`，现有的那条明确排除 `None`。这项义务连同 HS-F228 的投影契约一起留给下一批。

## HS535：域、五项义务与裁决写在一起

`dom_both_after`（`i = 1`）与 `dom_both_idle`（`i = 0`）各自断言：运行在 `DomBoth` 里，`Resolves0`、`HCCI qok (strip o c)`、`StatOK`、`FinalOK`、`RResp5.Agree` 五项都成立，HCC v1 的裁决是 `Safe`，因而不是 `Viol`（由 `HCCv1.verdicts_disjoint`）。

零前缀那条里 `FinalOK` 与「更早响应状态已知」都是空条件，这也正是它从前看不出例外代价的原因。

## 五项证明义务的当前判定

按评审第三节第二组的表，**在这两条具体运行上**：

| 证明义务 | 两条见证 | `DomBoth` 全域 |
|---|---|---|
| `Resolves0` | YES | OPEN |
| `HCCI qok (strip o c)` | YES | OPEN |
| `StatOK` | YES | OPEN |
| `FinalOK` | YES | OPEN |
| `Agree` | YES（`after_agree`，由 `HSAfter.after_cons` 取出） | OPEN |

右列仍是 OPEN：本批只把左列钉死，没有从域的定义推出任何一项。差的东西很具体——从任意 `DomBoth` 执行取出满足 `OneTail` 的那条连接级响应，并证明它的归档满足 `Resolves0`。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

两条运行属于 `ExecRfc` 与 `DomBoth`（`after_exec_rfc`、`after_dom_both`、`idle_exec_rfc`、`idle_dom_both`），这是关于 HF 执行本身的；`tags_srv_tagok` 是关于服务器日志与候选标签要求的一般事实，对任意服务器状态与任意表成立。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除了「这两条运行的域归属未知」这一项，于是 `tail_safe` 的五项条件第一次与 `DomBoth` 写在同一条定理里；并部分消除了 HS-F231——标签、状态、两侧视图的结束决定与方法都不再是常量。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变已登记的判定。新增两条事实：`DomBoth` 里存在带连接级 408 的执行被 HCC v1 判为安全（`dom_both_after`、`dom_both_idle`），所以「`DomBoth` 全部非 `Viol`」至少在这两条上成立。主命题仍是 OPEN。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **`DomBoth → ∀e, ¬Viol`**：五项义务的全域版本全部 OPEN，顺序上先要 `Resolves0`。
2. 区间布局的独立构造（HS-F231 的余下部分），需要一个允许 `None` 标签的 `IgSpec`。
3. HS-F228：独立构造的两侧投影能否满足 `HSBoth.ProjObs`（正常连接那一侧）。
4. F217 余下的一半（`SentAs` 的前缀性）。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1858 -->
