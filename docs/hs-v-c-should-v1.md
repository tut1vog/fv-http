# HS-V-C：冻结 SHOULD 域上两级归属的前提与范围（HS511–HS515）

> **本报告已按 HS-F222、HS-F223、HS-F225 的评审意见更正。** 原先写的「严格归属由 OPEN 转 YES」「两级归属在整个域上无条件成立」「违反只可能出在非正常连接上」三条结论都已撤回，理由见下文与 [`hs-v-c-fix-v1.md`](hs-v-c-fix-v1.md)。

**文件**：`theories/HSShould.v`（9 条）。**任务**：十二格里唯一空着的 `DomShould → forall e, ~ Viol(pi(e))`。本轮做的是**正面的那一半**：这个域在「两端对 HEAD 一致」这个前提下能给出什么。**本轮没有关闭那一格，也没有改变任何一格的判定。**

## 从「不漂移的路径」到「每步都保留的运行」

`HSFixed.DomKeep` 对每个客户端步骤要求 `HSClose.NoDriftStep`。顺着现成的桥接走：`HSClose.jpathg_jpathd` 把这样的路径变成 `HSLimit.JPathD`，`HSLimit.jpathd_jrund` 变成 `HSIdle.JRunD`，再由 `HSIdle.jrunk_jrund_iff` 变成 `HSIdle.JRunK`——**每个客户端步骤都保留**（`dom_keep_jrund`、`dom_keep_jrunk`）。

这里值得单独记一句：`HSIdle.Keeps` 比 `~ HSIdle.Drifts` 强（`keeps_nodrift` 只有一个方向），但在 `HFClientConn.KStep` 的十个构造子上两者重合——唯一可能丢掉未记录输入的步骤是 `K_extra`，而它的结果状态恰好就是 `Drifts` 的形状。所以域对客户端的要求虽然写成「不漂移」，拿到的却是「保留」。

## HS512：序号一级的归属（已有结果，非本轮新增）

`HSJudge.dom_keep_framings_strict`：`DomKeep` ＋ `HFMulti.Framings` ⟹ `HSParse.StrictAttrib`——**客户端在序号 i 上归档的每条响应，都是服务器在同一序号上决定的那条**（`RespDecided`），客户端读到的是它的前缀（`SentAs`）。这正是 HS274 的运行上失效的那条性质。`HSJudge.dom_should_framings_strict` 是它在冻结域上的推论。

**这两条仓库里早已有了**（HS-F222）。本轮原先在 `theories/HSShould.v` 里重复证了一遍，现已删除，改为直接调用 `HSJudge` 的版本。

**与 HS-IV 的关系。** HS-IV-P 把这条性质在 `DomKeep`／`DomShould` 上记为 OPEN（HS-F151），指的是**不带前提**的 `DomKeep → StrictAttrib`。带 `Framings` 前提的版本一直成立，所以这一格的判定没有变化：

| 命题 | 判定 |
| --- | --- |
| `DomKeep ∧ Framings → StrictAttrib` | YES（已有，`HSJudge.dom_keep_framings_strict`） |
| `DomShould ∧ Framings → StrictAttrib` | YES（已有，`HSJudge.dom_should_framings_strict`） |
| `DomKeep → StrictAttrib` | OPEN |
| `DomShould → StrictAttrib` | OPEN |

而且这个前提**不可能**由域提供：`HSBoth.dom_should_framings_no` 用 `HSClose.idle_head_witness` 证明了 `DomShould` 推不出 `Framings`（HS-F223）。

## HS513：区间一级的归属（本轮的新结果）

`dom_keep_rv`：`DomKeep` ＋ `Framings` ＋ 客户端仍在读（`reads`）⟹ 存在该运行的一个标注 `l`，使 `SOResp.InstAttribRV` 成立——**序号 i 名下的记录就是第 i 组的那些响应，一条一条按组内位置排好**（`SOResp.Piece`），每条记录的起止偏移等于该响应在两端都见到的那段字节里的位置，条数也相等。

这是 SD-II-O 的结论（`SONs.jrunk_rv`）第一次被搬到 HS 的冻结域上。它不要求连接被覆盖、不要求日志已全部答复、不要求完整读取，也不用到候选自身的任何判断。

**适用范围要按 `SOResp.InstAttribRV` 自己的量化读**（HS-F224）：它从 `forall i, i < c_owner k -> ...` 开始，覆盖的是客户端已经越过的序号，并且要 `Framings` 与 `reads`。当前序号上的部分归档、客户端已经关闭的情形、两端分帧不一致的运行都不在其内，所以不能据此说这个域上的响应实例错位都已排除。

`dom_should_attributes` 把两级归属并成一条。

HS274 的见证不在这个域里，理由和 HS-V-C 上一轮给的一样：它的客户端漂移（`HSLayers.cross_drifts`），而漂移步骤不保留（`cross_not_keeps`）。所以上面两条不是空真。

## HS514：正常连接上的判定

`dom_should_noviol_normal`：`DomShould` ＋ 带标注的稳定运行 ＋ `HSSafe4.Normal` ⟹ 投影被判 `Safe`，因而不是 `Viol`（由 `HCCv1.verdicts_disjoint`）。这条只是把 HS-V-B 的主定理接到域上，没有新证明，但它把那一格的形状交代清楚了。

## 那一格现在缺什么

从两级归属到 HCC v1 自己的一致性，中间要经过组表（`HSSafe4.conn_projection_gs`），而组表的构造需要正常连接那组条件：带标注的稳定运行、`HeadKnown`、`NoPartial`、`HSAnswer.RespSpan`、`S n = s_done s`、`S n <= c_owner k`、标签序号有界。

**这里不能推出「违反只可能出在非正常连接上」**（HS-F225）：`dom_should_noviol_normal` 断言的是「存在一份满足投影等式的观察被判安全」。本轮补上的只有两条定理，按它们实际的陈述读（HS-F228）：

- `HSBoth.normal_proj_hcci`：正常连接上，**每一份满足 `HSBoth.ProjObs` 的观察**都满足 `RHccI.HCCI`。
- `HSBoth.normal_proj_noviol`：再加上两端对各条响应的视图一致（`RResp5.Agree`），该观察不是 `HCCv1.Viol`。

这**不是**「所有符合投影契约的观察四值裁决完全一致」：`Safe` 与 `Gap` 的区分另需完整性条件，两条定理都没有触及。而且 `ProjObs` 的最后一条要求 `RHccI.inst_at (RHccI.ig o) i = RHccI.recs_at (ic_ev l) i`，即服务器按请求序号的响应投影与客户端归档**完全相等**；**服务器侧投影与客户端侧投影各自独立构造出来之后能否满足这条，尚未登记**，这是本契约剩下的义务。含连接级 408 的观察本来就不满足它（末尾序号上 `inst_at = []` 而 `recs_at = [s]`），那类观察必须走 `RResolve.Resolves0` 的消解规则，见 `theories/HSPrefix.v`。

还需要注意一点诚实的保留：`SentAs` 只给前缀（F217 的另一半），所以 `StrictAttrib` 不保证客户端读到的与服务器写出的完全相同；区间一级的 `InstAttribRV` 给的是位置与条数的精确对应。两条合起来排除的是「归档到错误序号」与「区间错位」这两类，不排除「只读到前缀」。

| 域 | `forall e, Safe` | `forall e, ~ Viol` | `exists e, Gap` |
| --- | --- | --- | --- |
| `ExecBase`／`ExecRfc`／`ExecPolicy` | **NO** | **NO** | **YES** |
| `DomShould` | **NO** | OPEN（正常连接上有条件的积极结果：`dom_should_noviol_normal`、`HSBoth.normal_proj_hcci`；其余未判定） | **YES** |

## 四问（已按评审更正）

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`DomKeep` 的路径就是每步保留的运行（`dom_keep_jrunk`），由此在该域上得到区间一级的归属（`dom_keep_rv`、`dom_should_rv`、`dom_should_attributes`）——这是 SD-II-O 的 `InstAttribRV` 第一次用在冻结域上。序号一级的归属不是新增的，沿用 `HSJudge` 的两条已有定理。`cross_not_keeps` 确认 HS274 的见证确实被这个域排除。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

一项也没有完全消除。区间一级的归属把「响应实例在客户端已越过的序号上会不会错位」这项义务在该域上处理掉了，前提是 `Framings` 与 `reads`。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

**没有。** 原报告写「严格归属由 OPEN 转 YES」是错的，已撤回：带 `Framings` 前提的版本早已是 YES，不带前提的仍是 OPEN。十二格不变。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **`DomShould → forall e, ~ Viol`**：唯一空格。`Framings` 失败的运行是必须直接处理的部分（`HSBoth.dom_should_framings_no`），不能再指望从域里导出这个前提。按 HS-F226，也不走「把未答复记录、部分读取、未读字节判为 `ObsWF` 不成立」的路线。
2. F217 余下的一半：`SentAs` 的前缀性只能用 `rsp_sim` 补上（`HSFull.SimRead`），而从 HF 客户端步骤导出它还没做。
3. 真正的双方 SHOULD 域与冻结域的关系（HS-F227），见 `HSBoth.DomBoth`。
4. 任意有限正常请求前缀之后的连接级 408（HS521–HS530）。

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1802 -->
