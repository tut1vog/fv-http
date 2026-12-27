# HS-V-C：SHOULD 域无条件给出的两级归属（HS511–HS515）

**文件**：`theories/HSShould.v`（9 条）。**任务**：十二格里唯一空着的 `DomShould → forall e, ~ Viol(pi(e))`。本轮做的是**正面的那一半**：这个域不加任何连接条件就能给出什么，从而把「这里若存在违反，它必须长成什么样」收紧。**本轮没有关闭那一格。**

## 从「不漂移的路径」到「每步都保留的运行」

`HSFixed.DomKeep` 对每个客户端步骤要求 `HSClose.NoDriftStep`。顺着现成的桥接走：`HSClose.jpathg_jpathd` 把这样的路径变成 `HSLimit.JPathD`，`HSLimit.jpathd_jrund` 变成 `HSIdle.JRunD`，再由 `HSIdle.jrunk_jrund_iff` 变成 `HSIdle.JRunK`——**每个客户端步骤都保留**（`dom_keep_jrund`、`dom_keep_jrunk`）。

这里值得单独记一句：`HSIdle.Keeps` 比 `~ HSIdle.Drifts` 强（`keeps_nodrift` 只有一个方向），但在 `HFClientConn.KStep` 的十个构造子上两者重合——唯一可能丢掉未记录输入的步骤是 `K_extra`，而它的结果状态恰好就是 `Drifts` 的形状。所以域对客户端的要求虽然写成「不漂移」，拿到的却是「保留」。

## HS512：序号一级的归属，不要求连接正常

`dom_keep_strict`：`DomKeep` ＋ `HFMulti.Framings` ⟹ `HSParse.StrictAttrib`——**客户端在序号 i 上归档的每条响应，都是服务器在同一序号上决定的那条**（`RespDecided`），客户端读到的是它的前缀（`SentAs`）。这正是 HS274 的运行上失效的那条性质。

`dom_should_strict` 是它在冻结域上的推论。

**与 HS-IV 的关系要说清楚。** HS-IV-P 把这条性质在 `DomKeep`／`DomShould` 上记为 OPEN（HS-F151）：`HSFixed.dom_keep_seen_strict` 需要两个额外守卫——`SeenRefusalStep` 与「日志里没有 408 拒绝」。那两个守卫当时是用来**导出** `Framings` 的（经 `path_head_known_seen` ＋ `conn_framings`）。本轮把 `Framings` 当作前提（它在 HS-V 的其他结论里本来就是前提），两个守卫随之不再需要。所以：**严格归属本身不再是这个域上的未决项**；仍未判定的是「`Framings` 在这个域上从哪来」，也就是两端对 HEAD 的一致从什么条件推出。HS-F151 因此从「性质未决」收缩为「前提来源未决」。

## HS513：区间一级的归属，同样不要求连接正常

`dom_keep_rv`：`DomKeep` ＋ `Framings` ＋ 客户端仍在读（`reads`）⟹ 存在该运行的一个标注 `l`，使 `SOResp.InstAttribRV` 成立——**序号 i 名下的记录就是第 i 组的那些响应，一条一条按组内位置排好**（`SOResp.Piece`），每条记录的起止偏移等于该响应在两端都见到的那段字节里的位置，条数也相等。

这是 SD-II-O 的结论（`SONs.jrunk_rv`）第一次被搬到 HS 的冻结域上。它不要求连接被覆盖、不要求日志已全部答复、不要求完整读取，也不用到候选自身的任何判断。

`dom_should_attributes` 把两级归属并成一条。

HS274 的见证不在这个域里，理由和 HS-V-C 上一轮给的一样：它的客户端漂移（`HSLayers.cross_drifts`），而漂移步骤不保留（`cross_not_keeps`）。所以上面两条不是空真。

## HS514：正常连接上的判定

`dom_should_noviol_normal`：`DomShould` ＋ 带标注的稳定运行 ＋ `HSSafe4.Normal` ⟹ 投影被判 `Safe`，因而不是 `Viol`（由 `HCCv1.verdicts_disjoint`）。这条只是把 HS-V-B 的主定理接到域上，没有新证明，但它把那一格的形状交代清楚了。

## 那一格现在缺什么

从两级归属到 HCC v1 自己的一致性，中间要经过组表（`HSSafe4.conn_projection_gs`），而组表的构造需要正常连接那组条件：带标注的稳定运行、`HeadKnown`、`NoPartial`、`HSAnswer.RespSpan`、`S n = s_done s`、`S n <= c_owner k`、标签序号有界。**所以这个域上若真有一条违反，它必须出在非正常连接上**：有记录尚未答复、有部分读取、有客户端尚未读的字节，或某一组只读到一部分——而**不**会出在归属上，因为归属在整个域上无条件成立。

还需要注意一点诚实的保留：`SentAs` 只给前缀（F217 的另一半），所以 `StrictAttrib` 不保证客户端读到的与服务器写出的完全相同；区间一级的 `InstAttribRV` 给的是位置与条数的精确对应。两条合起来排除的是「归档到错误序号」与「区间错位」这两类，不排除「只读到前缀」。

| 域 | `forall e, Safe` | `forall e, ~ Viol` | `exists e, Gap` |
| --- | --- | --- | --- |
| `ExecBase`／`ExecRfc`／`ExecPolicy` | **NO** | **NO** | **YES** |
| `DomShould` | **NO** | OPEN（正常连接上为 YES：`dom_should_noviol_normal`；非正常连接未判定） | **YES** |

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`DomKeep` 的路径就是每步保留的运行（`dom_keep_jrund`、`dom_keep_jrunk`），由此在该域上无条件得到序号一级的归属（`dom_keep_strict`）与区间一级的归属（`dom_keep_rv`），以及它们在冻结 SHOULD 域上的推论（`dom_should_strict`、`dom_should_rv`、`dom_should_attributes`）。另外 `cross_not_keeps` 确认 HS274 的见证确实被这个域排除。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除了「严格归属在 `DomKeep`／`DomShould` 上未决」这一项（HS-F151 的性质部分）：不需要 `SeenRefusalStep`，也不需要日志里没有 408 拒绝，只要两端对 HEAD 一致。并且第一次把 SD-II-O 的区间一级归属（`InstAttribRV`）搬到了冻结域上，不带覆盖条件。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

改变一项：`DomKeep`／`DomShould` 上的严格响应归属由 OPEN 改为 **YES（以 `Framings` 为前提）**。十二格本身不变——`DomShould → forall e, ~ Viol` 仍 OPEN，但现在它被收紧成「只可能出在非正常连接上」，并且在正常连接上已为 YES。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **非正常连接上的 `DomShould → forall e, ~ Viol`**：唯一空格。要从两级归属推到 HCC v1 的一致性，需要一个不依赖完整组表的投影，或者证明非正常连接的投影必然不良构（判 `Ill` 而不是 `Viol`）。后一条路可能更短：若未答复的记录、部分读取与未读字节都使 `RHccI.ObsWF` 不成立，则那些运行落在 `Ill` 一侧，`Viol` 自然排除。
2. `Framings` 在这个域上的来源（HS-F151 收缩后剩下的部分）。
3. F217 余下的一半：`SentAs` 的前缀性只能用 `rsp_sim` 补上（`HSFull.SimRead`），而从 HF 客户端步骤导出它还没做。
4. HS511–HS520 原定的「任意有限正常请求前缀之后的连接级 408」：本轮用掉 HS511–HS515，剩 HS516–HS520。

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1791 -->
