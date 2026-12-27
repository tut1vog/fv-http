# HS-V-C：连接结束标志取自两侧各自的执行（HS494–HS495）

**文件**：`theories/HSEnd.v`（11 条）。**整改项**：HS-V-B 评审的 F215。**依据**：SD-II 对 `RResp5.rclose` 的冻结解释。

## SD-II 的解释（照抄要点）

- 写方（响应方）的 `rclose` 由 `RResp5.EndWF` 绑定：`Some true` 当且仅当响应方的结束决定 `rend` 为真**且**这条响应是该连接上的最后一个响应实例（`last_resp`）。即「发送方决定关闭」加「落在它的最后一条响应上」，**不是**「传输连接已经结束」。
- 读方的 `rclose` 没有 `EndWF` 约束，是读方自己对「这条响应之后连接结束」的认识。
- 两侧在同一连接上的一致只来自 `RResp5.rokc` 的 `RHop4.agree eq`，**不是定义强加的**，所以必须证。

## 这一轮的做法

**取值来源**。HF 把响应方的结束决定记在 `HFServerConn.s_write` 里（写完最后一条且要关闭是 `WLast`，已经关掉是 `WShut`／`WGone`，升级是 `WSwitched`），把读方的认识记在 `HFClientConn.c_mode` 里（`MClosed` 表示客户端认为连接已经结束）。于是：

- `said_rclose s i last := wclose (s_write s) && last && (s_done s =? S i)`（HS494）：响应方自己的结束决定，且只在它的最后一组、该组的最后一条上为真——正好是 `EndWF` 要的形状（`said_endwf_shape`）。
- `got_rclose k i last := gclose (c_mode k) && last && forallb (fun e => fst e <=? i) (c_got k)`（HS495）：读方自己的认识，且只在它归档的最后一条上为真。

两个定义各自只看本组件的状态，没有任何一侧读另一侧的数据。

**一致不是假设**。`rclose_same`／`rclose_diff`：两侧取值相同则 `rokc` 成立（`rokc_refl`），取值不同则 `rokc` 不可能成立（第五个分量的 `agree eq` 直接失败）。`normal_end_agree`：服务器未关闭（`s_write s = WOpen`）且客户端仍在读（`HFClientConn.reads k`）时，两侧都给 `false`，因而相等——这是 `Normal` 域里该字段的忠实取值。`open_said_false`、`reading_got_false` 是它的两半。

**三条运行上的判定**：

| 运行 | 写方 | 读方 | 结果 |
| --- | --- | --- | --- |
| `HSProjEx.one_done_k`／`one_done_s`（单次交换） | `false`（`WOpen`） | `false`（`MSend`） | 一致（`one_end_agree`） |
| `HFMultiEx.two_k`／`two_s`（双请求流水线） | `false` | `false` | 一致，且对任何序号与 `last`（`two_end_agree`） |
| `HFMultiEx.idle_crosses`（空闲 408） | `true`（`WLast`，`s_done = 1` 由 `HFMulti.said_done` 得出） | `true`（`MClosed`） | 一致（`idle_end_agree`） |
| `HSIdle.lax_crossing_run`（HS274） | `true`（`WLast`） | `false`（`MSend`） | **不一致**（`cross_end_differ`） |

**HS274 的第二条独立理由**。`cross_rclose_viol`：在那条运行上，用两侧各自的结束标志造出的响应视图，无论携带什么区间、什么方法，都不满足 `RResp5.rokc`。HS479 此前给出的 `Viol` 来自区间（客户端记下的区间落在 408 正文内部）；现在 `rclose` 本身也冲突，两条理由彼此独立。这也校正了 #799 的一处取值：那条回归给客户端响应视图传的是 `true true`，忠实取值是 `false`。空闲 408 那条回归传的 `true true` 则是忠实的。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

连接结束标志这件事：响应方的结束决定取自 `s_write`，读方的认识取自 `c_mode`，两者在正常域里都为 `false` 且相等（`normal_end_agree`），在空闲 408 上都为 `true` 且相等（`idle_end_agree`），在 HS274 的运行上不相等（`cross_end_differ`）。此前这个值是两侧共用的参数。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RResp5.rokc` 的 `agree eq (rclose a) (rclose b)`：此前由共用参数保证，现在在 `Normal` 域上由两侧各自的状态证出（`normal_end_agree` 加 `rclose_same`）。`EndWF` 要的形状也对上了（`said_endwf_shape`）：写方的值为真当且仅当它的结束决定成立、这条响应是最后一条、且落在最后一组。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

一项加强、一项校正。加强：HS274 的运行在 HCC v1 下 `Viol` 现在有两条独立理由（区间与 `rclose`），`cross_rclose_viol` 是后者。校正：#799 给 HS274 回归的客户端响应视图传 `true true` 不忠实，忠实取值是 `false`；结论方向不变。YES/NO/OPEN 本身没有变化——把执行给出的结束标志代进 HS490 的陈述，属于 HS496–HS498 的重述工作。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

F216（`Normal` 未要求 `c_left = []`、`s_pre = []`、`NoLateTook`，`conn_projection_gs` 未导出 `IgTagOk`）、F217（`FullRead` 的跨端前提）、F218–F219（三项特殊回归统一用执行证据，HS480 的 HF 可达 `Gap` 见证）。另外两项重述：把 HS490 的请求视图改成按序号取 `HSQstart.SentStart`／`TookStart`，把响应视图的结束标志改成按组取 `said_rclose`／`got_rclose`。

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSEnd HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1715 -->
