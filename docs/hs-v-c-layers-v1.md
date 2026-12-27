# HS-V-C：四层域上的十二格判定，只剩一格（HS506–HS510）

**文件**：`theories/HSLayers.v`（10 条）。**任务**：把 HS-V-C 第五轮留下的两个 OPEN 做掉——HS274 的违反运行是否也满足服务器侧的 RFC 义务与额外部署策略，以及 SHOULD 域上三项各是什么。两个问题的答案都指向同一处：**剩下的唯一一格是「客户端不漂移时标准能否排除违反」**。

（编号说明：本轮用掉 HS506–HS510。评审任务表原本把 HS506–HS520 整段留给「任意有限正常请求前缀之后的连接级 408」，那部分顺延到 HS511–HS520，仍然要做。）

## HS506：HS274 的运行满足服务器侧的全部义务

`cross_path` 把那条运行重建成一条 `HSClose.JPathG`，客户端步骤用 `HSClose.AnyStep`，服务器步骤用 `HSClose.BothStep RefusalStep CloseOn408`：

- `HFLimits.RefusalStep`：服务器唯一写入的日志项是 `HFSeq.Idled`，而 `HFLimits.RefusalEntry` 对它恒真；其余步骤不改日志，由日志长度直接排除。
- `HFLimits.CloseOn408`：它只约束写入 `HFSeq.Refused 408 f` 的那一步。这条运行里一条 `Refused` 都没有，所以该策略**空成立**。

于是 `cross_policy`（`ExecPolicy`）与 `cross_rfc`（`ExecRfc`，经 `HSHccFix.exec_policy_rfc`）都成立。注意这里的要点不是「策略被满足了」，而是**那条策略根本管不到这条运行**：连接级的 408 不是对某条请求的拒绝，`CloseOn408` 的前件不成立。

## HS507–HS508：两层都不排除违反

`exec_rfc_noviol_no` 在同一个 `m` 上同时给出 `ExecRfc`、`ExecPolicy` 与那份投影的 `HCCv1.Viol`：写方视图取自客户端自己的请求表，读方视图取自服务器自己的日志（空），组区间是服务器自己写出的那段，记录区间是 `HSProjRead.ic_ev l_cross`（F219），两端的连接结束标志各取自己的状态（`said_rclose = true`、`got_rclose = false`）。

所以：**遵守 RFC 的拒绝义务，以及再加上「408 就关连接」这条额外部署策略，都不排除 HCC v1 意义下的通信历史违反。**

那条运行真正需要的是客户端的一个动作：它只读到 408 的一部分就把已读的字节丢掉，然后在同一连接上继续。`cross_drifts` 证明那一步正是 `HSIdle.Drifts`——SHOULD 域的 `HSClose.NoDriftStep` 唯一禁止的那种步骤。**排除这条违反的条件在客户端，不在服务器。**

## HS509–HS510：间隙运行落在冻结的 SHOULD 域里

`opts_path`：HS500 的 `OPTIONS *` 运行的四个客户端步骤都不漂移（前三步 `c_in` 为空，`HSIdle.Drifts` 的第二个条件就不成立；最后一步归档改变了 `c_mode`，第三个条件不成立），服务器步骤满足 `BothStep RefusalStep CloseOn408`。于是 `opts_keep`（`HSFixed.DomKeep`）成立，而 `HFMultiEx.origin_idle` 的级别是 `Should`，于是 `opts_should`（`HSFixed.DomShould`）成立。

`dom_should_safe_no`：这条运行的投影被判 `Gap`，由三裁决互斥故不是 `Safe`。`policy_safe_no` 把同一结论搬到中间两层。

**这一格要读准。** 它**不**触动 HS-IV 的冻结结论：那条是关于请求方向的 `SDCore.ChainSmuggling`，这条是关于 HCC v1 的完整性要求——候选做不出 `OPTIONS *` 这种星号形式目标的身份（F221 的 `TUnsupported`）。两者说的是不同性质的不同事情。换句话说：**即使双方都遵守 SHOULD，HCC v1 也不是对所有合法 HTTP/1.1 请求都给得出判定**，这是候选表达范围的事实，不是协议的缺陷。

## 十二格

| 域 | `forall e, Safe(pi(e))` | `forall e, ~ Viol(pi(e))` | `exists e, Gap(pi(e))` |
| --- | --- | --- | --- |
| `ExecBase` | **NO**（`HSDomains.exec_base_safe_no`、`exec_base_no_safe_universal`） | **NO**（`HSEvent.exec_base_noviol_no_ev`） | **YES**（`HSGap.opts_gap_run`、`HSEvent.opts_gap_ev`） |
| `ExecRfc` | **NO**（`HSDomains.exec_rfc_safe_no`、本轮 `policy_safe_no`） | **NO**（本轮 `exec_rfc_noviol_no`） | **YES**（`HSDomains.opts_rfc` ＋ `HSEvent.opts_gap_ev`） |
| `ExecPolicy` | **NO**（`policy_safe_no`） | **NO**（`exec_rfc_noviol_no`） | **YES**（`policy_safe_no`） |
| `DomShould`（冻结的 SHOULD 域） | **NO**（`dom_should_safe_no`） | **OPEN** | **YES**（`dom_should_safe_no`） |

**唯一还空着的一格是 `DomShould → forall e, ~ Viol(pi(e))`。** 它就是 HS520 要回答的问题，现在已经被孤立出来：所有服务器侧的义务层都已判 NO，三条 `Safe` 的 NO 与三条 `Gap` 的 YES 都来自同一条合规运行（候选表达范围所致），而那条违反见证恰好被 SHOULD 域的不漂移条件挡在门外。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

两条运行的层级归属：HS274 的违反运行是 `ExecPolicy`（因而也是 `ExecRfc`）的一条路径（`cross_path`、`cross_policy`、`cross_rfc`），它用到的那个客户端步骤是 `HSIdle.Drifts`（`cross_drifts`）；HS500 的间隙运行是 `HSFixed.DomKeep` 与 `DomShould` 的一条路径（`opts_path`、`opts_keep`、`opts_should`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除了「服务器侧义务层上的判定未知」这一组：`ExecRfc` 与 `ExecPolicy` 的 `forall e, ~ Viol` 由 OPEN 判为 NO（`exec_rfc_noviol_no`），`ExecRfc`、`ExecPolicy` 与 `DomShould` 的 `forall e, Safe` 由 OPEN 判为 NO（`policy_safe_no`、`dom_should_safe_no`），三层的 `exists e, Gap` 一并为 YES。十二格里只剩一格。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

改变五项，全部由 OPEN 改为 NO：`ExecRfc → ~ Viol`、`ExecPolicy → ~ Viol`、`ExecRfc → Safe`（本轮补上层级归属后与 `ExecBase` 同判）、`ExecPolicy → Safe`、`DomShould → Safe`；另外 `ExecPolicy` 与 `DomShould` 的 `exists e, Gap` 由 OPEN 改为 YES。HS-IV 冻结域上请求方向 SD 1.0 的 YES 不变——那是另一条性质，本轮没有触动它。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **`DomShould → forall e, ~ Viol(pi(e))`**：唯一剩下的一格。要么给出一条客户端不漂移、服务器守义务、投影仍被判 `Viol` 的运行，要么证明没有这样的运行。这是 HS520 的问题。
2. HS511–HS520：任意有限正常请求前缀之后的连接级 408——目前所有运行的请求数都只有 0 或 1 条。
3. F217 余下的一半：从 HF 客户端步骤关系导出 `HSFull.SimRead`。
4. `DomShould` 之外的客户端条件（`HSFixed.DomKeep` 与 `DomShould` 只差服务器级别一项），以及漂移以外是否还有别的客户端动作能制造违反——第 1 项的答案会顺带回答这一条。

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1782 -->
