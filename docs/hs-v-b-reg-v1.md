# HS-V-B：三组回归在 HCC v1 上，接到 HF 自己的执行（HS478–HS480）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1689 -->

`theories/HCCv1Ex.v` 已经有这三组的抽象见证（`n_idle`、`v_hs274`、`g_target`），但那是在手写的观察上。本轮把它们接到 HF 自己的执行上：观察的每个分量都取自运行的数据，判定随之而来。HS-V-B 的任务表到此做完。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

**HS478（空闲 408，判安全）**。`idle_hcc1_safe`：在 `HFMultiEx.idle_crosses` 这条运行上——客户端发一个 GET，服务器没读它就答 408（记录是 `Idled`），客户端把这条 408 归档在自己的请求下——HCC v1 判 `Safe`。观察是运行自己的：`iw` 是客户端的请求，`ir` 是空的（服务器一条也没读出来），`ip` 是 `None`，`ig` 的那一条区间是服务器写出的那条响应、不带标号（它不是为任何请求生成的，HS462 与 `HSIdle.idle_forces_none`），`ic` 是客户端为请求 0 记下的那条读取。写方对这条响应的视图不带方法，因为服务器从来没读到过方法——这正是 HCC v1 的 `HCCv1.lfull` 不要求方法、而读方一侧的 `rfullc` 要求的原因。判安全走的是 `RResolve.Resolves0` 的 408 例外分支（`oidle_resolves`、`oidle_strip`、`oidle_hccixr`）。

**HS479（HS274 的运行，判冲突）**。`hs274_hcc1_viol`：在 `HSIdle.lax_crossing_run` 这条运行上——客户端把从 408 自己的正文里读出来的 200 归档在请求 0 下——HCC v1 判 `Viol`。关键是区间：客户端记下的区间落在服务器写出的那条响应的内部，起点在 408 的正文处，与响应自己的区间不同；408 例外要求两者是同一个区间（`Resolves0` 的 `ic o = c ++ [(i, s)]` 与 `ig o = g ++ [(s, None)]` 用的是同一个 `s`），而普通分支要求客户端的记录是写方实例的前缀，写方在请求 0 上没有实例（`ocross_not_hccixr`）。

**这条见证的性质要标清楚**（F219）。`HSIdle.lax_crossing_run` 终态 `km5` 里 `c_out = []`、`c_left = gu`：这个请求在客户端**已经登记、但尚未实际输出到连接上**。SD-II 允许观察纳入写方决定的消息，所以这不否定 `Viol` 的结论，但这条运行不能描述为「请求已经写出完毕」的见证。SD-II 对 `rclose` 的冻结解释（F215 的答复）到位后，这条运行的客户端视图还有一处要改：写方的 `rclose` 是「发送方决定关闭且这是它的最后一条响应」，读方的是「读方自己认为这条响应之后连接结束」，两侧一致是要证的结论而非定义。HF 这条运行里服务器写出用的是 `CClose`（`HSIdle` 的 `W_answer … CClose true`），而客户端归档那条走私的 200 用的是 `CKeep`（`K_final … CKeep`），所以忠实的读方值是 `false`，本轮传的 `true true` 不忠实。**结论方向不变而且更强**：忠实取值下两侧在 `rclose` 上也不一致，于是 `RResp5.rokc` 的 `agree eq` 另外失败一次，这条运行在 HCC v1 下因两条独立理由判 `Viol`。补成忠实取值是 HS494–HS495 与 HS500。相对地，HS478 的空闲 408 运行两侧都是 `CClose`（`HFMultiEx.idle_crosses` 的 `W_answer … CClose true` 与 `K_final … CClose`），所以那条回归传的 `true true` 是忠实的。

此外，HS478 与 HS479 两条回归的 `ic` 区间都是手工填写的，没有走 `HSProjRead.ic_ev` 或等价的实际事件提取证明——正常运行与异常运行最终要用同一套投影规则，这是 HS500。

**HS480（目标身份不可确定，判间隙；按 F218 仍为 OPEN）**。`idle_gap_views`：目标类别不是 `SNTarget.TIdent` 时，同一条连接的判定是 `Gap`——良构与一致都成立，只有完整性不成立。`undet_not_complete`、`undet_not_safe`、`undet_not_safe_run` 把这一条写成对任何 HS 形状的观察都成立的引理：只要写方视图里有一个请求的目标类别不是 `TIdent`，`Views qfull` 就不成立，于是观察不完整，因而不安全——HS490 的 `TargetDet` 前提不是某一种形状的产物。按 F208，这个前提只加在 `Safe` 一侧；本轮的 `Viol` 结论（HS479）没有带这个前提。

**本轮交付的是观察层定理，不是 HF 可达执行的 Gap 见证**（F218）。`idle_gap_views` 的前提是「目标类别不是 `TIdent`」，`undet_not_safe_run` 说的是「观察缺少目标身份信息时不满足 `Safe`」；两者都没有给出

```coq
exists c d k s o, JRun c d jfresh (k, s) /\ Projects k s o /\ HCCv1.Gap o
```

这样一条存在性定理。**HS480 保持 OPEN**，欠的是一条 HF 自身的可达运行见证（HS500）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

本轮不消除义务，而是把三项判定从抽象观察搬到 HF 的执行上。顺带把 HS478 的判定拆成三块独立的引理（`idle_wf_views`、`idle_complete_views`、`idle_cons_views`），这正是 HS480 能分出两档的原因：良构与一致不依赖目标身份，只有完整性依赖。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

是，两项半（按 F218 修正后的登记）：
- `HFMultiEx.idle_crosses` 在 HCC v1 下 **Safe**（此前只有抽象见证，且旧版候选上的反例按 R-III-7 不转移）；两条区间仍手工填写（F219）；
- HS274 的运行在 HCC v1 下 **Viol**；该运行上的请求已登记、尚未输出（F219）；
- 目标身份不可确定时 **Gap**（不是 Viol）：**观察层为 YES，HF 可达执行层仍 OPEN**（F218）。

按评审第四节，各执行域命题分开登记：

| 命题 | 当前判断 |
| --- | --- |
| `Normal` 上的现有观察存在性安全定理 | YES（`HSSafe4.run_normal_safe`，参数化请求视图、所列条件下的已覆盖响应组） |
| `Normal` 上完整忠实投影的安全定理 | 待 F214–F217（HS491–HS499） |
| 全部 `ExecBase` 是否 `Safe` | 有否定候选（HS479 的 `Viol`），待核实该运行的投影忠实性（HS502–HS503） |
| 全部 `ExecRfc` 是否 `Safe` | OPEN，需核对见证域成员资格（HS502、HS504） |
| 双方遵守 SHOULD 时是否 `Safe` | OPEN |
| 额外部署策略下是否 `Safe` | OPEN |
| 各域能否排除 `Viol`（`forall e in D, ~ Viol`） | OPEN（HS505） |

两条全称命题分开记：`forall e in D, Safe(pi(e))` 回答能否保证完整通信一致性，`forall e in D, ~ Viol(pi(e))` 回答能否排除候选所识别的违反；因为 `~Safe(e)` 推不出 `Viol(e)`，一条 `Gap` 运行只打掉前者。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

`Normal` 域之外的五类执行不变（见 [`hs-v-b-wire-v1.md`](hs-v-b-wire-v1.md)）。HS478 的运行说明域外并不都是坏消息：空闲 408 在域外（服务器没读出请求，HS490 的 `S n = s_done s` 这一类条件不适用），但 HCC v1 仍判它安全。接下来值得做的是把这两套结论合起来：给出一条同时覆盖「正常连接」与「连接自身的 408」的定理（HS506–HS520）。

评审另加四项直接障碍：请求正文起点 `qs` 仍是两侧共用的外部参数（F214/HS491–HS493）；连接结束标志 `rend` 同样是共用参数，且 `rclose` 的冻结解释待 SD-II 给出（F215/HS494–HS495）；`Normal` 没有要求 `c_left k = []`、`s_pre s = []` 或请求读取表无遗漏，标签来源也未导出 `IgTagOk`（F216/HS496–HS498）；`FullRead` 是一条实质性的跨端前提，要用 `SimInv`／`rsp_sim` 与完整读取证明消除（F217/HS499）。

## F196 的两档

按 F196 与 SD-II-S-FINAL 的 F208，目标不可确定分两档，本轮只对第一档给出定理：

1. **两侧是同一个无身份视图**：判定是 `Gap` 且不是 `Viol`（`idle_gap_views`）。HS 的投影总是两侧各自记下视图，所以落在这一档。
2. **一方没有记录目标视图**：`agree` 不产生冲突，因此也不是 `Viol`。HS 的投影里两侧都记录视图，这一档在 HS 的执行上不出现，故本轮不给定理；它是候选一侧（`SHist3Ex.f196_undet_same`）的事。

## 这一轮的结果（`theories/HSSafe6.v` 24 条）

`rv_conn_lfull`、`seq_nil`、`seq_one`、`oidle_xobswf`、`oidle_resolves`、`oidle_strip`、`oidle_hccixr`、`idle_wf_views`、`idle_complete_views`、`idle_cons_views`、`idle_safe_views`、`r408_bnd`、`t408_pos`、`idle_hcc1_safe`、`ocross_not_hccixr`、`cross_viol`、`head408_pos`、`smug_t_pos`、`hs274_hcc1_viol`、`not_views_undet`、`undet_not_complete`、`undet_not_safe`、`idle_gap_views`、`undet_not_safe_run`。

## 下一步

HS-V-B 的任务表（HS466–HS490）到此做完。下一步由评审决定；技术上最直接的两件事是：把「正常连接」与「连接自身的 408」两套结论合成一条定理，以及按 `Normal` 的五个限制逐条往外推。
