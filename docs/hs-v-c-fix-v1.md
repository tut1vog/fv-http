# HS-V-C：评审整改与真正的双方 SHOULD 域（HS516–HS520）

**文件**：`theories/HSBoth.v`（14 条），以及 `theories/HSShould.v`、`docs/hs-v-c-should-v1.md` 的更正。**任务**：HS-F222–HS-F227 六项整改，其中 F222、F223、F225 是阻塞项。

## 一、F222：严格归属的判定没有变

原报告写「严格归属由 OPEN 转 YES」是错的，已撤回。`HSJudge.dom_keep_framings_strict`、`HSJudge.dom_should_framings_strict` 早已给出同一条定理，而且带同一个前提；HS512 只是重复证明，现已删除，`theories/HSShould.v` 改为直接调用 `HSJudge` 的版本。

| 命题 | 判定 |
| --- | --- |
| `DomKeep ∧ Framings → StrictAttrib` | YES（已有） |
| `DomShould ∧ Framings → StrictAttrib` | YES（已有） |
| `DomKeep → StrictAttrib` | OPEN |
| `DomShould → StrictAttrib` | OPEN |

## 二、F223：这个前提在域上不成立

`HSClose.idle_head_witness` 是 HS-IV 为这个目的建的运行：客户端发了一条 HEAD 请求，服务器还没读到它（`s_all s = []`），于是两端对那条响应的分帧还谈不上一致。这条运行同时满足两端 `Should`、客户端 `NoDriftStep`、服务器 `RefusalStep`、`HFLimits.CloseOn408`、`LimitsOk`，并且 `HSParse.StrictAttrib` 成立——失败的是前提，不是归属。

- `dom_should_not_framings`、`dom_keep_not_framings`：见证形式，连同「两端都在 `Should`」「严格归属成立」一起登记。
- `dom_should_framings_no`、`dom_keep_framings_no`：全称否定形式，即 `DomShould ⇏ Framings`、`DomKeep ⇏ Framings`。

**结论**：不再尝试从完整冻结域推出 `Framings`。剩余义务是直接处理 `Framings` 不成立的运行。

## 三、F225：正常连接的结论改写成对每一份忠实投影成立

`HSSafe4.run_normal_safe` 的结论是存在量化的：它造一份观察、一对视图表，并判那一份安全。要得到「正常连接不会被判违反」，必须覆盖所有符合投影契约的观察。

- `ProjObs` 把契约写成谓词：写方请求及其视图（`HSProjReq.iw_of`）、读方读到的请求（`ir_of`）、`ip = None`、客户端记录来自运行自身的标注（`HSProjRead.ic_ev`），以及**每个请求名下的实例表恰为其记录**（`forall i, RHccI.inst_at (ig o) i = RHccI.recs_at (ic_ev l) i`）。契约不固定 `ig` 的排列，也不禁止它另外携带连接级条目。
- `hcci_transfer`：候选只通过 `RHccI.inst_at` 读 `ig`，`RHccI.CompatWI` 只看 `iw`、`ic`，`RHccI.CompatRI` 只看 `ir`、`ip` 与 `inst_at`，所以两份在契约数据上一致的观察，候选的判断也一致。
- `normal_proj_hcci`：正常连接的**每一份**满足契约的观察都满足 `RHccI.HCCI`。
- `normal_proj_noviol`：由此，只要两端对各条响应的视图一致（`RResp5.Agree`），该观察就不是 `HCCv1.Viol`。
- `normal_proj_viol_views`：剩余口子说死——正常连接上若真有违反，只能是两端对某条响应自身视图的分歧（状态、方法、角色、边界或关闭信息），不可能是通信历史本身对不上。

视图是否就是两端各自的真实视图，属 F214–F217 的投影忠实性义务，仍未关闭；观察完整性、正文起点与关闭信息的限制一并保留。按 F226，不把未答复记录、部分读取、未读字节判成 `RHccI.ObsWF` 不成立——那些都可能是合法执行的中间状态。

## 四、F227：真正的双方 SHOULD 域

`HSFixed.DomShould` 实际是「额外策略 ＋ 客户端不漂移 ＋ 服务端 SHOULD」。协议自身的命题要另立：

```coq
Definition DomBoth (c : ccfg) (d : scfg) (b : cconn * sconn) (ss : list sconn) : Prop :=
  ExecRfc c d b ss /\ obeys (c_lv c) Should /\ obeys (k_lv d) Should.
```

不含 `HFLimits.CloseOn408`，也不对客户端步骤加协议以外的条件。

- `dom_both_rfc`、`dom_should_both`：与既有层的关系。冻结域在客户端也处于 `Should` 时落在 `DomBoth` 内，反过来不成立。
- `dom_both_nonvacuous`：非空，见证同样是 `idle_head_witness`。
- `dom_both_safe_no`、`dom_both_no_safe_universal`：`OPTIONS *` 的连接级 408（HS501 的运行）两端都在 `Should`，所以「全部 Safe」为 **NO**、「存在 Gap」为 **YES**。原因仍是候选做不出星号形式目标的身份（F221 的 `TUnsupported`），**不**触动 HS-IV 关于请求方向 `SDCore.ChainSmuggling` 的冻结结论。
- `cross_not_both`：HS274 的违反运行进不了这个域——它的客户端只在 `Must`（`HSDomains.cross_not_should`）。所以「全部非 Viol」在这个域上**既没有证明，也没有反例**，是真 OPEN。

## 五、HS520：更新后的执行域判定表

| 执行域 | 额外策略 | 客户端条件 | `forall e, Safe` | `forall e, ~ Viol` | `exists e, Gap` |
| --- | --- | --- | --- | --- | --- |
| `HSHccFix.ExecBase` | 无 | 无 | **NO** | **NO** | **YES** |
| `HSHccFix.ExecRfc` | 无 | 无 | **NO** | **NO** | **YES** |
| `HSHccFix.ExecPolicy` | `CloseOn408` | 无 | **NO** | **NO** | **YES** |
| `HSBoth.DomBoth` | 无 | 两端 `Should` | **NO** | OPEN | **YES** |
| `HSFixed.DomShould` | `CloseOn408` | 不漂移 ＋ 服务端 `Should` | **NO** | OPEN | **YES** |

`ExecRfc` 与 `ExecPolicy` 的「全部非 Viol」为 NO 来自 `HSLayers.exec_rfc_noviol_no`，其三项限定照旧：`CloseOn408` 约束的是请求级 `Refused 408`，在那条连接级 `Idled` 运行上空成立；见证里的请求已登记但客户端尚未完成写出；这是 HCC v1 的通信历史违反，不能改写为 SD 1.0 请求走私。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

两件事。一是冻结域的一条运行上 `HFMulti.Framings` 不成立，而两端都在 `Should`、客户端不漂移、服务器走拒绝路径（`dom_should_not_framings`），这是关于 HF 执行本身的事实。二是 `OPTIONS *` 的那条运行属于不含额外策略的双方 SHOULD 域（`dom_both_safe_no`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除了「正常连接的安全结论只对一份构造出来的观察成立」这项（F225）：`normal_proj_hcci` 把它改成对每一份满足投影契约的观察都成立，于是正常连接上剩下的唯一口子是响应视图的一致性，而不再包括响应实例的排列方式。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

改变两项，都在新列出的 `DomBoth` 上：「全部 Safe」为 **NO**、「存在 Gap」为 **YES**。同时**撤回**上一轮错报的一项：严格归属在 `DomKeep`／`DomShould` 上并未由 OPEN 转 YES。另外把「`DomShould ⇏ Framings`」「`DomKeep ⇏ Framings`」两条由隐含变为已证。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **`DomBoth → forall e, ~ Viol`**：这是现在最重要的未决问题，而且已知的违反见证靠客户端的漂移步骤，进不了这个域。
2. **`DomShould → forall e, ~ Viol`**：冻结域上的同一格，剩余义务集中在 `Framings` 失败的运行上。
3. 正常连接上响应视图的一致性，以及视图本身的忠实性（F214–F217）。
4. 任意有限正常请求前缀之后的连接级 408（HS521–HS530），零长度前缀作为特例。

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1802 -->
