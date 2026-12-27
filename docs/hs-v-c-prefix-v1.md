# HS-V-C：任意有限前缀之后的连接级 408（HS524–HS530）

**文件**：`theories/HSPrefix.v`（10 条）。**任务**：把 HS478（零长度前缀）与 HS521（单请求前缀）变成同一条定理的两个实例，并按评审第四节的限制收敛证明路线。

## 为什么不能把 `HSBoth.ProjObs` 套上来

评审指出的限制，这里先记下来，因为它决定了整条路线。`ProjObs` 的最后一条要求

```coq
forall i, RHccI.inst_at (RHccI.ig o) i = RHccI.recs_at (ic_ev l) i
```

而连接级 408 的服务器记录没有请求序号（`ig` 里是 `None`），客户端却把它记在下一个请求名下。于是在末尾序号 i 上 `inst_at (ig o) i = []` 而 `recs_at (ic o) i = [s]`——**正常连接的投影契约在这里必然不成立**，尽管 HCC v1 完全可以把这份观察判为安全。所以这一批不碰 `ProjObs`，全部走 `RResolve.Resolves0` 的消解规则。

## 前缀进入裁决的三个地方，仅此三处

`tail_safe`：设 `s` 是观察里唯一的连接级响应（`OneTail`），并且它被 `Resolves0` 在序号 `i` 上消解，则

```
HCCv1.Safe (one o [] true sts wv rv)
  <-> 两端视图那七项条件
```

前缀只通过三处进入：

1. `RHccI.HCCI qok (strip o c)`——把那条解决记录拿掉之后候选自己的判断；
2. `RResolve.StatOK`、`RResolve.FinalOK` 与「每条更早请求的最后一条响应状态已知」——状态表这一侧；
3. `Resolves0` 自己的最后两项，`tail_prefix_match` 与 `tail_resolved_empty` 把它们单独列出来：对每个 `j < i`，请求 j 的实例表非空，且客户端在它名下的记录恰为那些实例；序号 i 名下除这条 408 外没有别的记录。

**没有一项前提固定前缀的长度**，所以零长度前缀与任意有限前缀落在同一条定理下，不需要按长度分别证明。但这不是说前缀的内容不被检查（HS-F230）：`Resolves0` 要检查每个 `j < i` 的归档与实例表，`FinalOK` 要检查更早响应的状态，`HCCI qok (strip o c)` 要检查拿掉解决记录之后的整段历史。准确的说法是——**定理对前缀长度没有要求，对前缀的语义条件有要求**。

`tail_safe` 的完整前提，按 HS-F230 列全：`RHccI.ObsWF o`、`ip o = None`、写方消息已知（`exists w, iw o = Some w`）、`Resolves0 o true c i s`、`OneTail o s`、`RHccI.HCCI qok (strip o c)`、`RResp5.FunR sts`、`StatOK sts s`、`FinalOK c i sts`、该响应的状态已知（`exists st, In (s, st) sts`），以及每个 `j < i` 的最后一条响应状态已知。

`resolves_unique`：如果连接级响应只有一条，`Resolves0` 的解唯一——区间就是它，序号就是读方读到的请求条数，之前的记录就是其余部分。所以完整性那条「对每一个 `Resolves0` 的解……」的全称要求，由这一条就够。

## `FinalOK` 与 `FinalKnown` 要分开

`RResolve.FinalKnown c i rst = FinalOK c i rst /\ forall j < i, exists s st, lastr (recs_at c j) = Some s /\ In (s, st) rst`。两半的用处不同：

- `FinalOK` 只约束**已知**的状态（不小于 200），一致性需要它；
- 第二半要求每条更早请求**确实有**最后一条响应且其状态已知，完整性需要它。

`tail_safe` 把两者分开收，`tail_safe_known` 是用 `FinalKnown` 一并给的版本。

## `Safe` 与 `~ Viol` 也要分开

`tail_noviol` 的前提是**四项历史与状态条件**——`Resolves0`、`HCCI qok (strip o c)`、`StatOK`、`FinalOK`——**加一项视图一致性条件** `RResp5.Agree rokc (wv, rv)`，一共五项（HS-F229）。视图一致性本身在这里仍是前提，不是结论。它**不需要**任何完整性条件：不需要请求视图确定、不需要响应视图齐全、不需要更早响应的状态已知。所以在这一类观察上，`~ Viol` 严格弱于 `Safe`，报告里不把两者混用。

## 两条见证是同一条定理的两次实例

- `idle_tail_iff`（零长度前缀，`c = []`、`i = 0`）：候选一侧的全部义务由 `HSSafe6.oidle_xobswf`、`oidle_resolves`、`oidle_strip` discharge，于是 HCC v1 对它的裁决**恰好**是两端视图那七项，无论视图是什么。
- `after_tail_iff`（单请求前缀，`c = [(0, sp200)]`、`i = 1`）：同样，由 `HSAfter.after_obswf`、`after_resolves`、`after_strip` discharge。

两条推论的证明体除了喂进去的引理名之外完全相同，这正是「零长度前缀与非零前缀统一」的形式内容。任意有限流水线前缀同样落在 `tail_safe` 下：它对 `c` 的长度没有任何要求。

## 投影一侧：读方从未读到的请求

`hcci_snoc_none`：客户端又写了一条读方从未读到的请求，它没有自己的响应，客户端在它名下也没有记录——这样的请求可以扩展**任何**已判定的观察，候选的历史只多出一条没有响应的事务。两条见证里客户端的最后一条请求都是这个形状，任意有限流水线前缀之后的 408 也是。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`hcci_snoc_none` 是关于投影的一般事实：读方未读的请求不改变候选的判断。其余各条是关于 HCC v1 裁决结构的定理，不是关于某一条具体执行的。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除了「连接级 408 的裁决要按前缀长度逐例重证」这一项：`tail_safe` 一次覆盖所有有限前缀，`resolves_unique` 消除了完整性条款里对 `Resolves0` 所有解的全称检查，`tail_noviol` 把 `~ Viol` 需要的义务缩到四项。按评审第五节的记法，这消除的是 `forall e in DomBoth, ~ Viol(e)` 中**末尾连接级响应**那一类执行的义务，前提是该执行的前缀满足 `HCCI qok (strip o c)`。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变已登记的判定。新增一条一般结论：带任意有限前缀的连接级 408，只要前缀侧的候选判断成立、状态表合规，HCC v1 的裁决就等价于两端视图那七项条件（`tail_safe`），而排除违反只需其中四项（`tail_noviol`）。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **`DomBoth → forall e, ~ Viol`**：首要命题。本轮给出的是末尾 408 那一类的裁决结构；还缺的是从任意 `DomBoth` 执行得到 `HCCI qok (strip o c)` 与视图一致。
2. 任意有限前缀的**投影构造**：从一条实际执行得到满足 `OneTail` 与 `Resolves0` 的观察，目前只有 n = 0 与 n = 1 两条具体运行。
3. HS-F228 的剩余义务：独立构造的服务器投影与客户端投影能否满足 `ProjObs`（正常连接那一侧）。
4. F217 余下的一半（`SentAs` 的前缀性）。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1837 -->
