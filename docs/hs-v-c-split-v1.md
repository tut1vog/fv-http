# HS-V-C：运行在记下最后一条记录处分解（HS544–HS545）

**文件**：`theories/HSSplit.v`（5 条）。**任务**：按协调者转来的顺序，先做不依赖 REF-X 的那一半——把 `RHccI.HCCI qok (strip o c)` 往运行上接。

## HS544：每条运行都经过「归档恰为前缀」的状态

`run_split_last_record`：若运行自身标签给出的归档是 `cpre ++ [(i, sp)]`，则这条运行**经过**一个归档恰为 `cpre` 的状态，并从那里走到末状态（`HFConn.JRun`）。`run_split_pair` 是写成状态对的版本。

证明就是直接归纳，没有别的：一步要么记下一条记录（`SORead.JRec`），要么不记（`SORead.JNone`），所以归档一次只长一条（`ic_ev_snoc`）。

**这条引理不说**那个较早的状态是一条正常连接——那仍然要 `HSSafe4.Normal`，其中含归属，也就是 `theories/HSResolve.v` 里那项未决前提所在的位置。

## HS545：裁掉之后的历史，由较早状态的裁决给出

`strip_hcci`：设 `o0` 是较早状态的观察、`o` 是末状态的观察，两者的区别只在于写方多出若干**服务器从未读过**的请求，则

```
HCCI qok o0  ⟹  HCCI qok (strip o cpre)
```

用到两条新引理：`seq_app_left`（`RHccI.Seq` 对前缀封闭，因为 `H1Joint.Excl` 与 `SMCore.NonEmptyReads` 都只对小于长度的下标说话）与 `hcci_iw_app`（把 `HSPrefix.hcci_snoc_none` 从一条未读请求迭代到整条尾巴，用 `rev_ind` 从右侧归纳）。

于是 `HCCI qok (strip o c)` 这一项**剩下的运行侧义务只有一条**：较早状态的投影被判为 `HCCI`，也就是 `HSSafe4.conn_projection_gs`——它要 `HSSafe4.Normal`，其中含 `HFMulti.Framings`。和 `Resolves0` 归约到的是同一件事：响应归属。

## 还差的接缝，说清楚

`strip_hcci` 的前提里有一条「`iw o = Some (w0 ++ ws)`」，即末状态的请求表是较早状态的请求表加上那些未读请求。要从运行推出它，需要 `HSProjReq.qspan` 对追加字节稳定——`qspan k i = (ncut (c_out k ++ c_left k) i, ncut … (S i))`，而 `ncut` 是整条字节串上的函数，所以要一条「在已有请求的范围内，`ncut (v ++ z) i = ncut v i`」的引理。本轮没有证它，登记为接缝。同样还差的是 `ir o = ir o0`：从较早状态到末状态，服务器只记下了那条 `Idled`，没有新的 `Took`，所以读方的请求表不变——这也需要单独证明。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`run_split_last_record`：任意运行都经过归档恰为前缀的状态，并从那里走到末状态。这是关于 HF 执行本身的，不依赖任何归属条件。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

把 `RHccI.HCCI qok (strip o c)` 这一项从「整条运行上的未知」收成「较早状态的投影被判为 `HCCI`」加两条接缝（请求表的追加稳定性、读方请求表不变）。观察层的那一步已经证完（`strip_hcci`、`hcci_iw_app`、`seq_app_left`）。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。五项义务里 `HCCI qok (strip o c)` 仍是 OPEN，但它现在归约到的东西与 `Resolves0` 一样，都是响应归属。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **响应归属**，现在是 `Resolves0` 与 `HCCI qok (strip o c)` 两项共同的瓶颈。注意 HS543 的更正：`HFMulti.Framings` 是否为排除违反所必需仍是 OPEN，所以换一条不要它的路线同样合法。
2. 两条接缝：`ncut` 对追加字节的稳定性；从较早状态到末状态读方请求表不变。
3. `RResp5.Agree` 的运行侧（F214–F217）。
4. F231 的区间布局；`HFMulti.Steady` 在 `HSBoth.DomBoth` 上的地位。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1884 -->
