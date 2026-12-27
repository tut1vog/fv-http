# HS-V-C 第十九轮：状态码范围由 HF 答复，域给不出哪一半（HS561–HS565 第一部分）

## HF 对 HS-F235 的答复

HF 维护线的审查结论是**定义不改**，并交来两个文件，本轮收进本线：

- `theories/HSRange.v`（原 `F235Range.v`）：`HSRange.no101_before`（服务器运行中，后面还有已答复请求的响应组里没有 101）、`HSRange.client_101_last`（客户端把 101 当作最终响应读入后，连接已切换或关闭，且该请求就是当前请求）、`HSRange.session_range`（角色入口 `HFIngressTransaction.session` 的最终响应都在 200–599）、`HSRange.final_from_range`（由 `100 <= st`、`st <> 101`、非中间得 `200 <= st`）。
- `theories/HSStatus.v`（原 `F235Witness.v`）：`HSStatus.below`（最终状态码 042）与 `HSStatus.above`（700），两条完整运行都在 `HSBoth.DomBoth` 内，都是 `HSStatus.any_status` 的实例。

所以这不是形式化遗漏：范围是**角色入口**那一层的协议义务，而连接层的 `HFServerConn.SRun` 不检查它。

## 本线据此做了什么

**先收窄前提。** `HSResolve.finalok_of_run` 要的是「每个组的每条响应」都满足 `100 <= st` 且 `st <> 101`。`HSFinal.finalok_of_run_lt` 把它收窄到 `j < i`，也就是那条定理真正读到的组——HF 指出必须先做这一步，因为 `HSRange.no101_before` 只覆盖后面还有已答复请求的组。

**101 这一半，部分消解。** `HSFinal.no101_group`：在稳定状态上，`S j < s_done s` 的组里没有 101。于是除了可能的最后一个更早请求（`S j = s_done s` 那一个）以外，101 这项前提都由服务器自己的运行给出。那一个情形本轮**没有**关闭；HF 的 `HSRange.client_101_last` 指出一条路线（读到 101 的客户端已切换或关闭，与 `HFClientConn.reads` 冲突），但要把它接上还需要把「客户端读到的那条响应是该请求的最终响应」这件事接出来。

**范围这一半，不是域给的。** `HSFinal.dom_both_no_range`：`HSStatus.below` 的那条运行在 `HSBoth.DomBoth` 内，而它唯一那条响应的状态码是 42。所以 `DomBoth ⇒ 100 <= st` 是 **NO**，前提保持显式，`HCCv1` 不动。

**另立一个执行域，分开命名、分开登记。** `HSFinal.DomRange` 是 `HSBoth.DomBoth` 加上「每个组的每条响应的状态码在 100–599」，冻结的定义一个都没有改。`HSFinal.dom_range_status` 是它给出的东西，`HSFinal.finalok_of_run_range` 是在它上面得到 `RResolve.FinalOK`，其中 101 的条件仍然写在前提里。依据是 RFC 9110 §15。

## HS561–HS565 的五行，现在的状态

| 条件 | 判定 |
|---|---|
| 状态码范围 | **NO**：`DomBoth` 给不出，有具体运行为证（`HSFinal.dom_both_no_range`）；另立 `HSFinal.DomRange` |
| `st <> 101` | 部分消解：`S j < s_done s` 的组已给出（`HSFinal.no101_group`），最后一个更早请求仍为 OPEN |
| `HFMulti.Steady` | 尚未判定（HS-F234 第三、四行） |
| `RefRefusals.plainly` | 尚未判定（HS-F239）；目前是参考实现对拒绝响应形状的选择 |
| `HFMulti.NoIdled` | 尚未判定：所选前缀是否自动满足，取决于一条运行能否记下不止一个连接级 408 |

后三行留给本阶段的后半。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

两件。一是在任何稳定状态上，后面还有已答复请求的响应组里没有 101（`HSFinal.no101_group`，由 HF 的 `HSRange.no101_before` 接出）。二是反面的事实：存在完整的 `HSBoth.DomBoth` 运行，其最终响应的状态码低于 100（`HSFinal.dom_both_no_range`），所以这个域给不出 `FinalOK` 需要的范围。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

没有消除一整项。`RResolve.FinalOK` 的两项附加条件里，101 那半在除最后一个更早请求外的组上消除了；范围那半被**判定为域给不出**，并在另立的 `HSFinal.DomRange` 上由域给出。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

改变了一项局限的措辞而不是判定：此前登记的「状态码低于 200 的响应会让 HCC v1 的例外无法适用，但还没有对应的实际运行」，现在有运行了（`HSStatus.below`、`HSStatus.above`）。主命题 `∀e∈DomBoth, ¬HCCv1.Viol(e)` 仍为 OPEN。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. `HFMulti.Steady`、`RefRefusals.plainly`、`HFMulti.NoIdled` 三项附加条件的来源（本阶段后半）。
2. `HSProjSeq.tables_of_run` 与 `HSProjSeq.gs_build` 仍按 `HFMulti.Framings` 陈述。
3. 两次分解的两种次序里哪一支成立（`HSPair.split_both_order`）。
4. `RResp5.Agree` 的运行侧；F231 的区间布局。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1928 -->
