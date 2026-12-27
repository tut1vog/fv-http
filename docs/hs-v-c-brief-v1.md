# HS-V-C：不依赖 Framings 的归属（HS546–HS549）

**文件**：`theories/HSBrief.v`（8 条）。**任务**：HS536–HS545 把两项义务都压到同一个瓶颈上——响应归属，而本项目此前只有一条路通到它：`HFMulti.Framings`，`HSBoth.DomBoth` 不给（`HSResolve.dom_both_framings_no`）。HS543 又说明 `Framings` 未必必需。所以换一条路和补上它同样合法。

## 用的是 REF-X 的成果

`RefRefusals.brief_minv`（#815）：`HFMulti.Steady`、`RefRefusals.plainly`（每次拒绝恰由一条无 Transfer-Encoding、Content-Length 为 0 的响应答复）与 `HFMulti.NoIdled`，给出 `HFMulti.MInv`，其中含归属，**前提里没有任何「两端对请求方法认识一致」的条件**。

它的 `NoIdled` 正好排除本线关心的连接级 408——但**不排除它之前的那段前缀**，而前缀正是那些义务需要归属的地方。

## HS546：在服务器记下 Idled 的那一步处分解

`run_split_before_idle`：若末状态的服务器日志是 `lg ++ [Idled m]`，则这条运行经过一个日志恰为 `lg` 的状态，并从那里走到末状态。用 `HFLimits.sstep_log`（一步要么不动日志，要么追加一条）直接归纳。

注意这与 `HSSplit.run_split_last_record` 不是同一处分解：那条按**客户端归档**的最后一条记录分，这条按**服务器日志**的最后一条分。408 的两边各要一处。

`plainly_jstep`、`plainly_run`：`RefRefusals.plainly_back` 是单步版本，客户端的步骤根本不碰服务器状态，所以条件沿整条运行向前回溯。

## HS547–HS548：前缀的归属，不要 Framings

`idle_prefix_minv`：在那个较早状态上套 REF-X 的定理，得到 `HFMulti.MInv`；`idle_prefix_gotinv` 取出 `HFMulti.GotInv`。**前提里只有 `plainly` 与前缀无空闲 408，没有 `Framings`。**

`after_prefix_gotinv`：本线的 HS516 见证满足条件——它根本不记录任何拒绝，所以 `plainly` 是平凡情形（`plainly_no_refusal`）。这条见证上，前缀的归属因此不再需要两端对请求方法的一致认识。

## HS549：真正被搬掉的一块

`gotinv_recorded`：`GotInv` 自己就给出「客户端已完成的请求下有记录」——不变式把记录条数与那一组的长度绑在一起，而运行里的组从不为空（`HFMulti.vgroups_nonempty`）。

`idle_prefix_records`：于是 `HSResolve.prefix_nonempty` 的内容在前缀上**不需要 `Framings`** 就能得到。原来那条是从 `HFMulti.received_recorded` 来的，而那条要 `Framings`。

## HS550：区间级那一半也走通了

读 `HFMulti.steady_xinv` 的证明会发现，`Framings` 在那里只用来做一件事：在每个状态上取得 `HFMulti.MInv`，然后交给 `HFMulti.client_xstep` 与 `HFMulti.server_xstep`。所以把它换成 `plainly` 加 `NoIdled`，同一个归纳照样走通——`brief_xinv`。`noidled_back` 是配套的单步回溯。

于是 `framings_attrib` 与 `brief_attrib` 给出同一个结论的两条路：

```
Attrib k s := MInv k s /\ XInv k s
Steady + Framings            ⟹ Attrib
Steady + plainly + NoIdled   ⟹ Attrib
```

`idle_prefix_invs` 把两者都落到前缀状态上：末尾是连接级 408 的运行，其前缀同时有 `MInv` 与 `XInv`，前提里没有 `Framings`。

**但这还不能直接插进现有定理。** 本项目自己的那些定理——`HSProjSeq.gs_build`、`HSProjSeq.tables_of_run`、`HSResolve.prefix_tables`，以及 `SOResp` 那一族——都是按 `Framings` **陈述**的。要用第二条路，必须把它们改写成按 `Attrib` 陈述。这是机械工作，但本轮没有做，所以文件和报告都只说「路存在」。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`run_split_before_idle`（运行在服务器记下 `Idled` 的那一步处分解）、`plainly_run`（拒绝的分帧条件沿运行向前回溯）、`gotinv_recorded`（归属不变式自己给出「已完成的请求下有记录」）、`idle_prefix_minv`／`idle_prefix_records`（前缀的归属与记录存在性，不要 `Framings`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除了 `HSResolve.prefix_nonempty` 对 `Framings` 的依赖（在前缀上），并给出前缀的 `GotInv` 与 `XInv`（`idle_prefix_invs`）。`HSResolve.prefix_tables` 本身**仍按 `Framings` 陈述**，所以那一项的依赖要等定理改写之后才算消除。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。五项义务的判定不变；变的是瓶颈的结构：响应级归属现在有两条路（`Framings`，或 `plainly` 加前缀无空闲 408），区间级归属仍只有一条。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **把现有定理按 `Attrib` 改写**：`HSProjSeq.gs_build`、`HSProjSeq.tables_of_run`、`HSResolve.prefix_tables`、`SOResp` 那一族。两条路都通向 `Attrib`，但定理还按 `Framings` 陈述。
2. `HSSplit` 登记的两条接缝（`ncut` 对追加字节的稳定性、读方请求表在末尾步骤中不变）。
3. `RResp5.Agree` 的运行侧（F214–F217）。
4. F231 的区间布局；`HFMulti.Steady` 在 `HSBoth.DomBoth` 上的地位——注意 `plainly` 路线也要 `Steady`。

## HS550：五项义务的逐项判定

主命题 `∀e∈DomBoth, ¬HCCv1.Viol(e)` 仍是 **OPEN**。`dom_both_tail_noviol` 把现状写成一条定理：五项义务成立就给出 `¬Viol`，而**域的前提在证明里根本没用到**——这是现状的记录，不是朝命题迈出的一步。

| 证明义务 | 具体运行上 | `DomBoth` 全域 | 缺的是什么 |
|---|---|---|---|
| `RResolve.Resolves0` | YES | **OPEN** | `HSResolve.resolves_of_run` 要 `Framings` 与 `Steady`；归属现在有两条路通向 `Attrib`，但 `prefix_tables` 还按 `Framings` 陈述 |
| `RHccI.HCCI qok (strip o c)` | YES | **OPEN** | `HSSplit.strip_hcci` 把它归约到较早状态的投影；还差 `HSSafe4.conn_projection_gs` 的归属前提，加两条接缝 |
| `RResolve.StatOK` | YES | **OPEN** | 运行侧已证（`HSResolve.idled_is_408`）；缺状态表与服务器状态码的对应（F231 的状态表部分） |
| `RResolve.FinalOK` | YES | **OPEN** | 运行侧已证（`HSResolve.last_record_final`）；缺同上的对应，以及状态码范围——而该范围语法不保证（`HSResolve.final_status_needs_range`） |
| `RResp5.Agree` | YES | **OPEN** | 完全未动；视图忠实性 F214–F217 |

按 HS543：这五项**整体**是排除 `Viol` 所必需的，所以上表每一行都不能略过；而 `Framings` 与 `Steady` 本身是否必需仍为 OPEN，因此补它们不是唯一出路。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1899 -->
