# HS-V-A：两组回归，与 HS-V-A 的收束（HS464、HS465）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjIc HSProjIg HSProjNone HSProjReq HSProjResp HSProjWf HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1476 -->

新文件 `theories/HSProjEx.v`（6 条）与 `theories/HSProjDiff.v`（4 条），无公理、无 `Admitted`。

## 1. HS464：正常执行判安全，两条见证

HS463 证的是一类执行上的判定；这一轮证明这一类非空，用的是 `HFMultiEx` 的客户端与源站上的两条具体运行：

- `two_safe`：流水线运行 `HFMultiEx.two_k` ／ `HFMultiEx.two_s`——两个 GET 连着发出，两个都被当作请求读到、都得到回答、两条响应都被客户端读到并归档；
- `one_safe`：单次交换。本文用 `one_done` 现建的（与 `HFMultiEx.two_done` 同样的步骤，只有一个请求），`Steady`、`HFMulti.Framings`、`c_owner = 1` 全部给出。

两条都满足 `HSProjConn.conn_projection_safe` 的每一项条件，于是它们投影出的观察裁决为 `HSHccFix.HSafe`。条件是在具体状态上核对的，不是假设的：日志里只有 `Took`、客户端每条响应一条记录且没有多余记录、服务器没有部分读取也没有正在写的组。

## 2. HS465：差异回归，空闲 408 的联合见证

`idle_joint` 在**同一个形式执行**上给出：

| 成分 | 结论 |
| --- | --- |
| `HFConn.JRun` | 成立（`HFMultiEx.idle_crosses` 的运行） |
| `¬ SDCore.ChainSmuggling` | 成立（`HSJoint.hs_conn_no`） |
| `HFMulti.GotInv` ／ `HSParse.StrictAttrib` | 成立（`HSIdle.gotinv_strict`） |
| `RHccI.ObsWF`、`RHccI.Known`、`HSProjNone.IgTagOk` | 成立 |
| `inst_at (ig o) 0 = []` | 成立——408 只能标 `None`（HS462），所以请求 0 名下没有任何响应实例 |
| `recs_at (ic o) 0 <> []` | 成立——客户端确实把 408 归档在请求 0 名下（`c_got k = [(0, r408)]`） |
| `RHccI.HCCI` | **不成立** |

也就是用户要求的那个联合反例：同一次执行上「合规执行 ∧ 无走私 ∧ 严格归属 ∧ ¬HCC」。顺带补上了 HS-IV 登记为 OPEN 的那一项——客户端**真的**在该序号下归档了 408，这里是具体运行，不再是前提。

## 3. 这条结论的性质，以及不可转移声明

SD-II 已裁决（R-III-7）这是**候选误判了这次执行，不是协议缺陷**，并且用户已正式批准冻结 HCC v1，其中空闲 408 判为安全。因此：

> **旧版候选 `RHccI`（HS451 固定、#755）上的这个反例，不是 HCC v1 的反例。**

保留它的理由只有一个：HS 被要求不得靠把这次执行移出域外来换取正面结论。执行留着，判定照报，对 `HCCv1.Safe` 的重新核对是下一阶段的第一项工作——`theories/HCCv1.v` 还在 #762 里没进 main，本线的四项检查会拒绝依赖 main 之外的模块，所以切换放在它合入之后。

同时记下用户在第三节定的规矩：`¬Safe(e) ⇏ Viol(e)`。本线此后不把观察不足、观察不良构或证明未完成写成 desync。

## 4. HS-V-A 的收束判定表

| 命题 | 判定 | 依据 |
| --- | --- | --- |
| 投影里出现的每一条完整读取都有对应的 HF 读取 | YES | HS454–457 |
| `NoLateTook` 下所有完整读取都进入投影 | YES | `HSProjReq.ir_of_complete` |
| 任意 `JRun` 的所有完整读取都进入投影 | OPEN | F210；见证 `HSProjFix.late_took_dropped` |
| 请求侧 `ILAlign`、`ILSem` 只靠 `JRun` | YES | `HSProjReq.proj_align`、`proj_sem` |
| 响应实例有自己的区间、条数与顺序正确 | YES | HS458–459 |
| 客户端记录与服务器实例携带同一张区间表 | YES（两侧都完成的组） | HS460 |
| `ObsWF` 请求侧、`Known` | YES | HS461 |
| 连接级响应必须标 `None` | YES | HS462 |
| 整条连接的观察存在且 `HCCI` 成立 | YES（条件见 HS463 条件表） | HS463 |
| 正常执行判安全，见证非空 | YES（单请求与流水线各一条） | HS464 |
| 具体见证把 `ig`、`ic`、`ip` 绑到那次执行上 | NO（对外陈述只保留了 `iw`、`ir`） | F211；由 HS476–HS480 交付 |
| 空闲 408 的联合反例 | YES（在 `RHccI` 上；按 SD-II 属候选误判） | HS465 |
| 部分读取时的 `ip` | OPEN | HS457 剩余 |
| `Refused` 组的投影 | 已定：记 `Some i`（请求级），连接级 `None` 只能是起终止作用的 408 | SD-II 对 F212 的答复；`HSProjFix.refused_is_asked` |
| 对 `HCCv1.Safe` 的判定 | 进行中 | #762 已合入 main；HS473–HS490 |

## 5. 本轮四问

1. **从 HF 协议执行本身新增证明了什么？** 两条具体运行满足整条连接投影的全部条件并被判安全；以及空闲 408 那条运行上，`JRun`、无走私、`GotInv`、严格归属与 `¬HCCI` 同时成立。
2. **消除了 HCC 的哪一项具体证明义务？** 消除了「正面判定是否空真」这一项（HS463 的条件集可满足），并补上了 HS-IV 登记为 OPEN 的「客户端是否真会在该序号归档 408」。
3. **是否改变了任何安全命题的 YES/NO/OPEN 判定？** 两项：正常执行的安全判定从「条件成立则 YES」变成「有具体见证的 YES」；联合反例从 OPEN 变为 YES（限于 `RHccI`，并已声明不可转移到 HCC v1）。
4. **距离协议自身的 HCC 安全判定还剩哪些直接障碍？** (a) 候选换到 `HCCv1.Safe` 并重新核对本轮两类结论；(b) 部分读取时的 `ip`（HS457 剩余）；(c) `Refused` 组的投影；(d) 把 HS463 的条件逐条削弱，看哪些能从 HF 不变式推出（尤其「客户端没有在覆盖范围外归档记录」）。
