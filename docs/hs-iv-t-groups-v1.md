<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFree HSGot HSGroups HSHead HSHeadTail HSIdle HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1301 -->

# HTTP 标准安全性 HS-IV-T（第一批）：服务器步的义务由真实转换推出

机证在 `theories/HSGroups.v`（HS412–HS414，9 条）。没有新增执行域。

HS-IV-T 的 HS406–HS411 是 HS-F178 到 HS-F183 的整改，已经随 #737–#742 交付。
本文是 HS412–HS414：**逐个证明服务器转换满足所需的 `HSKeepBut.GroupsKeep`**。

## 1. 为什么这一条值得单独做

HS-F181 说得明白：`HSInduct.ButRun` 是一条**条件**归纳。
它的服务器步要 `HSKeepBut.GroupsKeep`，而此前没有任何结果把它从**真实转换**推出来——
HS397 只证了两种服务器：不再写出任何东西的（`HSFiled.groups_keep_quiet`）、
以及答复已登记在 `s_pre` 里的记录的（`HSFiled.groups_keep_answer`）。

本文把它对**每一个** `HFServerConn.SStep` 证出来，
而且除了一条**当前不变量本来就带着的**前提之外不要任何条件：
客户端不拥有服务器尚未完成的序号（`c_owner k <= vdone s`，
它是 `HFMulti.MInv` 与 `HSIdle.MInvC` 的**第三项**）。

## 2. 服务器步的形状（HS412）

`HSGroups.sstep_said_pre`：`SStep` 的十个构造子里，
七个既不动 `s_said` 也不动 `s_pre`；`W_early` 往 `s_pre` 追加一条；
`W_answer` 与 `W_switch` 把 `s_pre` 合成 `s_said` 的一个新组。没有别的。

`HSGroups.vgroups_grow_at`：无论哪一步，步前指到一个组的序号，
步后仍然指到同一个组，后面至多多出几条响应。**没有任何前提**——
对任何状态的任何一步都成立。

## 3. 义务本身（HS413）

`HSKeepBut.GroupsKeep` 对一步要两件事：每个组都活着且只增不减，
以及客户端已经走过的组一点都不许长。

- 第一件就是 HS412。
- 第二件按 `vdone` 分段：**低于 `vdone`** 的组由 `HFMulti.sstep_vstable`
  保证这一步**一点没动**；**不低于 `vdone`** 的组，客户端还没走过那个序号
  （`c_owner k <= vdone s`），所以那一项空成立。

于是 `HSGroups.sstep_groups_keep`：可达服务器状态上的任何一步，
只要客户端的拥有者序号不超过 `vdone`，`GroupsKeep` 就成立。
`minvc_groups_keep`、`minv_groups_keep` 把这条前提交给不变量自己的第三项，
于是在带 `MInvC`（或 `MInv`）的运行上，这条义务**什么都不要**。

`HSGroups.jstep_server_groups_keep` 是同一件事在联合层：
一条不动客户端的 `HFConn.JStep` 要么就是服务器步，要么客户端那边也没动，两种都保住组。

## 4. 接到归纳上（HS414）

`HSGroups.butrun_server_step`：`BR_server` 的义务不再是对运行的假设，
而是**关于这一步的定理**。`butrun_server_step_minvc` 是它在 `MInvC` 下的形态。

`HSGroups.server_obligation_settled` 把结论写成最直接的形式：
客户端走过的序号上，那个组在这一步之后**一字不差**。

## 5. 这一批没有解决什么

- **客户端的三个构造子**（`BR_file`、`BR_advance`、`BR_move`）。
  它们的义务是拥有者序号上的那条条款，也就是 HS415–HS417；
  `HSBody.starts_at_gotat` 只从一条**没有任何域供给**的前提给出它。
- **拥有者界 `c_owner k <= vdone s` 本身**，在不带 `MInv` 或 `MInvC` 的运行上。
  本文把它当前提，没有证明它由 `HFConn.JRun` 单独推出。
- `HSFixed.DomKeep` 与 `HSFixed.DomShould` 的任何判定。

## 6. 检查

- `scripts/check-hs.sh`：55 个文件通过，本文的 `hs-count` 见页首，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
