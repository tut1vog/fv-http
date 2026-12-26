<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFree HSGot HSGroups HSHead HSHeadTail HSIdle HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1332 -->

# HTTP 标准安全性 HS-IV-T（第三批）：序号界到底用在哪一步

机证在 `theories/HSLocal.v`（HS-F187、HS-F188，11 条）。
没有新增执行域，没有新增运行关系。

评审的判断是对的：`HSKeepBut.GroupsKeep` 关心的只是
**服务器能不能继续扩展一个客户端已经越过的响应组**，
而大多数转换根本不扩展任何组。本文把序号界的需求压到那一种转换上，
而且顺带去掉了 HS414 还要的服务器可达性。

## 1. 四种形状，只有一种可能出问题

上一批的 `HSGroups.sstep_said_pre` 把十个服务器构造子分成三类。
按本文的用法再细分一次，是四种形状：

| 转换形状 | 组发生了什么 | 要不要序号界 |
| --- | --- | --- |
| `s_said`、`s_pre` 都不变 | 什么都没变 | 不要 |
| 新开一个提前响应组（`W_early`，`s_pre` 从空开始） | 多出一个组 | 不要 |
| 已完成的提前组转为正式组且内容不变（`W_answer` 在 `pre_final` 为真时） | 组一个没动 | 不要 |
| 扩展一个已存在但未完成的提前组 | 末组变长 | **可能要** |

## 2. HS-F187a：没有提前开始的组

```coq
Theorem groups_keep_pre_nil d k s s' : SStep d s s' -> s_pre s = [] -> GroupsKeep k s s'.
```

`s_pre s = []` 时 `HFServerConn.vgroups s = s_said s`（`vgroups_nopre`），
所以任何有索引的组都在 `s_said` 里；而 `sstep_said_grow` 说一步只会往
`s_said` 后面追加，于是 `vgroups_keep_said` 给出
「`s_said` 以内的索引步前步后指到同一个组」，扩张部分为空。

**没有序号界，没有 `HFServerConn.SRun`。**

## 3. HS-F187b：提前开始的组已经完成

```coq
Theorem groups_keep_pre_final d k s s' : SStep d s s' ->
  pre_final (s_pre s) = true -> GroupsKeep k s s'.
```

`pre_final (s_pre s) = true` 时 `W_early` 与 `W_switch` 都被它们自己的前提挡住
（两者都要求 `pre_final (s_pre s) = false`），而 `W_answer` 由 HF-R4
（`pre_final (s_pre s) = true -> ws = [] /\ w = []`）只是把那一组原样登记成正式组。
所以 `sstep_said_pre_final` 只剩两种形状，两种都使 `vgroups` 一字不变。

同样**没有序号界，没有 `SRun`**。

## 4. HS-F187：局部化之后的义务

```coq
Theorem sstep_groups_keep_local d k s s' : SStep d s s' ->
  (s_pre s <> [] -> pre_final (s_pre s) = false -> c_owner k <= length (s_said s)) ->
  GroupsKeep k s s'.
```

和 HS414 比，变了三处：

- 前提只在 `s_pre` 非空且未完成时才被用到；
- 界的右端是 `length (s_said s)` 而不是 `vdone s`——在那一种情形里
  `pre_final` 为假，所以 `vdone s = s_done s`，两者在可达状态上相同
  （`sstep_groups_keep_sharp` 是用 `vdone` 写的版本，经 `HFMulti.said_done` 换过来）；
- **不再需要 `SRun`**。HS414 用 `HFMulti.sstep_vstable` 处理低于 `vdone` 的组，
  那条引理要服务器可达；本文换成「`s_said` 只会追加」这一条纯粹的形状事实，
  可达性就不必了。

联合层与归纳层各有一条对应形态：`jstep_groups_keep_local`
（**不要 `HFConn.JRun`**，而 `HSGroups.jstep_server_groups_keep` 是要的）、
`butrun_server_step_local`、以及 HS417 的局部化版本 `butrun_step_local`。

## 5. HS-F188：序号界失败不等于归属保持失败

评审要求把两件事分开登记，本文把它写成定理：

```coq
Theorem owner_bound_failure_is_not_keep_failure :
  vdone ds4 < c_owner dk6 /\
  (forall s', SStep srv_lim ds4 s' -> GroupsKeep dk6 ds4 s').
```

左边是 `HSGroups.owner_bound_not_free` 的那个反例：HEAD 失步运行里
客户端拥有序号 2，而服务器只完成一个组。右边是本文要说的：
**在同一个状态上，任何服务器转换都仍然保持归属**，
因为 `s_pre ds4 = []`，走的是第 2 节那一条。

所以现有反例只证伪了

> `HFConn.JRun` ⇒ `c_owner k <= vdone s`

而**没有**证伪

> `JRun` 且这一步是服务器步 ⇒ `GroupsKeep`。

后者仍然 OPEN，并且由下面这条定理知道它只可能在一个地方出问题：

```coq
Theorem keep_failure_needs_unfinished_early d k s s' :
  SStep d s s' -> ~ GroupsKeep k s s' ->
  s_pre s <> [] /\ pre_final (s_pre s) = false /\ length (s_said s) < c_owner k.
```

也就是说，要找反例，必须找到一个可达状态，它有一个**未完成的提前响应组，
而客户端已经越过了它**。本文不主张这样的状态存在，也不主张它不存在。

## 6. 这一批不主张什么

- 不主张完整 `HSIdle.MInvC` 已经可以免除。本文只处理服务器步的那一项义务；
  客户端步在拥有者序号处的条款仍然只在 `HSBody.StartsAt` 之下给出（#748）。
- 不主张 `DomKeep`、`DomShould` 有任何进展，两者仍然 OPEN。
- 不主张那条未完成提前组的情形在冻结域上不出现；判定它正是下一步该做的事。

## 7. 检查

- 逐文件编译：`theories/HSLocal.vo` 通过。
- `scripts/check-hs.sh`：57 个文件通过，1332 条，本文的 `hs-count` 见页首，冻结陈述未变。
- `check-readme-theorems.py`、`entry-docs.py check-pr`：通过。
- 没有公理，没有 `Admitted`。
