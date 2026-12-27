<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHead HSHeadTail HSIdle HSIdleHead HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1345 -->

# HTTP 标准安全性 HS418–HS420：Idled–HEAD 分支的运行层

机证在 `theories/HSIdleHead.v`（6 条）。没有新增执行域，没有新增运行关系。

> **更正（HS-F195、HS-F196，见 [`hs-iv-u-idle-answer-v1.md`](hs-iv-u-idle-answer-v1.md)）**
> 本文原先说「这一支归结为 `HeadGroupSingle` 一条义务」，这个说法撤回：
> 机证给出的是 `HeadReadAt ⇒ HeadGroupSingle ∧ GotAt`，反方向没有证，
> 而且 `HeadReadAt` 还包含客户端恰好归档一条、用同一段头部字节解析、状态码非 101，
> 运行层结论另外还要 `ButRun`。另外本文原先说「带正文的拒绝不是这种形状」，
> 这也撤回：`HSRHead.HeadOctets u r` 只说 `u` 以 `r` 的头部开头、后面还可以有剩余字节，
> 并不要求响应没有正文。

**先说结论的边界**：本文**没有**把 `HSTimeout.IdleHead` 登记为已判定。
已判定的是给定 `HeadReadAt` 之后这一支要什么、不要什么——
特别是不需要 HS-F179 点出的那个方法相关的写出条件。

## 1. 为什么 HEAD 这一支可以绕开方法条件

HS-IV-R 的 `HSHeadTail.gotat_head_index` 说：在 HEAD 的序号上，
`HSTail.GotAt` 的条款由头部本身给出。理由是客户端那份记录没有正文可争
（`HSHeadTail.head_no_body`），而分帧唯一可能起作用的情形是 101，
已被 `HSHeadTail.head_not_tunnel` 排除。

所以这一支不经过 `HSBody.StartsAt`，也就不带 `HFDuplex.Wrote`。

## 2. 分支需要的那一件事

```coq
Definition HeadReadAt (i : nat) (k : cconn) (s : sconn) : Prop :=
  exists u r r2 y rq eof x2 c2,
    nth_error (vgroups s) i = Some [r] /\ got_of i (c_got k) = [r2] /\
    HeadOctets u r /\ Resp rq eof s_HEAD (u ++ y) r2 x2 c2 /\ rsp_status r2 <> 101.
```

由它直接得到三件事：

| 定理 | 内容 |
| --- | --- |
| `head_read_gotat` | **HS418**：序号处的条款成立 |
| `butrun_head_file` | **HS419**：在 HEAD 序号上归档的一步延长分离归纳 |
| `butrun_head_strict` | **HS420**：豁免序号就是 HEAD 序号时，整条运行严格归属 |

`butrun_head_file` 值得单独看一眼：

```coq
Theorem butrun_head_file c d n k k' s u r r2 y rq eof x2 c2 :
  ButRun c d n (k, s) -> JStep c d (k, s) (k', s) ->
  nth_error (vgroups s) (c_owner k) = Some [r] ->
  got_of (c_owner k) (c_got k) = [] ->
  c_got k' = c_got k ++ [(c_owner k, r2)] ->
  HeadOctets u r -> Resp rq eof s_HEAD (u ++ y) r2 x2 c2 -> rsp_status r2 <> 101 ->
  ButRun c d n (k', s).
```

没有对齐前提，没有 `StartsAt`，也不管这一步是不是推进了序号——
`HSClient.butrun_step` 只要序号处的条款，而这里条款是头部层面的事。

`idle_head_run_strict` 把两边合起来：要么那个序号上有这样的读取，
要么客户端在豁免序号上什么都没归档且没越过它
（`HSInduct.butrun_strict_quiet`），两种情况都给出严格归属。

## 3. 剩下的义务，写清楚

```coq
Definition HeadGroupSingle (i : nat) (s : sconn) : Prop :=
  exists u r, nth_error (vgroups s) i = Some [r] /\ HeadOctets u r.
```

`idle_head_obligation_named` 把它单独拎出来。注意方向：它证的是
`HeadReadAt` 蕴涵这一条，不是反过来（HS-F195）。
`HeadGroupSingle` 本身甚至**不是必要条件**——
`HSIdleAnswer.head_group_single_not_necessary` 给出一条可达且严格归属的运行，
它的空闲 HEAD 序号上一个响应组都没有。

所以准确的登记是：

| 命题 | 判定 |
| --- | --- |
| HEAD 序号上的条款由头部给出 | YES（HS-IV-R，本文复用） |
| 在 HEAD 序号上归档的一步延长分离归纳，且不需要方法相关写出条件 | YES |
| 豁免序号为 HEAD 序号时整条运行严格归属 | YES（给定 `HeadReadAt`） |
| 冻结域给出 `HeadGroupSingle` | 见下一批：服务器已答复时 YES，无条件时 NO |
| `HSTimeout.IdleHead` 这一类整体判定 | **OPEN** |

## 4. 检查

- 逐文件编译：`theories/HSIdleHead.vo` 通过。
- `scripts/check-hs.sh`：59 个文件通过，1345 条，本文的 `hs-count` 见页首，冻结陈述未变。
- `check-readme-theorems.py`、`entry-docs.py check-pr`：通过。
- 没有公理，没有 `Admitted`。
