# HS431–HS435：服务器空闲掉一个 HEAD 之后，客户端就停在那里

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1367 -->

机证在 `theories/HSIdleFrozen.v`（8 条，无公理、无 `Admitted`）。
前一批 [`hs-iv-u-idle-answer-v1.md`](hs-iv-u-idle-answer-v1.md) 判了空闲序号的两侧，
这一批做运行层，并给 `HSFixed.DomShould`、`HSFixed.DomKeep` 的 `IdleHead` 分支一个结论。

## 1. 支点：空闲记录永远不是为 HEAD 定界的

`HFServerConn.idle_framed` 说，服务器在空白输入上做的记录，其定界方法既不是 HEAD 也不是
CONNECT。HS-IV-O 已经用它证过 `HSRefuse.HeadKnown`、`HFMulti.Framings`、`HSIdle.BodyAgrees`
在这种状态下都失败（`HSClose.idle_head_breaks`）。

这一批把同一个支点用到 `HSMinv.IdleFramings` 上。那个条件要求
`bytes_eqb m s_HEAD = bytes_eqb (req_method q) s_HEAD`；当该序号上的请求是 HEAD 时，
右边是 `true`，于是它要求那条空闲记录正是为 HEAD 定界的——而 `idle_framed` 恰好否掉这一点。

```coq
Theorem idle_head_not_idle_framings c d k s i m q :
  JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD -> ~ IdleFramings k s.
```

**这对任何 `HFConn.JRun` 都成立，不要求域、不要求不变量。**

## 2. HS431–HS432：这条路线上客户端走不动了

`LD_client` 的最后一个前提正是 `IdleFramings k' s`。客户端的请求表只增不减
（`kstep_sent_at`，由 `HSLimit.kstep_sent_pre` 得到），所以那个 HEAD 仍在原序号上，
第 1 节的否定对步后状态同样成立：

```coq
Theorem locrund_no_client_step_at_idle_head c d k k' s i m q :
  JRun c d jfresh (k, s) -> KStep c k k' -> Begins (c_all k') (s_out s) ->
  FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) ->
  nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q ->
  req_method q = s_HEAD -> ~ IdleFramings k' s.
```

`locrund_idle_head_frozen` 把前提换成 `HSDrift.LocRunD` 本身。结论是：
**一条 `LocRunD` 运行走到「某个 HEAD 的序号上已有空闲记录」这个状态之后，就不能再接客户端步。**
`HSTimeout.IdleHead` 定义的就是这个状态（`locrund_idle_head_is_frozen`）。

#751 证出 `HSFramed.locrund_strict_now` 之后，这条路线上的严格归属已经是无条件成立的；
`locrund_idle_head_strict` 把这一条和本节的否定写在一起。

**按 HS-F200 限定范围**：本节证的是「到了这个状态之后不再有该路线的客户端步」。
它**没有**说客户端此前没有在那个序号上归档过——那需要单独证明。
它也**没有**使这条运行的前缀作废：进入该状态之前的那一段仍然适用 `LocRunD`，
前缀上已经建立的不变量照样可以用。

## 3. HS433：这不是「证明了安全」，是「证明了这条路线碰不到它」

必须讲清楚归结方向。第 2 节证的是**路线自己的客户端条件在该状态上失败**，
不是「客户端在该状态上归档会出错」，也不是「空闲 HEAD 序号是安全的」。
`HSFramed.locrund_strict_now` 的归属结论来自 #751 的接口消除，与本节无关；
本节只是说明这条路线上该分支为什么不花代价。

反过来说，这也是一个**负面结果**：`LocRunD` 路线不可能从该状态起继续覆盖 `IdleHead` 分支，
因为该分支的定义状态与这条路线的客户端条件直接相斥（`idle_head_rules_out_locrund_route`）。
这不是「还没证」，是「证明了这条路从这里起走不通」；
按 HS-F200，这只限定了该状态之后，前缀那一段不受影响。

## 4. HS434–HS435：`DomShould` 与 `DomKeep` 的 `IdleHead` 分支仍为 OPEN

两个域都不要求 `HSMinv.IdleFramings`，所以第 2 节的冻结对它们不适用，
而第 3 节说明也不能靠那条路线补上。判定仍是 **OPEN**。

缺口现在是一句话。若客户端在一个空闲 HEAD 序号上归档了一条记录，则二者必居其一：

```coq
Theorem idle_head_gap_is_the_pre_group d k s i m q r2 :
  SRun d sfresh s -> GotInv k s -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD ->
  got_of i (c_got k) = [r2] ->
  rsp_status r2 = 408 \/ (i = length (s_said s) /\ s_pre s <> []).
```

左支是已经判掉的情形（`HSIdleAnswer.idle_record_408`：记录就是服务器决定的那条 408），
右支是「序号正是前沿那一个，而 `s_pre` 非空」。

**按 HS-F201，撤回「OPEN 的只剩右支」这个说法。**理由有三：

1. 本定理以 `HFMulti.GotInv` 为前提，而 `HSIdle.gotinv_strict` 说
   `JRun ∧ GotInv ⇒ StrictAttrib`——一旦在冻结域上拿到这个不变量，整个目标就已经达成。
   所以这条析取**不能**把冻结命题归结到 `s_pre` 那一支。
2. 右支只说存在提前响应组，**没有**给出 `pre_final (s_pre s) = false`，
   所以不能把它描述成「尚未收尾的那一组」。
3. 两个域的缺口照旧：在它们上面取得 `GotInv` 本身就是全部问题。

## 5. 不能读成什么

- 不能读成「`IdleHead` 分支是安全的」。第 2 节是路线的条件失败，不是归属成立。
- 不能读成「`IdleFramings` 失败说明 SD 1.0 有请求走私反例」。这是**辅助条件**的失败，
  与 `HSMain` 的结论无关；`HSClose.idle_head_witness` 那条运行上严格归属照样成立。
- 不能读成「`DomShould`、`DomKeep` 接近判定」。它们在这一支上仍是 OPEN，
  第 4 节只是一个带 `GotInv` 的情形二分，不是把缺口收窄到某一支（HS-F201）。
- 不能读成「客户端此前也没有在那个序号归档过」。第 2 节只管该状态之后（HS-F200）。

## 6. 定理表

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `idle_head_not_idle_framings` | 空闲 HEAD 序号上 `IdleFramings` 失败 | `JRun` |
| `kstep_sent_at` | 客户端步保留已发请求在原序号 | `KStep` |
| `locrund_no_client_step_at_idle_head` | **HS431**：该状态上客户端步不满足 `LD_client` 末项 | `JRun` + 步的其余前提 |
| `locrund_idle_head_frozen` | **HS432**：写成 `LocRunD` 的形态 | `LocRunD` |
| `locrund_idle_head_strict` | 该路线上归属成立，且该状态上 `IdleFramings` 失败 | `LocRunD` |
| `locrund_idle_head_is_frozen` | **HS433**：以 `IdleHead` 为前提的形态 | `LocRunD` |
| `idle_head_rules_out_locrund_route` | 该路线从该状态起不能继续覆盖这一分支（负面结果） | `JRun` |
| `idle_head_gap_is_the_pre_group` | 条件性的情形二分，不是对冻结命题的归结 | `SRun` + `GotInv` |

## 7. 下一步

- 先独立判定一条纯服务器命题：可达状态上 `s_done` 处的条目若是 `Idled m`，是否必有 `s_pre s = []`。
  若成立，第 4 节的右支被直接排除（HS438–HS441）。
- 与之独立的是运行层的 `HFMulti.GotInv` 缺口：在冻结域上如何取得它，
  或如何绕开它直接建立 `HSParse.StrictAttrib`。这是本分支真正剩下的问题。
- 起点对应（HS-F186、HS-F191 的第二与第四层）仍未证，与本批无关但仍是总缺口。

## 8. 本轮四问（HS436 起的固定格式）

**一、本轮从 HF 协议执行本身新增证明了什么？**
一条纯 HF 语义的否定：在**任何** `HFConn.JRun` 上，只要某个 HEAD 的序号上已有空闲记录，
`HSMinv.IdleFramings` 就失败（`idle_head_not_idle_framings`，支点是 `HFServerConn.idle_framed`，
不要求域、不要求不变量）。由它得出 `HSDrift.LocRunD` 在该状态之后接不了客户端步。

**二、本轮成果消除了 HCC 的哪一项具体证明义务？如果没有，为什么仍值得继续？**
没有消除任何一项，而且它是一个**负面**结果：`LocRunD` 这条路线从该状态起走不通。
仍值得的理由是它关掉了一条路：HS-V 不必再尝试用 `IdleFramings` 覆盖这一支，
而「空闲记录永远不是为 HEAD 定界的」这条 HF 事实，在 HS-V-A 提取服务器响应实例、
区分连接级响应与请求级响应时会直接用到。

**三、本轮是否改变了任何安全命题的 YES / NO / OPEN 判定？**
是：`IdleHead ⇒ ¬IdleFramings`（在 `JRun` 上）判为 **YES**。
`DomShould`、`DomKeep` 的 `IdleHead` 分支仍为 **OPEN**，而且按 HS-F201，
本轮**没有**使这个缺口收窄。

**四、距离协议自身的 HCC 安全判定还剩哪些直接障碍？**
第一是在冻结域上取得 `HFMulti.GotInv`，或绕开它直接建立 `HSParse.StrictAttrib`——
`HSIdle.gotinv_strict` 表明前者一旦拿到，目标就已达成，所以这是整个分支的核心障碍。
第二是一条待机证的纯服务器命题：`s_done` 处的条目若是 `Idled m`，是否必有 `s_pre s = []`。
第三是 HF 运行到 HCC 观察的投影尚未开始，响应实例的区间与顺序证据还没有来源。
