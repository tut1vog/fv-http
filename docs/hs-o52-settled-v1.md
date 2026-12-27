<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHead HSHeadTail HSIdle HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1339 -->

# HS-O52 接入：服务器步只问它答复的那个位置

机证在 `theories/HSFramed.v`（5 条）。没有新增执行域，没有新增运行关系。

HF-O52 在 HF 一侧已经关闭（#733）：`HFMulti.server_step_at` 跨一次服务器转换
保持联合不变量，而**只在答复序号真的推进时**要求那个序号上的分帧一致。
HS 这边原来把 `HSTimeout.ServerStepLocal` 当作接口命题，
由 `HSTimeout.locrun_minvc`、`HSDrift.locrund_minvc` 及其后的严格归属定理
作为外部前提一路带着。本文把它证出来，那些定理因此无条件成立。

## 1. 证明的三段

证明由 HF 线交接，在这里对照合入后的 HF 重新检查并编译通过：

| 情形 | 依据 |
| --- | --- |
| 写侧已关闭 | `HSIdle.server_step_shut`，不变量白给 |
| 被答复的位置上有一条请求 | HF 自己的 `HFMulti.server_step_at`，再由 `HSIdle.minv_minvc` 把结果换回来 |
| 那里没有提前决定的东西 | 只能答复连接自身的记录，两个构造子（`W_answer`、`W_switch`）手工处理，用 `HSIdle.ahead_snoc_idle` |

第三段的关键是：`HSIdle.MInvC` 的第二个分量说提前登记的记录必有对应请求，
所以当 `nth_error (c_sent k) (s_done s)` 为 `None` 时 `s_pre s` 只能是空，
于是 `HFServerConn.vgroups` 就是 `s_said`，可以直接按「组只会往后追加」处理。

按评审的要求，`HFMulti.MInv` 与 `HSIdle.MInvC` 之间的转换证明保留原样
（`minvc_open_minv`、`minv_minvc`），没有绕开。

## 2. 结果

```coq
Theorem server_step_local : ServerStepLocal.
```

于是四条推论不再带接口前提：

| 定理 | 原形式 | 现在 |
| --- | --- | --- |
| `locrun_minvc_now` | `HSTimeout.locrun_minvc` 要 `ServerStepLocal` | 只要 `obeys (c_lv c) Should` 与 `LocRun` |
| `locrun_strict_now` | 同上 | 同上 |
| `locrund_minvc_now` | `HSDrift.locrund_minvc` 要 `ServerStepLocal` | 只要 `LocRunD` |
| `locrund_strict_now` | 同上 | 同上 |

`strict_without_interface` 把其中最强的一条单独写出来，
条件要列全（HS-F194）：`HSDrift.LocRunD` 的客户端构造子除了「不漂移」
还要求 `HSMinv.IdleFramings k' s`——**在每一个空闲条目的序号上，
条目记下的定界方法与那里的请求方法在「是不是 HEAD」这件事上一致**。
所以准确的说法是：客户端步不漂移且满足 `IdleFramings`、
服务器步在它答复的那个序号上分帧一致时，有严格响应归属，
没有任何外部接口假设。这条补充不是细节：下一阶段处理的
`Idled` 与 HEAD 的分帧不一致，正是 `IdleFramings` 失效的那种情形。

## 3. 剩下的局部分帧义务

本文消除的是**接口假设**，不是证明义务。

- `HSTimeout.ServerNeedsPre k s s'` 就是 `HSMinv.FramingsAt (s_done s) k s'`，
  即「答复序号上的分帧一致」。它仍然是 `LocRun`、`LocRunD` 的转换条件之一，
  冻结域上是否可得没有在这里回答。
- HS-F172 的问题原样留着：`HSIdle.MInvC` 在 `HSFixed.DomKeep`、
  `HSFixed.DomShould` 上是否过强仍然 OPEN。
- 本文不碰拥有者界的事（见 HS-F187、HS-F188 与 `hs-iv-t-local-v1.md`），
  也不把拥有者界当成 `HSKeepBut.GroupsKeep` 的必要条件。

## 4. 没有改 `HSIdle.server_step_free`

评审提到把 `HSIdle.server_step_free` 的两处调用换成局部版本。
这里采取的做法是把局部版本整条证明放在新文件里，
`HSIdle` 一字未动：`server_step_free` 的两处调用用的是全局 `Framings`，
而它本身仍然是 `HSTimeout.server_step_local_holds_of_framings` 的依据，
与本文的 `server_step_local` 并存，互不替代。
这样做的原因是 `HSIdle` 被三十多个文件引用，改它的签名会牵动整条链，
而要消除的那个接口假设在新文件里就能消除干净。

## 5. 分支里的那次合并

这条分支上有一次 `origin/main` 的合并，为的是用上 #733 的
`HFMulti.server_step_at`：本线前面几个 PR 是在 #733 合入之前拉出来的。
合并之后库里生成的入口文档（`docs/results.md` 等六个）按 main 当时的内容复位，
本 PR 自己只改 `docs/entry/hs.md`。

## 6. 检查

- 逐文件编译：`theories/HSFramed.vo` 通过。
- `scripts/check-hs.sh`：58 个文件通过，1339 条，本文的 `hs-count` 见页首，冻结陈述未变。
- `check-readme-theorems.py`、`entry-docs.py check-pr`：通过。
- 没有公理，没有 `Admitted`。
