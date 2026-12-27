# HS438–HS441：空闲记录与同序号的提前响应组不可能并存

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1379 -->

机证在 `theories/HSIdlePre.v`（12 条，无公理、无 `Admitted`）。
这是评审第三节点名要「正式机证」的那条纯服务器命题，结论与预判一致：**YES**。

## 1. 命题与证明

```coq
Theorem idled_no_pre d s m : SRun d sfresh s ->
  nth_error (s_log s) (s_done s) = Some (Idled m) -> s_pre s = [].
```

**不需要客户端条件，不需要 `HFMulti.GotInv`，不需要执行域。**

理由全在读取规则里：

- `R1_idle` 只能从 `Reading` 产生 `Idled` 记录；
- `W_early` 只能从 `Bodying q` 填 `s_pre`，并且要求 `s_done = length s_log`；
- 从 `Bodying q` 出去，会记日志的只有 `R1_rest`，而它记的正是那个请求的 `Took q`
  （`reads1_bodying_entry`）；从 `Halted` 出去根本记不了日志（`reads1_halted_entry`）。

于是得到不变量（`PreAt`，沿 `SRun` 归纳，`sstep_pre_at` 逐构造子检查）：

```coq
Definition PreAt (s : sconn) : Prop :=
  s_pre s <> [] ->
  (s_done s = length (s_log s) /\ ((exists q, s_mode s = Bodying q) \/ s_mode s = Halted))
  \/ (exists q, nth_error (s_log s) (s_done s) = Some (Took q)).
```

读作：只要有提前响应组开着，前沿那条日志要么还没出现（服务器正在读那个请求的正文，
或者已经停读），要么就是那个请求自己的 `Took`（`pre_entry_took`）。
`Idled` 两头都不沾，所以不可能在前沿。

## 2. HS441：#754 的析取右支没了

```coq
Theorem idle_record_408_any d k s i m r2 : SRun d sfresh s -> GotInv k s ->
  nth_error (s_log s) i = Some (Idled m) -> got_of i (c_got k) = [r2] ->
  rsp_status r2 = 408.
```

和 `HSIdleAnswer.idle_record_408` 比，`i < length (s_said s)` 这个前提**不见了**：
客户端一旦在某序号归档，`filed_needs_group` 逼出该序号有响应组；
那一组唯一可能越过 `s_said` 的情形就是提前组，而本文第 1 节把它排除了
（`idled_index_said`）。另外在这种状态上 `vgroups s = s_said s`（`idled_groups_said`）。

**但 HS-F201 的裁决不变。**`idle_record_408_any` 仍以 `HFMulti.GotInv` 为前提，
而 `HSIdle.gotinv_strict` 从该不变量就能推出整个严格归属目标。
从一个条件性分析里去掉一个情形，不会让它变成无条件的。
`idle_head_gap_closed` 只是把 #754 那条析取写成它现在的样子。

## 3. 定理表

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `reads1_halted_entry` | `Halted` 下记不了日志 | 无 |
| `reads1_bodying_entry` | `Bodying q` 下记的只能是 `Took q` | 无 |
| `reads1_bodying_none`、`reads1_halted_none` | 这两种模式下不记日志的步只能到 `Halted` | 无 |
| `sstep_pre_at`、`srun_pre_at` | `PreAt` 是 `SRun` 的不变量 | 无 |
| `pre_entry_took` | 提前组开着时，前沿日志只能是 `Took` | `SRun` |
| `idled_no_pre` | **HS439–440**：`Idled` 在前沿 ⇒ `s_pre = []` | `SRun` |
| `idled_groups_said` | 该状态上 `vgroups = s_said` | `SRun` |
| `idled_index_said` | 归档所在的空闲序号必在 `s_said` 之内 | `SRun` + `GotInv` |
| `idle_record_408_any` | **HS441**：去掉序号界的 408 判定 | `SRun` + `GotInv` |
| `idle_head_gap_closed` | #754 的析取塌成左支 | `SRun` + `GotInv` |

## 4. 本轮四问

**一、本轮从 HF 协议执行本身新增证明了什么？**
一条纯服务器不变量和它的两个推论：提前响应组开着时前沿日志只能是 `Took`，
所以空闲记录与同序号的提前响应组不可能并存，并且这种状态上
`HFServerConn.vgroups` 恰好就是 `s_said`。全部只要 `SRun`。

**二、本轮成果消除了 HCC 的哪一项具体证明义务？如果没有，为什么仍值得继续？**
没有直接消除。它对 HS-V-A 是直接可用的：把服务器响应实例对齐到已决定的响应组时，
必须知道有没有「已写出但尚未收尾」的提前组，`idled_groups_said` 正是空闲序号上的那个答案。
HCC 对实例区间、顺序和前缀的要求仍未触及。

**三、本轮是否改变了任何安全命题的 YES / NO / OPEN 判定？**
是：「`Idled` 与同序号提前响应组互斥」由预判转为机证 **YES**；
#754 析取的右支被排除，`idle_record_408` 的序号界前提被消去。
`DomShould`、`DomKeep` 的 `IdleHead` 分支仍为 **OPEN**，本轮没有改变它。

**四、距离协议自身的 HCC 安全判定还剩哪些直接障碍？**
第一，也是核心：在冻结域上取得 `HFMulti.GotInv`，或绕开它直接建立 `HSParse.StrictAttrib`。
第二，客户端读取起点与服务器写出起点的对应（HS-F186、HS-F191 的第二与第四层）。
第三，HF 运行到 HCC 观察的投影尚未开始，响应实例的区间与顺序证据还没有来源。

## 5. 检查

- `theories/HSIdlePre.vo` 编译通过。
- `scripts/check-hs.sh`：`ok: 1379`，62 个文件，冻结陈述未变。
- `check-readme-theorems.py`、`entry-docs.py check-pr`：通过。
