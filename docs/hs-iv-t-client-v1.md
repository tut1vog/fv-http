<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFree HSGot HSGroups HSHead HSHeadTail HSIdle HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1316 -->

# HTTP 标准安全性 HS-IV-T（第二批）：客户端自己的每一步

机证在 `theories/HSClient.v`（HS406–HS417，12 条），
外加 `theories/HSStrong.v` 的一处拆分。没有新增执行域，没有新增运行关系。

本文交三件事：HS-F184 的整改、HS-F186 的语义边界、以及
**客户端实际转换（`K_interim`、`K_final`、`K_skip`）接入分离归纳**。

## 1. HS-F184：真实最终归档步骤写进同一条陈述

上一批的 `HSFiled.final_filing_reachable` 把两件事分开摆：
一边算 `HSIdle.dk4 → HSIdle.dk5` 的序号变化，一边给 `HSIdle.dk6` 的可达性。
评审说得对，这样并没有把非空性证据和**相邻的那一步**绑在一起。

现在有两条。先是通用的一条，它不依赖任何具体见证：

```coq
Theorem jrun_final_step c d k s q os r x' kk :
  JRun c d jfresh (k, s) -> reads k -> c_wait k = q :: os ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' kk) ->
  is_final q r = true ->
  exists k', JRun c d jfresh (k', s) /\ JStep c d (k, s) (k', s) /\
    c_got k' = c_got k ++ [(c_owner k, r)] /\ c_owner k' = S (c_owner k).
```

就是说：**任何**可达的联合状态上，只要客户端真的读出了一份最终响应，
那一步就存在，而且它既把记录归在拥有者序号下，又把拥有者序号推进一位。
推进来自 `K_final` 的形状——等待队列少一条、发送记录不变——
加上运行自带的队列事实（`jrun_queue`，由 `HFClientConn.client_waits` 给出，
不是假设）。

然后是评审点名的那个见证，按评审要求的四项并列形式：

```coq
Theorem final_filing_step :
  JRun cl_should srv_lim jfresh (dk4, ds4) /\
  JStep cl_should srv_lim (dk4, ds4) (dk5, ds4) /\
  c_got dk5 = c_got dk4 ++ [(c_owner dk4, r414head)] /\
  c_owner dk5 = S (c_owner dk4).
```

为此 `HSStrong.head_desync_mid` 被拆成两段：
`head_desync_at4`（走到归档前一步的运行）与
`head_desync_step45`（归档那一步本身），原来的陈述由两段接回，一字未改。

`HSInduct.butrun_final_step` 没有动，评审说它接 `BR_advance` 的方式是对的。

## 2. HS-F186：`AlignedAt` 到底说了什么

`HSBody.AlignedAt k w` 只说 `c_in k` 与 `w` **前缀可比**。
评审要求把三层分清楚，本文照做，并把中间一层写成定义：

| 层 | 形式化 | 状态 |
| --- | --- | --- |
| 字节内容前缀可比 | `HSBody.AlignedAt` | 已用于 `SentAs`（#742） |
| 实际消费起点相同 | `SameStart`（本文） | 只证了它蕴涵上一层 |
| 记录来源相同 | 不是字节命题，由 `HSTail.GotAt` 承载 | 与 SD-II 对应时需要 |

```coq
Definition SameStart (k : cconn) (s : sconn) (w : bytes) : Prop :=
  exists before tail, c_all k = before ++ c_in k /\ s_out s ++ s_left s = before ++ w ++ tail.

Theorem same_start_aligned k s w : Begins (c_all k) (s_out s) ->
  SameStart k s w -> AlignedAt k w.
```

反方向**没有证**，而且按评审的理由也不该成立：文本重复时，
可比的字节可以落在两个不同的偏移上。所以凡是要「同一次写出」的结论，
都不能只拿 `AlignedAt`。

## 3. 最终响应的 `GotAt`：推进版本

`HSBody.starts_at_gotat` 只覆盖序号不变的那一步。序号推进时
`HSTail.GotAt` 的最后一项才真正起作用：那一组必须是**写完的**，不只是开了头。
本文补上：

```coq
Theorem starts_at_gotat_advance ro e k k' s q ws w kk r' x' ck :
  StartsAt k s q ws w false kk ->
  ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
  interim (rsp_status r') = false ->
  got_of (c_owner k) (c_got k) = [] ->
  c_got k' = c_got k ++ [(c_owner k, r')] -> c_owner k' = S (c_owner k) ->
  GotAt (c_owner k) k' s.
```

关键的小引理是 `wrote_tail_nil`：`HFDuplex.Wrote` 的首响应若不是中间响应，
它后面就没有别的响应了（`W_interim` 要求首响应是 1xx）。
客户端读出的记录不是中间响应时，由 `SentAs` 的状态分量知服务器那份也不是，
于是那一组恰好一条，`GotAt` 的末项成立。

这条的前提仍然是 `StartsAt`，也就是仍带着 #742 拆出来的
方法相关写出关系 `WroteFor`——本文没有消除它，只是不再漏掉推进那一支。

## 4. HS415–HS417：客户端每一步都落在四个构造子里

这是本批的主结果，按 HS-F181 的要求做：**不新增中间运行关系**，
直接把 `HFClientConn.KStep` 的构造子对到 `HSInduct.ButRun` 的构造子上。

```coq
Theorem kstep_got_owner c k k' : KStep c k k' ->
  (exists done, c_sent k = done ++ c_wait k) ->
  (c_got k' = c_got k /\ c_owner k' = c_owner k)
  \/ (exists r, c_got k' = c_got k ++ [(c_owner k, r)] /\ c_owner k' = c_owner k)
  \/ (exists r, c_got k' = c_got k ++ [(c_owner k, r)] /\ c_owner k' = S (c_owner k))
  \/ (c_got k' = c_got k /\ c_owner k' = S (c_owner k)).
```

四个析取支恰好是 `BR_quiet`、`BR_file`、`BR_advance`、`BR_move` 的形状。
对应关系是：

| 客户端构造子 | 归档 | 序号 | 构造子 |
| --- | --- | --- | --- |
| `K_interim` | 加一条 | 不变 | `BR_file` |
| `K_final` | 加一条 | 加一 | `BR_advance` |
| `K_skip`（升级保持开着） | 不加 | 不变 | `BR_quiet` |
| `K_skip`（其余） | 不加 | 加一 | `BR_move` |
| `K_start`、`K_arrive`、`K_write`、`K_extra` 等其余六个 | 不加 | 不变 | `BR_quiet` |

`K_start` 之所以不动序号，是因为它同时往发送记录和等待队列各加一条。
`K_extra` 的等待队列本来就是空的。

由此得客户端一步：

```coq
Theorem butrun_client_step c d n k k' s : ButRun c d n (k, s) ->
  JStep c d (k, s) (k', s) ->
  (c_owner k <> n -> GotAt (c_owner k) k' s) ->
  ButRun c d n (k', s).
```

注意前提里**没有**服务器侧的任何条件，也没有对 `KStep` 的分类假设：
分类是从转换本身读出来的。对不改变归档与序号的那些步，连 `GotAt` 都不要。

## 5. 一步定理：两侧合起来

和上一批的 `HSGroups.butrun_server_step` 合起来，就是分离归纳的整个步骤情形：

```coq
Theorem butrun_step c d n k k' s s' : ButRun c d n (k, s) ->
  JStep c d (k, s) (k', s') ->
  c_owner k <= vdone s ->
  (c_owner k <> n -> GotAt (c_owner k) k' s') ->
  ButRun c d n (k', s').
```

`HSInduct.butrun_jrun` 把 `ButRun` 送进 `HFConn.JRun`，`butrun_step` 把一步送回来。
所以 `ButRun` 不是比运行更弱的另一个对象，而是
**运行外加逐步的两项条件**：拥有者界，以及归档或推进那一步在拥有者序号处的条款
（`step_obligations_named` 把这句话写成了定理）。

这两项条件都不是本文消除的：

- 拥有者界 `c_owner k <= vdone s`：`HSGroups.owner_bound_not_free` 已经给出反例，
  一般的 `JRun` 给不出它；它来自 `HFMulti.MInv` 与 `HSIdle.MInvC` 的第三项。
- 序号处的条款：第 3 节只在 `StartsAt` 下给出它，而 `StartsAt` 的 `WroteFor`
  半边在冻结域上是否可得，仍然 OPEN（HS-F179、HS-F172）。

## 6. 这一批不主张什么

- 不主张 `DomKeep`、`DomShould` 上的严格归属有任何进展，两者仍然 OPEN。
- 不主张跨方法的一般正文归属。按评审第三节的方向调整，下一批先去判定
  「两侧定界语义一致」与「客户端按 HEAD 读无正文响应」这两种情形
  是否覆盖冻结域要处理的实际读取。
- 不主张 `Idled` 与 HEAD 重合分支已经在运行层判定。那是下一批的第一验收目标；
  本文给的一步定理是做它的前置，不是它本身。

## 7. 检查

- 逐文件编译：`theories/HSStrong.vo`、`theories/HSClient.vo` 均通过。
- `scripts/check-hs.sh`：56 个文件通过，1316 条，本文的 `hs-count` 见页首，冻结陈述未变。
- `check-readme-theorems.py`、`entry-docs.py check-pr`：通过。
- 没有公理，没有 `Admitted`。
