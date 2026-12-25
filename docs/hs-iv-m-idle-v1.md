# HS-IV-M：HS273a——允许连接级记录越过请求数的不变量

评审把 HS273 拆成四项（a 定义不变量、b 服务器侧保持、c 客户端侧保持、d 恢复 `StrictAttrib`），并要求「不允许通过额外禁止客户端正常行为来恢复定理」。本文是 HS273a，外加 b、c 两项的边界勘定：**两处尚未覆盖的状态都被写成了确切的命题，而不是含糊带过。**

## 1. 为什么只差一件事

`HSFree.client_step_free`（本轮前一批）已经证明：`HFMulti.MInv` 在**客户端一侧完全不需要**那个数量界。服务器一侧按 HF 的脚本只用它做一件事——「服务器将要回答的那条记录，在同一序号上有客户端的请求」，随后 `HFMulti.group_client` 才能把那一组按该请求的方法读出来。而 `HSFree.answer_has_request` 说，唯一可能没有请求的记录就是连接自己那条 408（`HFSeq.Idled`），它坐在序号 `length (c_sent k)` 上。

所以要做的是给 `HFMulti.Ahead` 增加「前方那段文本是服务器为连接自己那条记录决定的那一组」这种情形。

## 2. 不变量

```coq
Definition Crossing (k : cconn) (s : sconn) (T : bytes) : Prop :=
  nth_error (c_sent k) (c_owner k) = None /\ S (c_owner k) = s_done s /\ got_of (c_owner k) (c_got k) = [] /\
  s_write s <> WOpen /\
  exists m ws r w dd kk u, nth_error (s_log s) (c_owner k) = Some (Idled m) /\ nth_error (s_said s) (c_owner k) = Some ws /\
    ws = [r] /\ rsp_status r = 408 /\ Wrote m false ws w dd kk /\ w = u ++ T.

Definition Spent (k : cconn) (s : sconn) (T : bytes) : Prop :=
  S (c_owner k) = s_done s /\ got_of (c_owner k) (c_got k) = [] /\ s_write s <> WOpen /\ T = [] /\
  exists m, nth_error (s_log s) (c_owner k) = Some (Idled m).

Definition AheadX (k : cconn) (s : sconn) (T : bytes) : Prop := Ahead k s T \/ Crossing k s T \/ Spent k s T.
Definition MInvX (k : cconn) (s : sconn) : Prop :=
  GotInv k s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ AheadX k s T).
```

`u` 是客户端已经当作无主字节取走的那一部分，`T` 是还在前方的那一部分。`s_write s <> WOpen` 不是额外假设：那条记录是日志最后一条（`HFSeq.sequence_idled_last`），而 `W_take` 走 `E_idle` 时总把连接标为 due，于是 `W_answer` 的前提 `(s_due s = true -> S (s_done s) = length (s_log s) -> cl = true)` 逼出 `cl = true`，写方必然不再 `WOpen`。

`minv_minvx` 证明这是 `MInv` 的**推广**（每个满足 `MInv` 的状态都满足 `MInvX`），`minvx_fresh` 给出初始状态。HF 的 `MInv` 与 `Ahead` 原定义一字未动，按评审要求推广版本放在 HS 自己这边。

## 3. 客户端各步对这一情形做了什么

- 不动请求、记录与 owner 的步（`K_arrive`、`K_end`、`K_write`、`K_quiet`、`K_close`）：情形原样保留，`crossing_client`、`spent_client`。
- 读取步（`K_interim`、`K_final`、`K_skip`）：**不可能发生**。它们要求 `c_wait k = q :: os`，于是 owner 处有请求，而这一情形说那里没有：`crossing_no_read`。
- `K_extra`：它把 `c_in k` **整段**取走，于是已取走的部分变长、前方剩下尾巴：`crossing_extra`。
- `K_start`：客户端在那个序号上登记了请求。**只要客户端还没取走这一组的任何字节**，`HFMulti.group_client` 就把那条 408 按该请求的方法读出来，`HFMulti.ahead_some` 适用，情形退回 `Ahead` 本身：

```coq
Lemma crossing_ahead c d k k' s T q : JRun c d jfresh (k', s) -> Framings k' s -> Crossing k s T ->
  c_owner k' = c_owner k -> c_got k' = c_got k -> nth_error (c_sent k') (c_owner k) = Some q ->
  (forall m ws w dd kk u, nth_error (s_said s) (c_owner k) = Some ws -> Wrote m false ws w dd kk -> w = u ++ T -> u = []) ->
  Ahead k' s T.
```

这正是评审预判的「`K_start`、`K_extra` 与 `c_owner` 要联合检查」。注意 `Framings` 是对 `k'`（**后**状态）要的；运行层面的归纳里前后两个状态的 `Framings` 都在手上（`HFMulti.jstep_framings` 向后继承），所以这不是新前提。

## 4. 还差的两处，写成确切命题

**（一）客户端已取走这一组的一部分，然后又登记了请求。** `u <> []` 时前方那段是「头部已经被丢掉的一组的真尾巴」，`AheadX` 的三支都不覆盖它。要走到这个状态只能经由 `K_extra`，而 `HFAssoc.Unowned` 在 `n <> CStop` 时只有两种来路：输入是空白（`U_blank`），或者客户端不遵守 `Should`（`U_adrift`，见 `HFAssoc.unowned_should`）。所以该查的是「空白尾巴」与「宽松客户端」这两种。本文把要证的东西写成：

```coq
Definition StaleAhead : Prop :=
  forall c d k s T, JRun c d jfresh (k, s) -> Framings k s -> Crossing k s T ->
    (exists q, nth_error (c_sent k) (c_owner k) = Some q) -> forall i r, RespRead k i r -> i < c_owner k.
```

即：这种状态下客户端在 owner 处**记不下**任何响应。预定的工具是 `HSPartial`（`HSPartial.partial_no_record`、`HSPartial.no_early_read` 已经证明客户端从残缺文本里记不下响应）。本文**没有**证它，也**没有**把它当作假设用在任何定理里。

**（二）流水线情形下 `HFMulti.Later` 也要推广。** 如果客户端的 owner 落后（`c_owner k < length (c_sent k)`，还有请求没读完），而服务器把两条请求都答完之后又答了那条 408，那么新状态里 `Ahead` 第二支的 `Later` 要覆盖区间 `[S owner, s_done)`，其中最后一个序号就是那条没有请求的记录——`HFMulti.Later` 的 `L_cons` 要求每个序号上都有请求，所以覆盖不了。这一支需要一个允许**最后一项**是连接级记录的 `LaterX`，以及对应的 `ahead_snoc`。本文没有做。

所以 HS273b 目前只覆盖得了一半：从 `Crossing` 或 `Spent` 出发，会破坏它们的服务器步（`W_take`、`W_answer`、`W_switch`）都要求 `s_write s = WOpen`，与 `s_write s <> WOpen` 矛盾，其余的服务器步（`W_arrive`、`W_end`、`W_write`、`W_shut`、`W_gone`）都不动 `s_log`、`s_done`、`s_said`，情形原样保留；**从 `Ahead` 出发**走到 `Crossing` 的那一步，正是上面第（二）条卡住的地方。

## 5. 写准的限制

- 本文**没有**消除任何已有定理的 `Steady` 前提，也没有证出 `JRun ∧ HeadKnown → StrictAttrib`。HS273d 一步未做。
- 本文**没有**对客户端加任何额外限制。第 4 条（一）里提到的「遵守 `Should`」只是**指出反例该往哪里找**，不是定理的前提；如果最后发现宽松客户端确实使归属命题失效，按评审的要求应当保留该执行并正式判定 NO。
- `Crossing` 里的 408 与 `HFMultiEx.idle_crosses` 那条交叉**不是**一回事：那里的 `Idled` 序号是 0 而请求数是 1，落在请求数**以下**；这里的序号**等于**请求数。
- 没有改动任何冻结文本，也没有改 HF 的定义或语义。

Rocq 改动：新增 `theories/HSIdle.v`（7 条）。HS 三十三个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 815 -->共有 815 条定理、引理与推论，无公理、无未完成证明。
