# HS-IV-M：HS273b 的另一半——把「前方的组链」推广到连接自己那条记录之后

HS273a（`docs/hs-iv-m-idle-v1.md`）第 4 节列的两处未覆盖状态，第二处是：**客户端在流水线中间**时服务器回答了连接自己那条 408。`HFMulti.Ahead` 的第二支用 `HFMulti.Later` 串起「owner 之后、`s_done` 之前」的每一组，而 `Later` 的每一节都要求**那个序号上有请求**（`L_cons` 的 `nth_error sent i = Some q`），连接自己那条记录没有，链子就断在它前面。本文把这条链推广过去。

## 1. `LaterX`：链的末项可以是连接自己那条记录

```coq
Inductive LaterX (sent : list request) (said : list (list response)) (log : list entry) (wm : wmode) : nat -> nat -> list bytes -> Prop :=
| LX_nil i n : i = n -> LaterX sent said log wm i n []
| LX_cons i n q ws w dd kk gs : nth_error sent i = Some q -> nth_error said i = Some ws ->
    Wrote (req_method q) (offers_upgrade q) ws w dd kk -> (dd = true -> gs = [] /\ wm <> WOpen) ->
    LaterX sent said log wm (S i) n gs -> LaterX sent said log wm i n (w :: gs)
| LX_idle i n m ws r w dd kk : nth_error sent i = None -> nth_error said i = Some ws -> nth_error log i = Some (Idled m) ->
    ws = [r] -> rsp_status r = 408 -> Wrote m false ws w dd kk -> wm <> WOpen -> S i = n ->
    LaterX sent said log wm i n [w].
```

`LX_idle` 是**终止**情形：`S i = n` 要求它是链的最后一节，`wm <> WOpen` 要求写方已经结束。两条都不是额外假设——那条记录是日志的最后一条（`HFMulti.conn_log_split`），而 `E_idle` 把连接标为 due，于是 `W_answer` 只能以 `cl = true` 回答它。多出来的 `log` 参数是为了让这一节指名「这个序号上确实是连接自己那条记录」，而不是「碰巧没有请求」。

- `later_laterX`：`Later` 蕴含 `LaterX`，所以这是**推广**，HF 的定义一字未动。
- `laterX_len`：链长仍然等于区间长度。
- `laterX_mono`：`said`、`log` 可以变长，`wm` 可以从「已结束」继续到「已结束」。**`sent` 不能变长**：`LX_idle` 要的 `nth_error sent i = None` 会被 `K_start` 破坏——而那一步正是 HS273a／HS273c 里由 `HSIdle.idle_group_client` 接手的那一步（那条 408 改按新登记的请求读出来，`LX_idle` 变成 `LX_cons`）。这条限制是真实的，不是证明技巧。

## 2. 走进交叉状态的那一步

```coq
Definition AheadI (k : cconn) (s : sconn) (T : bytes) : Prop :=   (* Ahead 的第二支，链换成 LaterX *)
Definition AheadX1 (k : cconn) (s : sconn) (T : bytes) : Prop := Ahead k s T \/ Crossing0 k s T \/ AheadI k s T.

Lemma laterX_snoc_idle … : Later sent said WOpen i n gs -> … -> LaterX sent said' log wm' i (S n) (gs ++ [w]).
Lemma ahead_snoc_idle k s s' T m r w dd kk :
  Ahead k s T -> s_write s = WOpen -> s_write s' <> WOpen -> s_done s' = S (s_done s) ->
  s_said s' = s_said s ++ [[r]] -> length (s_said s) = s_done s -> Grows (s_log s) (s_log s') ->
  nth_error (s_log s') (s_done s) = Some (Idled m) -> nth_error (c_sent k) (s_done s) = None ->
  rsp_status r = 408 -> Wrote m false [r] w dd kk -> AheadX1 k s' (T ++ w).
```

`ahead_snoc_idle` 是 `HFMulti.ahead_snoc` 的对应物：`ahead_snoc` 要被回答的那个序号上有请求（`nth_error (c_sent k) (s_done s) = Some q`），这里要的恰好是没有。两支分别落在：

- `Ahead` 的左支（客户端的 owner 正好等于 `s_done s`，前方是空的）：结果正是 HS273a／HS273c 的 `HSIdle.Crossing0`——**不是流水线的那种情形**。
- `Ahead` 的右支（客户端在流水线中间）：结果是 `AheadI`，链从 `gs` 变成 `gs ++ [w]`，由 `laterX_snoc_idle` 给出。前方的字节是 `(w0 ++ concat gs) ++ w`，也就是原来那段再接上这一组。

## 3. 接回不变量

```coq
Definition MInvX1 (k : cconn) (s : sconn) : Prop :=
  GotInv k s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ AheadX1 k s T).

Lemma minv_minvx1 k s : MInv k s -> MInvX1 k s.
Lemma minvx0_minvx1 k s : MInvX0 k s -> MInvX1 k s.
Lemma minv_answer_idle … : MInv k s -> … -> MInvX1 k s'.
```

`minv_answer_idle` 的前提就是 `HFServerConn.W_answer` 在那条记录上的结果形状（`s_left s = []`、`s_said` 接上一组、`s_done` 加一、`s_out` 不动、`s_left s' = w`），再加上「写方已结束」与「那个序号上没有请求」。它**不带任何数量界**：`HFMulti.server_step` 在这一步用 `s_done s' <= length (c_sent k)` 取出那个请求，这里不需要。字节记账是 `s_out s ++ s_left s = consumed ++ T` 接成 `s_out s' ++ s_left s' = consumed ++ (T ++ w)`，`GotInv` 由 `s_said` 变长保持。

## 4. 还差什么

- **客户端一侧对 `AheadI` 的保持还没做。** HS273a／HS273c 的 `HSIdle.client_step_x0` 覆盖的是 `MInvX0`（`Ahead ∨ Crossing0`），不含流水线的 `AheadI`。要补的那一步正是第 1 节说的 `K_start`：它在那条 408 的序号上登记请求，`LX_idle` 要改写成 `LX_cons`，工具已经有了（`HSIdle.idle_group_client`，不需要 `JRun`，只要 `Framings`），但 `client_step_x1` 本身没有证。
- **`s_write s' <> WOpen` 目前是前提，不是从运行里推出来的。** 要去掉它，需要一条「日志里出现 `Idled` 蕴含 `s_due s = true`」的运行级引理，而那又要「`Halted` 之后不会再有 `W_take`」。本文没有做这一步，所以 `minv_answer_idle` 的这条前提是显式写着的。
- **HS273d 一步未做**：从 `MInvX1` 恢复收紧版的 `StrictAttrib`（`JRun ∧ HeadKnown ∧ obeys (c_lv c) Should → StrictAttrib`）。HS274 已判定为 NO（`docs/hs-iv-m-lax-v1.md`），所以剩下的只有这个收紧版。
- 没有改动任何冻结文本，没有改 HF 的 `Later`、`Ahead`、`MInv` 定义，也没有给任何已有定理加前提。

Rocq 改动：`theories/HSIdle.v` 从 28 条增至 39 条。HS 三十三个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 835 -->共有 835 条定理、引理与推论，无公理、无未完成证明。
