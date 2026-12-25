# HS-IV-M 第二组（第一批）：`Steady` 到底用在哪里（HS269–HS272，含 HS274 的收窄）

归属命题目前都挂着 `HFMulti.Steady`，它要求**沿途每个状态**都满足「服务器已回答的记录数不超过客户端已登记的请求数」。`HSRefuse.done_can_pass_sent` 已经证明 `HFConn.JRun` 给不出这条。本批不去硬证，而是先把问题缩小：**这条前提到底被用来做什么。**

## 1. HS270：客户端那一侧不需要这个界（HS-F123 整改后）

**先更正上一版。** 上一版说 `HFMulti.client_step` 收下这个界之后「一次也没有再提到它」，依据是 `intros` 之后名字没有再出现。评审指出这个依据不成立：在 `K_extra` 分支里，用来丢掉 `HFMulti.Ahead` 第二支的那句 `lia` 会**从上下文里隐式取用**这个界——那里 `c_wait k = []`，于是 `c_owner k = length (c_sent k)`，而第二支给出 `c_owner k < s_done s`，与界相加即得矛盾。所以「名字没有再出现」什么也说明不了，唯一的办法是**把不带这条前提的命题证出来**。

证出来了：

```coq
Lemma client_step_free c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> MInv k s -> MInv k' s.
```

用到界的那一个分支改用该分支**自己**给出的 `nth_error (c_sent k) (c_owner k) = Some q`：等待队列为空时这个序号就是 `length (c_sent k)`，而没有哪个列表在自己的长度处有元素（`nth_some_lt`）。其余分支逐字照搬 HF 的证明，所以这条定理**同时也机证了没有别的分支用过它**。于是：`MInv` 的**客户端一侧完全不需要这个界**，`HFMulti.server_step` 那一侧还需要。

服务器一侧的情况（这一段仍然是读 HF 的证明脚本，不是定理）：`HFMulti.server_step` 只在 `W_answer` 与 `W_switch` 两个分支里用到，而且两处是**同一句话**：

```coq
assert (Q : exists q, nth_error (c_sent k) (s_done s) = Some q) by
  (destruct (nth_error (c_sent k) (s_done s)) eqn:X; [eauto|apply nth_error_None in X; cbn in Dn; lia]).
```

也就是：**服务器将要回答的那条记录，在同一序号上有客户端的请求。** 所以归纳对 `Steady` 的依赖，现在只剩服务器一侧的这一句。

（客户端一侧是机证的；服务器一侧这一段仍然只是读脚本。按评审的裁决，HS273 必须单独处理 `K_extra`：下一轮允许「末尾有一条尚无对应请求的连接级记录」之后，`client_step_free` 里那个「空等待队列 ⇒ 序号等于请求数 ⇒ 无元素」的替代论证也会失效。）

## 2. HS271、HS272：这件事 `JRun` 自己就给得出，除了一条记录

```coq
Lemma asked_has_request c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a -> asked a = true ->
  exists q, nth_error (c_sent k) i = Some q.
```

`HFMulti.conn_asked` 本来就说「请求级记录的序号落在客户端请求范围内」，而且**只要 `JRun`**。所以凡是服务器**读成请求**的记录，上面那句话不需要 `Steady`。

剩下的只有连接自己那条记录，它按构造就没有请求。它在哪：

```coq
Theorem answer_has_request c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a ->
  (exists q, nth_error (c_sent k) i = Some q) \/
  (exists m, a = Idled m /\ i = length (c_sent k) /\ S i = length (s_log s) /\ s_mode s = Halted).
```

即：**没有请求的记录只能是 `Idled`，是日志最后一条，服务器已停，而且序号恰好等于客户端的请求数。** 于是 HS269 的 `HSAttrib.jrun_steady_no_idled`（`JRun ∧ NoIdled → Steady`）不是巧合——排除连接级记录正好就是那个界被用来做的事，这一点写成了 `no_idled_has_requests`。

## 3. HS274 的收窄：坏掉的那个序号根本不会被检验

`HSParse.StrictAttrib` 是**对客户端已经记下响应的序号**量化的，而 `HSParse.conn_got_request` 把每一个这样的序号压在客户端请求数**之下**。上面刚证的 `answer_has_request` 又说，没有请求的那条记录的序号**恰好等于**那个请求数。两者一夹：

```coq
Theorem crossing_index_not_read c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a ->
  (exists q, nth_error (c_sent k) i = Some q) \/ (i = length (c_sent k) /\ forall r', ~ RespRead k i r').
```

**在当前状态，尚无对应客户端请求的那条连接级记录，不会被当前的归属命题检查。** 按 HS-F124，这句话只能说到这里：定理是**同一个状态内**的，而 `K_start` 之后 `c_sent` 会变长，所以同一个序号在后继状态里可能进入客户端的检查范围。上一版写成「破坏那个界的序号**永远**不是被检验的序号」，是把同状态的性质说成了沿运行的性质，这里改正。那条记录对应的字节与归属关系在后继状态里如何保持，是 HS273 的组成部分（HS273c），不能由本定理直接消去。

另外要分清：`HFMultiEx.idle_crosses` 那条交叉**不在**本节排除的范围里。那里 `Idled` 的序号是 0，而客户端请求数是 1，所以它落在「请求数以下」，客户端确实在那个序号上记了响应。本节排除的是另一种状态：服务器回答了连接级记录、而客户端**还没有**在那个序号上登记请求。

## 4. 本批的状态与剩下的

| 编号 | 任务 | 状态 |
| --- | --- | --- |
| HS269 | 从现有证明提取 `NoIdled → Steady` 的可达运行版本 | **已完成**（`HSAttrib.jrun_steady_no_idled`，在 #689；本文的 `no_idled_has_requests` 说明它为什么正好够） |
| HS270 | 分解 `Steady` 在现有归纳中的实际用途 | **已完成**：归结为一句话（第 1 节，依据是读脚本） |
| HS271 | 用 `asked_bound` 一类结果替代请求级记录数量限制 | **已完成**：`asked_has_request`，经 `HFMulti.conn_asked`，只要 `JRun` |
| HS272 | 单独处理末尾 `Idled` | **已完成**：`answer_has_request` 把它钉在序号 `length (c_sent k)` 上 |
| HS273 | 建立允许连接级记录的归属不变量 | **未做**，是剩下的全部难点 |
| HS274 | 判定 `JRun ∧ HeadKnown → StrictAttrib` | **仍 OPEN**，但已收窄到「服务器已停之后、请求数以下的序号」（第 3 节） |
| HS275 | 判定 `JRun ∧ HeadKnown → ExceptionAttrib` | **仍 OPEN**；经 `HSAttrib.exception_strict_iff` 与 HS274 同真同假 |
| HS276–HS278 | `HeadKnown` 的必要性、只以 `JRun` 为前提、汇总 | **未做** |

## 5. 写准的限制

- 第 1 节是**读 HF 证明脚本**得到的结论，不是机证的命题。「`client_step` 从不使用这个界」这种话没法写成定理；能机证的是第 2、3 节那几条。
- 本批**没有**消除任何已有定理的 `Steady` 前提，只证明了「要消除它需要做什么」。`HSGot.steady_said_sim` 等结论的适用域一字未改。
- 没有改动任何冻结文本，也没有改 HF 的定义或语义。
- 结论都以 `HFConn.JRun` 为执行域；按 HF-F95，不能自动扩大到协议切换执行域（`GRun`）。

Rocq 改动：新增 `theories/HSFree.v`（7 条，加上补节与整改共 17 条）。HS 三十二个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 796 -->共有 796 条定理、引理与推论，无公理、无未完成证明。

## 补：HS274 的第一步——条件只管**已回答的那一段**

`HSAttrib.jrun_steady_no_idled`（HS269）要求**整条日志**里没有连接自己那条记录。本节证明这比证明里真正用到的多。按 `HFMulti.conn_log_split`，日志分成 `l ++ o`，`l` 的每一条都是 `asked`、`length l <= length (c_sent k)`，而 `o` 要么为空、要么就是连接自己那条记录，坐在序号 `length l` 上。所以 `s_done s <= length (c_sent k)` 这个界**只有在服务器已经回答了那条记录时才会被破坏**。于是要带的条件是：

```coq
Definition IdleUnanswered (s : sconn) : Prop :=
  forall i m, nth_error (s_log s) i = Some (Idled m) -> s_done s <= i.
Theorem jrun_steady_idle_unanswered c d k s : JRun c d jfresh (k, s) -> IdleUnanswered s -> Steady c d (k, s).
```

`no_idled_unanswered` 说明它比 `NoIdled` 弱，所以 HS269 由它推出。要注意它**不是**逐条继承的（`NoIdled` 是）：它沿运行向后继承，靠的是日志只增（`HFMulti.completed_kept`）与 `s_done` 只增（本节的 `jrun_done_grows`，由 `HFMulti.sstep_grows` 与「客户端步不动服务器状态」得出），见 `idle_unanswered_back`。由此直接给出三条归属结论的新适用域：`strict_attrib_idle_unanswered`、`exception_attrib_idle_unanswered`、`sim_attrib_idle_unanswered`（最后一条还要 `HSGot.opens`）。

**这一步没有做到什么，要讲准**：

- `idle_unanswered_weaker` 只是**状态层面**把两个条件分开（日志里有连接级记录、但什么都还没回答）。按 HS-F125，可达见证也补上了，成本确实很低——`HSRefuse.ref_run` 的**第一步**就是：

```coq
Theorem idle_unanswered_run : exists c d k s,
  JRun c d jfresh (k, s) /\ ~ NoIdled (s_log s) /\ IdleUnanswered s /\ Steady c d (k, s).
```

那个状态用 `W_take` 记下了连接自己那条记录、还没走 `W_answer`，于是 `IdleUnanswered` 与 `Steady` 都成立而 `NoIdled` 不成立：**新条件在可达执行域上确实扩大了覆盖范围**。再走一步就是 `HSRefuse.ref_run` 本身，那里记录被回答、`Steady` 失败（`HSRefuse.done_can_pass_sent`）——两个状态只差一步。
- HS274 仍然**不是**判定：`JRun ∧ HeadKnown → StrictAttrib` 本身还是 OPEN，本节只是把反例必须具备的样子又收窄了一层——它必须**回答**连接自己那条记录。
- `NoIdleRead` 不可能从 `JRun` 推出：`conn_log_split` 只给 `length l <= length (c_sent k)`，连接级记录的序号可以落在请求数**之下**，`HFMultiEx.idle_crosses` 就是这种形状。所以 `RequestAttrib` 与 `StrictAttrib` 在 `JRun` 上不等价这件事没有变。
