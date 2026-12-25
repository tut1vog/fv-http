# HS-IV-M 第二组（第一批）：`Steady` 到底用在哪里（HS269–HS272，含 HS274 的收窄）

归属命题目前都挂着 `HFMulti.Steady`，它要求**沿途每个状态**都满足「服务器已回答的记录数不超过客户端已登记的请求数」。`HSRefuse.done_can_pass_sent` 已经证明 `HFConn.JRun` 给不出这条。本批不去硬证，而是先把问题缩小：**这条前提到底被用来做什么。**

## 1. HS270：答案是一件事

查 HF 自己的证明脚本：

- `HFMulti.client_step` **收下了这个界，然后一次也没有再提到它**（`intros` 之后全文没有出现）。本文的 `HSGot.sim_client_step` 根本就没有收它。
- `HFMulti.server_step` 只在 `W_answer` 与 `W_switch` 两个分支里用到，而且两处是**同一句话**：

```coq
assert (Q : exists q, nth_error (c_sent k) (s_done s) = Some q) by
  (destruct (nth_error (c_sent k) (s_done s)) eqn:X; [eauto|apply nth_error_None in X; cbn in Dn; lia]).
```

也就是：**服务器将要回答的那条记录，在同一序号上有客户端的请求。** 整条归纳对 `Steady` 的依赖就只有这一句。

（这一节的依据是读 HF 的证明脚本，不是定理；下面两节才是机证的部分。）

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

**破坏 `Steady` 那个界的序号，永远不是归属命题被检验的序号。** 注意这**不**等于证明了 HS274：剩下的是「服务器已停之后，请求数**以下**那些序号」上的归纳，也就是 HS273——让 `HFMulti.Ahead`／`HFMulti.GI` 容纳那一个没有请求的序号。本批没有做。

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

Rocq 改动：新增 `theories/HSFree.v`（7 条）。HS 三十二个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 761 -->共有 761 条定理、引理与推论，无公理、无未完成证明。
