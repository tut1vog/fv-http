# HS-IV-M 第一组（部分）：用 `final_case` 重做末条响应，`reads` 换成 `opens`（HS260、HS261，HS262 与 HS267 的部分）

上一轮把「客户端读完末条响应就关闭或切换协议」整类排除在外，理由是 HF 不给 `RspOctets` 见证。评审指出这是**过粗**的：`HFMulti.final_case` 把末条响应分成两支，**只有以连接关闭定界那一支**没有见证。本节按这个划分重做。

## 1. HS260：改用 `final_case`

```coq
(* HFMulti.final_case 的结论，节选 *)
  exists ws r, nth_error (s_said s) (c_owner k) = Some ws /\ ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ [r] /\ SentAs r r' /\
    ((exists u k0, c_in k = u ++ x' /\ RspOctets rstrict (req_method q) u r k0 /\ interim (rsp_status r) = false /\ …) \/
     (x' = [] /\ ck = CClose /\ ByClose rstrict (req_method q) (c_in k ++ bb) r))
```

左支**完全不约束 `ck`**。所以 `HSGot.sim_client_step_open` 的末条读取分支现在对 `CKeep`、`CClose`、`CTunnel` 一视同仁：拿左支的 `RspOctets` 见证，经 `HFDuplex.front_read` 升级成 `rsp_sim`。上一轮那种「先按 `ck` 分三类、后两类一概排除」的写法去掉了。

## 2. HS261：`CTunnel` 进入结论

排除右支需要的条件，现在只是**客户端没有关闭自己这一侧**：

```coq
Definition opens (k : cconn) : Prop := c_mode k <> MClosed.
Lemma reads_opens k : reads k -> opens k.
Lemma opens_back c k k' : KStep c k k' -> opens k' -> opens k.
Lemma opens_run c k k' : KRun c k k' -> opens k' -> opens k.
```

`opens` 比 `reads` 弱：`MSwitched` 满足它。于是协议切换收尾（`CTunnel`）**进入了结论**，这是 HS261。沿步骤向后继承的证明和 `reads` 那套一样，逐构造子检查：产生非 `MClosed` 模式的每一步，要么保留原模式，要么本就要求 `MSend`。

对外的形式都给了 `_open` 版本，原来的 `reads` 版本作为推论保留，陈述一字未改，所以引用方不必改调用点：

```coq
Theorem steady_siminv_open c d b : Steady c d b -> Framings (fst b) (snd b) -> opens (fst b) -> SimInv (fst b) (snd b).
Corollary steady_said_sim_open c d k s i : Steady c d (k, s) -> Framings k s -> opens k -> i < c_owner k ->
  exists ws, nth_error (s_said s) i = Some ws /\ Forall2 rsp_sim ws (got_of i (c_got k)).
Theorem steady_sim_attrib_open … Corollary steady_sim_head_open … Theorem request_sim_open … Theorem request_sim_jrun_open …
```

## 3. HS262 与 HS267：讲清楚差了什么

- **HS262 的一部分已经进入运行级结论（HS-F126）。** 上一版说 `c_end k <> EFin` 这条路不通，评审指出放弃得太早，重查之后确实走得通，见第 3 节之后的新一节。
- 仍然没有覆盖的是：客户端**已经收到 FIN**（`c_end k = EFin`）又关闭了自己这一侧的那些运行。那一段等 HF 在 #690 补的 `final_written_closed`（见第 4 节）。
- **HS267 只完成了一半**：`reads` 已被证明**不必要**（先是 `opens`，再是更弱的 `live`），但 `live` 本身是否必要没有证明。
- `ByClose` 那一支按用户裁决归 HF-III-H3 的「实际写出的响应」，HS264、HS265 的机证判定等那个定义。

## 3b. HS-F126：`c_end k <> EFin` 这条路走得通

评审要求重查，重查的结果是它成立，关键一步按 `HFDuplex.cut_read` 现有证明的办法提出来：

```coq
Lemma byclose_read_fin ro e m xs b r r' x' ck : ByClose rstrict m (xs ++ b) r ->
  ClientSays ro e m xs (CRead r' x' ck) -> e = EFin.
```

证明只有两支：若客户端这次读走的是自定界那一支（`HFClientRead.client_reads` 的左支），就用 `HFClientRead.byclose_only` 配 `byclose_mono` 得到矛盾——这正是 `cut_read` 里已经有的那段推理；剩下的那一支直接给出 `EFin`。**所以服务器那一组若以连接关闭定界，读到它的客户端一定已经收到了 FIN。**

于是排除 `final_case` 右支的条件可以放宽成一个**析取**：

```coq
Definition live (k : cconn) : Prop := opens k \/ c_end k <> EFin.
```

`opens_live`、`reads_live` 说明它比前两者都弱，`live_back`／`live_run`／`jlive_back` 是沿步骤与运行的向后继承（逐构造子：`K_arrive` 直接给左支，`K_end` 由 `c_end k = EOpen` 给右支，其余要么要求 `reads k`、要么是 `K_close` 那一步而 `c_end` 不变）。`K_close` 这一步原先是空分支（`opens k'` 不成立），现在要真证了：它只动 `c_mode`，记录不动，所以不变量照旧。

把 `live` 作为主形式重证之后，原来的 `opens` 版本与 `reads` 版本都成为推论，**陈述一字未改**。用户要的那条形状是：

```coq
Corollary steady_sim_head_unclosed c d k s : Steady c d (k, s) -> HeadKnown k s -> c_end k <> EFin -> SimAttrib k s /\ SimExact k s.
```

**这覆盖了「正常定界的响应、客户端读完就关闭自己这一侧、但没有收到 FIN」的运行**，不必等 #690。没覆盖的是客户端已经收到 FIN 的那些；`final_written_closed` 依旧有价值。

## 4. 与 HF 的分工

`final_case` 左支覆盖正常定界收尾这件事已与 HF 线商定。第 3 节那个运行层面的缺口我如实回报给他们之后，HF 决定恢复 `final_written_closed`（仍放在 #690）：前提是该组最后一条响应**按自身长度定界**（`RspOctets`，不是 `ByClose`），结论同 `final_written`，**不要求 `ck <> CClose`**；他们先修通 HF-R4 的依赖再补，推上去时通知我名字与陈述。那条到位后，本文第 3 节的 HS262 就能接成运行级结论。`HFMulti.MInv` 第二分量的弱化（HS273 需要）也已提给 HF 线评估，因为那是他们的不变量，而 HF-R4 马上要动同一个文件。

## 5. 写准的限制

- 本节**没有**放宽任何别的前提：`Steady`、`Framings`／`HeadKnown` 原样。
- `opens` 版本与 `reads` 版本是同一条命题的两种前提，后者由前者直接得出（`reads_opens`），不是两条结果。
- 没有改动任何冻结文本，也没有改 HF 的定义或语义。按 HF-F95，结论不能自动扩大到协议切换执行域（`GRun`）——注意这与 HS261 不冲突：HS261 覆盖的是**客户端以 `CTunnel` 收尾**这一步，仍在 `JRun` 执行域内，切换之后的字节不在本文任何结论里。

Rocq 改动：`theories/HSGot.v` 从 20 条增至 45 条。HS 三十二个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 796 -->共有 796 条定理、引理与推论，无公理、无未完成证明。
