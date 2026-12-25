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

- **HS262（正常定界但以 `CClose` 收尾）在运行层面仍然 OPEN。** 步骤层面已经覆盖（第 1 节），但 `CClose` 必然把模式置成 `MClosed`，所以 `opens` 这个条件在运行层面把**所有** `CClose` 都挡在外面，包括正常定界的那些。要补这一截，需要一个「本次运行中没有发生过以关闭定界的末条读取」的**运行级**条件；它不是状态谓词——正常定界的 `CClose` 读取与以关闭定界的读取之后，状态上都是 `MClosed`，不总能区分。HF 已同意从服务器一侧给出这个前提（见第 4 节），到位后接上即可。
- 试过的一条路不通，记在这里：`HFClientRead.client_reads` 的右支确实要求 `e = EFin`，所以 `c_end k <> EFin` 能排除**客户端这次读**落在右支；但它排不掉 `HFMulti.final_case` 右支本身（那一支是从服务器一侧的 `W_close` 组来的），所以不够。
- **HS267 只完成了一半**：`reads` 已被证明**不必要**（`opens` 更弱且够用），但 `opens` 本身是否必要没有证明。
- `ByClose` 那一支按用户裁决归 HF-III-H3 的「实际写出的响应」，HS264、HS265 的机证判定等那个定义。

## 4. 与 HF 的分工

`final_case` 左支覆盖正常定界收尾这件事已与 HF 线商定。第 3 节那个运行层面的缺口我如实回报给他们之后，HF 决定恢复 `final_written_closed`（仍放在 #690）：前提是该组最后一条响应**按自身长度定界**（`RspOctets`，不是 `ByClose`），结论同 `final_written`，**不要求 `ck <> CClose`**；他们先修通 HF-R4 的依赖再补，推上去时通知我名字与陈述。那条到位后，本文第 3 节的 HS262 就能接成运行级结论。`HFMulti.MInv` 第二分量的弱化（HS273 需要）也已提给 HF 线评估，因为那是他们的不变量，而 HF-R4 马上要动同一个文件。

## 5. 写准的限制

- 本节**没有**放宽任何别的前提：`Steady`、`Framings`／`HeadKnown` 原样。
- `opens` 版本与 `reads` 版本是同一条命题的两种前提，后者由前者直接得出（`reads_opens`），不是两条结果。
- 没有改动任何冻结文本，也没有改 HF 的定义或语义。按 HF-F95，结论不能自动扩大到协议切换执行域（`GRun`）——注意这与 HS261 不冲突：HS261 覆盖的是**客户端以 `CTunnel` 收尾**这一步，仍在 `JRun` 执行域内，切换之后的字节不在本文任何结论里。

Rocq 改动：`theories/HSGot.v` 从 20 条增至 31 条。HS 三十二个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 772 -->共有 772 条定理、引理与推论，无公理、无未完成证明。
