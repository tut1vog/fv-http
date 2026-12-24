# HTTP 标准安全性 HS-IV-C2（HS111–HS120）：复用决策、头部阶段与一条提交侧约束

> **本报告的协议层读法已按交叉评审 HS-F51–F56 与独立审计 HS-IV-C2-R 修订**（见 [`hs-iv-c2-r-v1.md`](hs-iv-c2-r-v1.md)）。三件事要先说清楚：(1) 本轮的模型约束 `strict = true` 与 RFC 9112 §9.3 的对应**尚未建立**，HS-O18 重新打开，定理 `hs_keep_93_necessary` 已改名 `hs_keep_guard_separation`；(2) 放宽域上的否定结果登记为 **`MODEL_OBSERVATION_VIOLATION`**——审计已证明该见证在执行自身的足迹下满足 `HopSI` 与 `Exclusive`（`HSObs.keep_yes_observation_artifact`），当前已证明的是 H1 观察映射在能放弃字节的域上不忠实，不是协议层的走私状态；(3) HS-O17 没有关闭，拆为 HS-O17a（已证）／HS-O17b（未证）／HS-O17c（OPEN）。下文凡与这三点冲突的表述均以本框与审计报告为准，各处也已就地改写。

HS-IV-C1 把响应加进了执行模型，但那些事件不改变请求方向的任何状态，两个域的观察集合相同（`HSResp.life_rel_same_obs`），所以它证明的是**响应扩展的保守性**。本轮加进两件真正改变请求方向行为的机制：

1. **抽象头部阶段标记**（HS111）：接收方先为这条请求落一个头部阶段标记，才能答复它，而落标记要求这条请求至少有一个字节已经读到。这推进了 HS-O17 的第一项（HS-O17a），但标记并不等于头部解析完成（审计 HS126：一个字节就能让标记落下）。
2. **放弃未消费字节**（HS114）：已经答复了正在接收的那条请求之后，接收方可以不把它的剩余字节读完就把消费指针推过去。它与 RFC 9112 §9.3 所管的动作有关，但不是同一条（审计第 2、3 节）；HS-IV-C1 根本无法表述它。

步骤关系带一个参数 `strict`。`strict = true` 时提交要求 `k_skip s = 0`：放弃过未消费字节之后就不能再在这条连接上提交请求。这条守卫与 §9.3 的「读完整个请求正文，或者关闭连接」共享同一个直觉，但两者的对应**没有证明**（HS-O18）。`strict = false` 时只是去掉这条前提，其余完全一样。

Rocq 文件是新增的 `theories/HSKeep.v`（27 条结果）。HS 十三个文件<!-- hs-count: HSConn HSCons HSDomain HSExec HSKeep HSLife HSMain HSProto HSRecv HSRel HSResp HSSend HSSpec = 371 -->共有 371 条定理、引理与推论，无公理、无未完成证明。SD 1.0、`theories/Spec.v`、`theories/Grammar.v`、`theories/HSProto.v`、`theories/HSRel.v`、`theories/HSResp.v` 都没有修改；HS-Proto v1.0 冻结清单未变。

## 0. 结论

1. **第四个二值结论在两个域上不同**（`hs_keep_guard_separation`，HS119）：

$$\text{带守卫：}\;\mathrm{NO}\;(\texttt{hs\_keep\_no})\qquad\qquad \text{去掉守卫：}\;\mathbf{YES}\;(\texttt{hs\_keep\_yes})$$

   数学陈述就是这两条的合取，别的什么也没有：它**不是**「§9.3 的必要性已证」，也**不是**「分帧规则不足以保证无走私」。两个域相差的那一项是一条提交侧的执行约束，它与 §9.3 的对应待审查（HS-O18、审计第 2 节）。

2. **形式化违反见证是具体可达的**（`ks_bad_reach`、`kpi_bad_violates`）。发送方写了两条完整的合规请求；接收方为第一条落头部标记，答复它（这是**当前模型允许的响应事件**；不能直接援引 RFC 9110 §10.1.1 作为规范许可——那一条的情形以完整头部等前提为条件，而模型里没有这些前提，HS-F59），放弃它的字节，然后提交第二条请求。它做的每一次提交都是协议关系允许的解析——准入条件一个字没改——但在 H1 观察下，读方的那一条请求被记成横跨了发送方的两条报文，于是 `HopSI` 不成立。**审计已查明**：被放弃的 26 个字节是第一条请求的**头部**（那条请求的内容为空，`HSObs.msg_get_content_empty`），而且 H1 观察之所以这样记，是因为它用上一条提交的终点重建这条提交的起点；按执行自身记录的起点，同一个状态满足 `HopSI` 与 `Exclusive`（`HSObs.opi_bad_sound`）。所以这条见证登记为 `MODEL_OBSERVATION_VIOLATION`。

3. **同一个状态在守卫之下不可达**（`ks_bad_not_strict`）：带守卫时读方的边界始终是写方边界的前缀（`k_boundary`）。

4. **HS-O17a 的两层，量化范围不同**（HS-F58）：`k_resp_arrived` 说的是**发出过响应时连接上已有字节读到**（任意域、无额外前提）；`k_head_arrival` 说的是**被标记的那条请求已经开始到达**（`xlen i ws < k_read s`），但限带守卫的域并带自己的状态前提。「任意响应都要求被答复的那条请求已经开始到达」在一般执行域里**未证**。HS-O17b（方法与目标已确定）未证，HS-O17c（完整头部已收到）仍 OPEN。

5. **HS-IV-B 整个嵌入进来**（`rreach_to_kreach`，HS112）：每条 HS-IV-B 执行都是本轮的执行（在每次提交前插入头部事件），两种模式都如此。所以本轮的域不比 HS-IV-B 小，那个 YES 不是靠把域缩小或者把安全条件塞进域定义得到的。

6. **关闭是终态**（`k_close_terminal`，HS117）：关闭之后唯一可用的步骤是再关闭一次，状态不变。

7. **仍然欠着的**：守卫与 §9.3 的对应（HS-O18）、完整头部的表述（HS-O17c）、放宽域里是否存在在忠实观察下也不安全的执行（HS-O21）、响应内容与状态码、由响应驱动的请求处理（头部标记之外）、Expect／100-continue 自身的语义（`ExpectWait` 只是一条等待条件，而且 `hs_keep_no_expect` 的证明没有用到它，HS-O19）、关闭与写入的竞争、CONNECT 与协议升级（HS-IV-C3）。

## 1. HS111：头部完成阶段

状态在 HS-IV-C1 的基础上多两项：`k_head`（已解析头部的请求条数）与 `k_skip`（未经提交而被消费掉的字节数）。

```coq
Record kst := KS {
  k_sent : nat; k_deliv : nat; k_read : nat; k_pos : nat;
  k_ends : list nat; k_open : bool;
  k_head : nat; k_prov : list nat; k_fin : nat; k_skip : nat }.
```

正在接收的那条请求的下标是 `length (k_ends s)`。`KS_head` 的前提是 `k_head s = length (k_ends s)`（这条请求的头部还没解析过）与 `k_pos s < k_read s`（它至少有一个字节已读到）；`KS_commit` 要求 `k_head s = S (length (k_ends s))`（头部已解析）；`KS_prov`、`KS_final` 只答复下标 `k_fin s`，并要求 `k_fin s < k_head s`。

于是（`k_stage`，对任意关系成立，不需要协议条件）：

$$|\mathrm{k\_ends}| \le \mathrm{k\_head} \le |\mathrm{k\_ends}|+1,\qquad
\mathrm{k\_fin} \le \mathrm{k\_head},\qquad
\mathrm{k\_skip} \le \mathrm{k\_pos},\qquad
0<\mathrm{k\_head} \Rightarrow 0<\mathrm{k\_read}.$$

**HS-O17a** 分两层：

```coq
Corollary k_resp_arrived strict ws R s :
  KReach strict ws R s -> 0 < k_fin s \/ k_prov s <> [] -> 0 < k_read s.

Theorem k_head_arrival ws R s :
  ProtoRel R -> Forall SpecSends ws -> KReach true ws R s -> k_skip s = 0 ->
  k_head s = length (k_ends s) -> k_pos s < k_read s ->
  xlen (k_head s) ws < k_read s.
```

第一条对任意关系、两种模式都成立：发出过任何响应就说明有字节已经读到。第二条更精确：在守卫之下，为第 `k_head s` 条请求落标记的那一刻，读指针已经越过这条请求的起点。头部标记不会挡住本来能提交的接收方，因为协议关系在空输入上不接受任何请求（`HSRel.rel_rfc_empty`、`rel_commit_pos`）。注意这两条都没有说头部**解析完成**：标记的前提只是缓冲区里有一个未消费的字节，一个字节就够（审计 `HSObs.k_head_one_byte`），所以 HS-O17b 与 HS-O17c 仍然欠着。

## 2. HS112：HS-IV-B 的嵌入

```coq
Definition k_of_c (s : cst) : kst :=
  KS (c_sent s) (c_deliv s) (c_read s) (c_pos s) (c_ends s) (c_open s)
     (length (c_ends s)) [] 0 0.

Theorem rreach_to_kreach strict ws R s :
  ProtoRel R -> RReach ws R s -> KReach strict ws R (k_of_c s).
```

在每次提交之前插入一个头部事件即可，两种模式都成立。所以本轮两个域都包含 HS-IV-B 的全部执行。注意**反方向没有成立**：`strict = false` 的执行不一定投影回 `RelExec`（放弃正文之后消费指针不再落在报文边界上），这正是评审要求的「不预设新增执行域一定可以投影回 `RelExec`」。带 §9.3 的那一侧有一个替代物——擦除映射（第 5 节）。

## 3. HS113：事件顺序

顺序约束照旧写进步骤前提，而不是事后要求：响应按请求顺序发出（§9.3.2，`KS_final` 只答复 `k_fin s`）、每条请求一个最终响应（`k_fin` 单调加一）、临时响应不越过最终响应的进度（`KS_prov` 不改 `k_fin`）、答复的请求必须已解析头部（§10.1.1 的前置条件，本轮新增）。没有被写进去的仍然是「响应必须在提交之后」：本轮的见证里，第一条请求的最终响应就发生在它被提交之前，而且这一次**头部已经解析、字节已经到达**，所以它是 §10.1.1 真正意义上的提前响应——HS-F47 指出 HS-IV-C1 的见证达不到这一点，本轮达到了。

## 4. HS114：放弃未消费字节

```coq
| KS_abandon s n :
    k_open s = true -> k_fin s = S (length (k_ends s)) ->
    0 < n -> k_pos s + n <= k_read s ->
    KStep strict ws R s (KAbandon n) (KS … (k_pos s + n) … (k_skip s + n))
```

前提把这个动作限定在「正在接收的那条请求**已经收到最终响应**」（`k_fin s = S (length (k_ends s))`）这个情形上。放弃的字节数记进 `k_skip`，`k_ends` 不变——也就是说，这些字节被消费掉了，但没有构成任何一条读方报文，也不被任何读方报文认领（审计 `HSObs.skip_unclaimed`）。

这个动作作用于**任何**尚未消费的字节，它不知道「正文」是什么——模型里根本没有头部结束位置这个分量，所以也无法表达「只放弃正文」。本报告起统一称它「放弃未消费字节」；见证里它放弃的正是第一条请求的头部（审计第 2、3 节）。

这是本轮与 HS-IV-C1 的本质差别：这个事件**改变请求方向的状态**（消费指针），而且它的前提**用到响应**。HS-F46 指出 HS-IV-C1 没有任何用到响应前提的请求方向结论，本轮有了。

## 5. HS115：一条准入之外的提交侧执行约束

`strict = true` 时提交多一条前提 `k_skip s = 0`：放弃过未消费字节之后不得再提交。它与 §9.3 共享同一个直觉（答复之后要么把剩下的读完，要么不要再在这条连接上服务请求；关闭动作任何状态可用，`HSResp.l_close_available` 与本轮的 `k_close_terminal`），但**两者的对应没有证明**：守卫作用于任何未消费字节，§9.3 作用于请求正文，而模型里没有正文这个对象（HS-O18、审计第 2、3 节）。下文凡写「§9.3」处，读作「这条守卫」。

带守卫时边界不变量仍然成立：

```coq
Theorem k_boundary ws R s :
  ProtoRel R -> Forall SpecSends ws -> KReach true ws R s ->
    k_ends s = firstn (length (k_ends s)) (xc ws) /\
    k_pos s = xlen (length (k_ends s)) ws + k_skip s /\
    length (k_ends s) <= length ws.
```

读方边界始终是写方边界的前缀，放弃的字节是消费指针与报文边界之间的**全部**差额。证明走擦除映射：

```coq
Definition kerase (s : kst) : cst :=
  CS (k_sent s) (k_deliv s) (k_read s) (k_pos s - k_skip s) (k_ends s) (k_open s).

Theorem kreach_erase ws R s : KReach true ws R s -> RReach ws R (kerase s).
```

放弃字节的那一步在擦除之下是原地步（`k_pos` 与 `k_skip` 同增），提交那一步因为 `k_skip = 0` 而原样对应 HS-IV-B 的提交。于是每个带守卫的可达状态都擦除成一个 HS-IV-B 可达状态，而且**擦除不改变观察**（`kpi_erase`，观察只读写方字节数与读方提交终点）。在这个域上 H1 观察还是忠实的——每次提交都从上一条的终点开始（审计 `HSObs.o_contiguous_strict`），所以换成按执行自身记录起点的观察，结论照旧（`HSObs.hs_keep_no_faithful`）。

### 这是不是把安全条件塞进了域定义？

评审明确禁止「通过排除 RFC 允许的执行获得安全结论」，所以这一点必须讲清楚：

- 这条前提是对接收方**步骤**的条件（放弃过未消费字节之后不得再提交），不是对观察的安全谓词，也不提 `HopSI`、`BoundaryOn`、`RestStable` 中的任何一个。它可以在不知道结论的情况下写出来，并且本轮确实先写出模型、再分别证明两侧。
- 它确实是 HS 这条线上**第一次**需要「每次提交都是协议关系允许的解析」之外的接收方条件。
- 但**不能**由此说「被排除的执行是协议禁止的执行」：那要先建立守卫与 §9.3 的对应（HS-O18），而审计表明这条对应尚未建立，见证放弃的还是头部字节而不是正文。也**不能**由此说「分帧义务不是链级安全性的充分条件」：放宽域里已证明的那个违反，目前定位在 H1 观察映射上（`MODEL_OBSERVATION_VIOLATION`），还不是一个协议层的反例。

## 6. HS116：Expect／100-continue（部分）

```coq
Definition ExpectWait (ws : list bytes) (hd : nat -> nat) (exp : nat -> bool)
  (s : kst) : Prop :=
  forall i, exp i = true -> xlen i ws + hd i < k_sent s -> In i (k_prov s).
```

「带 Expect: 100-continue 的请求 i，在收到临时响应之前，发送方不会写过它的头部」——这条等待条件在本模型里可以表述（`hd i` 是第 i 条请求头部的长度，作为参数给出）。安全结论不依赖它（`hs_keep_no_expect`：满足该条件的子域上安全性照旧成立，因为整个 `KeepExec true` 上就成立）。

**没有做的**：服务器在 100 与 417 之间的选择、客户端超时后径直发送、以及这些选择对分帧的影响。新登记 **HS-O19**。

## 7. HS117：关闭是终态

```coq
Theorem k_close_terminal strict ws R s e s' :
  k_open s = false -> KStep strict ws R s e s' -> e = KClose /\ s' = s.
```

写入、交付、读取、头部解析、提交、响应、放弃正文都要求 `k_open s = true`，所以关闭之后状态再也不动。这是 §9.3 的「或者关闭连接」那一支在执行层面的含义：关闭不是一个记号，它真的终止了这条连接上的一切。

## 8. HS118：观察的忠实性

观察仍然是 H1-v8 的那一个：

```coq
Definition kpi (ws : list bytes) (s : kst) : hop nat := cpi ws (c_of_k s).
Lemma kpi_blind ws s s' :
  k_sent s = k_sent s' -> k_ends s = k_ends s' -> kpi ws s = kpi ws s'.
```

观察只读两件事：写方已完整写出的报文（锚点与足迹）与读方的累计提交终点。头部标记、响应记账、放弃的字节数都不进入观察。这一点很要紧，但它的含义本轮写错了一半：见证确实不是靠改观察得到的（用的是 HS-I 以来同一个 `SDCore.ChainSmuggling`、同一个 `HSCons.cpi`），**可是「沿用同一个观察」恰恰是问题所在**——这个观察不读「这次提交从哪里开始」，而是用上一条提交的终点把它重建出来。在能放弃字节的域里，这个重建不再忠实。审计给出了忠实性的充要刻画与两侧结果：

```coq
(* theories/HSObs.v *)
Definition Contiguous (o : ost) : Prop :=
  forall j, j < length (k_ends (o_k o)) -> nth j (o_starts o) 0 = ms (k_ends (o_k o)) j.
Lemma opi_kpi_of_contiguous ws o : Contiguous o -> opi ws o = kpi ws (o_k o).
Corollary o_contiguous_strict ... : OReach true ws R o -> Contiguous o.   (* 严格域：忠实 *)
Theorem keep_yes_observation_artifact : ... /\ ~ Contiguous o_bad.        (* 见证：不忠实 *)
```

所以本节原来写的「观察的忠实性」只对严格域成立（`HSObs.hs_keep_no_faithful` 把正面结论在忠实观察下重证了一遍），对放宽域不成立。

HS-O15 在扩展域上的处境也更清楚了：模型里的「逻辑消费」现在有两种来源——提交（由分帧判定给出）与放弃（由接收方自己的决定给出）。真实接收方的第二种来源是否就是本模型的 `KAbandon`，是实现侧的审计义务（HS-O15 余项）。

## 9. HS119：第四个二值结论

### 9.1 带 §9.3：NO

```coq
Definition KeepExec (strict : bool) (t : kexec) : Prop :=
  forall k, k <= ke_n t ->
    Forall SpecSends (ke_ws t k) /\ ProtoRel (ke_R t k) /\
    KReach strict (ke_ws t k) (ke_R t k) (ke_st t k).

Theorem hs_keep_no : HSNo (KeepExec true) ke_n kobs.
Corollary hs_keep_not_yes : ~ HSYes (KeepExec true) ke_n kobs.
```

准入条件与 HS-IV-B 完全一样（发送方规范 + 每次提交都是协议关系允许的解析），没有安全谓词。域非空，而且见证里响应真的发出过、没有放弃任何字节（`hs_keep_nonvacuous`：两跳、每跳两条请求全部提交，请求 0 有临时响应，两条都已最终答复，`k_skip = 0`）。

### 9.2 不带 §9.3：YES

```coq
Definition ks_bad : kst := KS kL kL kL kL [kL] true 1 [] 1 kg.
Lemma ks_bad_reach : KReach false ws1 RelRfc ks_bad.
Theorem kpi_bad_violates : ~ HopSI (kpi ws1 ks_bad).
Theorem hs_keep_yes : HSYes (KeepExec false) ke_n kobs.
```

`ws1 = [msg_get; msg_get]`，两条完整的合规 GET 请求，`kg = length msg_get`，`kL = length (xs ws1) = 2·kg`。执行是：

| 步骤 | 状态变化 |
| --- | --- |
| `KWrite kL`、`KDeliver kL`、`KRead kL` | 两条请求全部写出、交付、读取 |
| `KHead` | 第 0 条请求落头部阶段标记（只要求 `k_pos 0 < k_read kL`，不要求头部解析完成） |
| `KFinal 0` | 答复第 0 条请求——它还没有被提交（当前模型允许的响应事件；§10.1.1 的规范许可需要完整头部等前提，本模型未建立） |
| `KAbandon kg` | 放弃第 0 条请求的全部字节（它们是这条请求的**头部**，内容为空）：`k_pos = kg`、`k_skip = kg`、`k_ends = []` |
| `KCommit` | 从 `k_pos = kg` 开始解析，缓冲区正好是第二条 `msg_get`，提交，`k_ends = [kL]` |

最后一次提交是 `RelRfc` 允许的解析（由 `HSSpec.be_spec_lenient_accepts` 给出），准入条件满足。观察是 `Hop (h1_w (xc ws1)) (h1_r [kL] [kL])`：写方锚点是 `[kg; kL]`，读方只有一条报文，横跨 `[0, kL)`。按 `SDGenericH1.h1_si_formula`，这条读方报文要求存在一条写方报文与它起止相同；`i = 0` 起点对而终点不对，`i = 1` 终点对而起点不对，于是 `StructIntegrity` 不成立，`BoundaryViolation` 成立，`ChainSmuggling` 成立。

**这是 H1 观察下的违反**，不是一个已判定的协议层走私状态。审计（`HSObs.keep_yes_observation_artifact`）表明：H1 观察把这条读方请求的起点重建成上一条提交的终点，也就是 0，于是那 26 个无人认领的头部字节被算进了它的足迹；按执行自身记录的起点 26，同一个状态满足 `HopSI` 与 `Exclusive`。所以这条见证登记为 `MODEL_OBSERVATION_VIOLATION`，并且**不得**读作「接收方把第 0 条请求的剩余字节 + 第 1 条请求当成了一条请求」——第 0 条请求没有剩余正文可言。

与此前几轮的「模型不预设结论」见证要分清楚：`HSExec.xpi_can_violate`、`HSRel.rel_model_permits_violation` 说的是**不满足准入条件**的接收方（每五个字节切一刀的 `be_half`）能走到不安全的观察，用途是证明观察映射与域定义没有把结论写死。本轮的 `hs_keep_yes` 不同：这里的接收方**满足准入条件**，每一次提交都是协议关系允许的解析。这是第一次在一个准入条件完整成立的域上得到 `HSYes`——代价是观察映射的忠实性必须单独核对，而核对结果正是上面那一条。

### 9.3 守卫排除了它

```coq
Theorem ks_bad_not_strict : ~ KReach true ws1 RelRfc ks_bad.
Theorem hs_keep_guard_separation :
  HSNo (KeepExec true) ke_n kobs /\ HSYes (KeepExec false) ke_n kobs.
```

这条定理说的就是两个域的结论不同，不多不少。它**不**蕴涵「任何安全的执行域都必须满足这条守卫」（普遍必要性未陈述、未证明），也**不**蕴涵守卫与 §9.3 等价。

### 9.4 三行登记

| 域 | 接收方准入 | 新机制 | 无走私？ | 附加条件 | 定理 |
| --- | --- | --- | --- | --- | --- |
| `RelExec`（HS-IV-B） | 协议关系的任意子关系 | — | YES | 无 | `HSRel.hs_rel_no` |
| `LifeExec`（HS-IV-C1） | 同上 | 响应事件（不改请求方向状态） | YES | 无 | `HSResp.hs_resp_no` |
| `KeepExec true`（本轮） | 同上 | 头部标记、放弃未消费字节 + **提交侧守卫** | YES（H1 观察与忠实观察都是：`hs_keep_no`、`HSObs.hs_keep_no_faithful`） | **一条提交侧执行约束（非安全谓词；与 §9.3 的对应待审查）** | `hs_keep_no` |
| `KeepExec false`（本轮） | 同上 | 头部标记、放弃未消费字节 | **NO（H1 观察下）**；忠实观察下见证本身是安全的，一般情形未判定（HS-O21） | — | `hs_keep_yes`，登记为 `MODEL_OBSERVATION_VIOLATION` |
| 完整 HTTP/1.1 执行语义 | — | 还缺响应内容、Expect 语义、关闭竞争、CONNECT 与升级 | OPEN | 待确定 | — |

**两种「无附加条件」照旧分开**：`RelExec`、`LifeExec`、`KeepExec true` 上不需要附加的**安全**条件（已证明；`KeepExec true` 多一条提交侧的**执行**约束）；把域扩大到 HS-IV-C3 的那些机制之后是否仍然如此（待证明）；不安全时需要哪些附加条件（本轮**没有**给出答案——在否定结果的解释定下来之前，这个问题的前提还不成立）。

## 10. HS120：规范依据与剩余义务

| 条款 | 在模型里的体现 | 状态 |
| --- | --- | --- |
| RFC 9112 §9.3（读完请求正文或关闭连接） | 无准确对应：`strict = true` 时提交要求 `k_skip s = 0`，作用于任何未消费字节 | 对应**未建立**（HS-O18 重新打开）；已证的只是两个域结论不同（`hs_keep_guard_separation`） |
| RFC 9112 §9.6（连接随时可关闭） | `KS_close` 无前提，且关闭是终态 | 写进模型 |
| RFC 9110 §10.1.1（可在读完内容前发最终响应） | `KS_final` 只要求头部阶段标记已落下 | 不写成禁止；模型允许这种事件。**不等于**模型里的这种事件都被 §10.1.1 许可：那一条的情形还要求完整头部等前提（HS-F59） |
| RFC 9112 §9.3.2（响应按请求顺序） | `KS_final` 只答复 `k_fin s` | 写进步骤前提 |
| RFC 9110 §15.2（临时响应在最终响应之前） | `KS_prov` 不改 `k_fin` | 写进步骤前提 |
| RFC 9110 §15（每请求一个最终响应） | `k_fin` 单调加一 | 写进步骤前提 |
| RFC 9110 §10.1.1 的前置条件（方法、目标、完整头部已收到） | `k_head` 标记 | 只覆盖 HS-O17a 的第一层（响应之前连接上已有字节到达，`k_resp_arrived`，任意域无前提）；第二层（被答复的那条请求已开始到达，`k_head_arrival`）限严格域及其状态前提，一般执行域未证；标记不检查任何解析结果，HS-O17b 未证、HS-O17c OPEN |

条款内容按评审方的独立核对与既有人工审计清单记录；本轮没有独立抓取 RFC 原文（网络白名单限制）。

| 编号 | 义务 | 性质 |
| --- | --- | --- |
| HS-O19（本轮新增） | Expect／100-continue 的服务器选择（100 对 417）、客户端超时后发送，以及它们对分帧的影响 | 执行模型覆盖（HS-IV-C3） |
| HS-O20（本轮新增） | 真实接收方「放弃正文」的行为是否就是 `KS_abandon`（前提、粒度、与 TCP 关闭的关系） | 实现对应 |
| HS-O18（HS-IV-C1 登记） | 守卫与 §9.3 的对应 | **重新打开**（原「已回答」撤回，见审计第 2 节） |
| HS-O17（HS-IV-C1 登记） | 拆为 HS-O17a（已证：`k_resp_arrived`、`k_head_arrival`）／HS-O17b（未证）／HS-O17c（OPEN） | 部分 |
| HS-O21（审计新增） | 放宽域里是否存在在忠实观察下也不安全的执行 | OPEN |
| HS-O15 | 扩展域里逻辑消费有两种来源（提交、放弃），第二种的实现对应 | 建模决定 |
| HS-O3、HS-O12 余项 | 响应内容与状态码、由响应驱动的请求处理、关闭与写入竞争、CONNECT 与升级 | 执行模型覆盖（HS-IV-C3） |
| HS-O9、HS-O16a、HS-O5b、HS-O5c、HS-O6、HS-O13、HS-O14、HS-O1 余项 | 照旧 | 见 `hs-iv-c1-v1.md` 第 9.3 节 |

## 11. 本轮没有做的事

- 没有建模响应内容、状态码或正文，也没有「响应内容决定请求处理」的事件。
- 没有建模关闭与写入的竞争：关闭之后发送方不能再写（`k_close_terminal`），真实连接里半关闭与写入竞争的情形不在模型里。
- 没有建模 CONNECT 与协议升级。
- 没有证明这条守卫是**唯一**能恢复安全性的条件，也没有证明它普遍必要：已证的只是它充分（`hs_keep_no`），以及去掉它之后在 H1 观察下存在违反（`hs_keep_yes`）。最弱前提没有研究。
- 没有修改 SD 1.0、`theories/Spec.v`、`theories/Grammar.v` 或任何既有 HS 文件。
- 没有在任何真实软件上复现任何东西：本轮的「见证」是模型内的可达状态与观察，不是针对实现的攻击。

## 12. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在允许「答复之后放弃未消费字节」的执行域上，带提交侧守卫时每一跳都保持 SD 1.0 的结构完整性与读方互斥性（`hs_keep_no`，准入条件与 HS-IV-B 相同，无安全谓词，域非空 `hs_keep_nonvacuous`，且该结论在忠实观察下同样成立：`HSObs.hs_keep_no_faithful`）；去掉守卫时存在一个在 H1 观察下违反的可达状态（`hs_keep_yes`），该违反经审计定位在观察映射上。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 10 节的表。本轮证明 HS-O17a，新增 HS-O19、HS-O20；HS-O17b／HS-O17c 与 HS-O18 仍欠着，审计又新增 HS-O21；剩下的主体是 HS-IV-C3（响应内容、Expect 语义、关闭竞争、CONNECT 与升级）。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 两者的定义都不需要修订，一个字节都没有改。但发现了一件要紧的事，而且审计把它的性质查清楚了：在能表达「答复之后放弃未消费字节」的执行域上，SD 1.0 的 **H1 实例**用累计提交终点重建读方锚点这条约定不再忠实（`HSObs.opi_kpi_of_contiguous` 给出忠实的充分条件，见证说明它在放宽域里不成立）。要改的不是 SD 1.0 的载体，而是实例化方式；在那之前，放宽域上的否定结果只能读作模型与观察的对应问题。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 「答复之后放弃未消费字节并继续服务」是一条**边界不变量的破坏者**：它让消费指针与报文边界之间产生差额（`k_boundary` 的 `+ k_skip` 项），而所有既有安全证明都建立在这个差额为零之上。安全专家可以据此把注意力放在「服务器提前响应之后如何处置这条请求剩下的字节」这一类实现路径上。
   - 同一条事实的另一面：一旦这个差额不为零，「用上一条请求的结束位置推断下一条请求的起始位置」这种推理就不再成立。任何依赖这种推理的审计工具或中间件日志分析都会在这里失准（本轮正是 SD 1.0 的 H1 观察犯了这个错）。
   - 反过来，带 §9.3 的执行可以**擦除**成 HS-IV-B 的执行（`kreach_erase`），而擦除不改变观察（`kpi_erase`）：这给出一个可复用的证明模式——新机制只要在擦除下是原地步，安全性就能直接继承。
   - 头部阶段标记给了「答复一条请求」一个可检查的前置条件（`k_head`），于是模型里的提前响应与「凭空答复」可以区分开（`k_head_arrival`，限严格域及其状态前提）。这不是 §10.1.1 的形式化：那一条的前提（完整头部、Expect／100-continue、后续请求内容）本模型都还没有。

## 13. 复现

```sh
nix develop --command dune build theories/HSKeep.vo
nix develop --command bash scripts/check-hs.sh
```

## 14. HS-F51–F56 的整改

| 条目 | 要求 | 处理 |
| --- | --- | --- |
| HS-F51（P0） | 重新审查扩展语义下 SD 观察映射的忠实性；在审计完成前把否定结果标记为 `MODEL_OBSERVATION_VIOLATION`；读方身份／锚点／足迹的语义来源要独立说明；区分一般忠实性证明与具体非平凡性见证；SD 1.0 保持冻结 | 做完：`theories/HSObs.v` 的 `ost`／`ofoot`／`opi`／`Contiguous`，忠实性的充分条件与严格域的满足性（`opi_kpi_of_contiguous`、`o_contiguous_strict`、`o_starts_strict`），见证的两侧对照（`keep_yes_observation_artifact`），正面结论在忠实观察下的重证（`hs_keep_no_faithful`）。SD 1.0 未改。标记已登记（本报告第 0、8、9.2 节与审计第 9 节）。语义来源见审计第 5 节 |
| HS-F52（P0） | `strict = true` 与 §9.3 的对应未建立；`msg_get` 正文长度为零，见证无法证明违反「读完整个请求正文」；改名 `hs_keep_guard_separation`；HS-O18 重新打开；按表修正四条「尚未证明」与三条「已证明」 | 做完：改名已落（`theories/HSKeep.v`），`HSObs.msg_get_content_empty`、`HSObs.witness_abandons_head` 给出机器验证，四条撤回与三条保留见审计第 2 节，HS-O18 已重新打开 |
| HS-F53（P0） | 头部开始到达 ≠ 头部完成；HS-O17 拆为 a／b／c；事件标注为抽象头部阶段标记 | 做完：`HSObs.k_head_one_byte`、`k_head_one_byte_buf`；本报告第 0、1 节与审计第 6 节 |
| HS-F54（P1） | 区分条件独立性与普遍必要性 | 做完：第 9.3、9.4 节与审计第 2.2 节；普遍必要性未陈述、未证明 |
| HS-F55（P1） | `hs_keep_no_expect` 没用到 `ExpectWait`，HS-O19 保持 OPEN | 做完：第 0.7 节与审计第 10.2 节如实记录该推论只是 `hs_keep_no` 在更窄准入条件上的重述 |
| HS-F56（P0） | 对外结论改为保守表述，不得使用「协议条款必要性已证」「真实走私状态」 | 做完：本报告顶部的修订框、第 0 节、第 9 节与入口文档、README 同步改写 |

独立审计报告：[`hs-iv-c2-r-v1.md`](hs-iv-c2-r-v1.md)（HS121–HS130）。
