# HTTP 标准安全性 HS-IV-C2（HS111–HS120）：复用决策、头部阶段与 RFC 9112 §9.3

HS-IV-C1 把响应加进了执行模型，但那些事件不改变请求方向的任何状态，两个域的观察集合相同（`HSResp.life_rel_same_obs`），所以它证明的是**响应扩展的保守性**。本轮加进两件真正改变请求方向行为的机制：

1. **头部完成阶段**（HS111）：接收方先解析请求头部，才能答复这条请求，而解析头部要求这条请求至少有一个字节已经读到。这关掉 HS-O17。
2. **放弃正文**（HS114）：已经答复了正在接收的那条请求之后，接收方可以不读完它的正文就把消费指针推过去。这是 RFC 9112 §9.3 所管的那个动作，HS-IV-C1 根本无法表述它。

步骤关系带一个参数 `strict`。`strict = true` 时提交要求 `k_skip s = 0`：放弃过正文之后就不能再在这条连接上提交请求，也就是 §9.3 的「读完整个请求正文，或者关闭连接」。`strict = false` 时只是去掉这条前提，其余完全一样。

Rocq 文件是新增的 `theories/HSKeep.v`（27 条结果）。HS 十三个文件<!-- hs-count: HSConn HSCons HSDomain HSExec HSKeep HSLife HSMain HSProto HSRecv HSRel HSResp HSSend HSSpec = 371 -->共有 371 条定理、引理与推论，无公理、无未完成证明。SD 1.0、`theories/Spec.v`、`theories/Grammar.v`、`theories/HSProto.v`、`theories/HSRel.v`、`theories/HSResp.v` 都没有修改；HS-Proto v1.0 冻结清单未变。

## 0. 结论

1. **第四个二值结论是分裂的**（`hs_keep_93_necessary`，HS119）：

$$\text{带 §9.3：}\;\mathrm{NO}\;(\texttt{hs\_keep\_no})\qquad\qquad \text{不带 §9.3：}\;\mathbf{YES}\;(\texttt{hs\_keep\_yes})$$

   这是 HS 这条线上**第一个 YES**。它不是说 HTTP 允许走私，而是说：在形式化协议的这个执行域里，分帧条件**不足以**推出链级安全性，还需要 §9.3 这条规范条件；而 §9.3 一旦在场，安全性就恢复，并且不需要任何附加的安全谓词。

2. **走私见证是具体可达的**（`ks_bad_reach`、`kpi_bad_violates`）。发送方写了两条完整的合规请求；接收方解析第一条的头部，答复它（§10.1.1 允许），放弃它的字节，然后提交第二条请求。它做的每一次提交都是协议关系允许的解析——准入条件一个字没改——但这一跳的观察里，读方的那一条请求横跨了发送方的两条报文，于是 `HopSI` 不成立。

3. **同一个状态在 §9.3 之下不可达**（`ks_bad_not_strict`）：带 §9.3 时读方的边界始终是写方边界的前缀（`k_boundary`）。

4. **HS-O17 关闭**（`k_resp_arrived`、`k_head_arrival`，HS111）：答复一条请求要求它的头部已被解析，而解析头部要求这条请求至少有一个字节已读到——在带 §9.3 的域里更强一点，解析第 i 条请求头部的那一刻，`xlen i ws < k_read s`，即这条请求本身已经开始到达。

5. **HS-IV-B 整个嵌入进来**（`rreach_to_kreach`，HS112）：每条 HS-IV-B 执行都是本轮的执行（在每次提交前插入头部事件），两种模式都如此。所以本轮的域不比 HS-IV-B 小，YES 不是靠把域缩小或者把安全条件塞进域定义得到的。

6. **关闭是终态**（`k_close_terminal`，HS117）：关闭之后唯一可用的步骤是再关闭一次，状态不变。

7. **仍然欠着的**：响应内容与状态码、由响应驱动的请求处理（头部阶段之外）、Expect／100-continue 自身的语义（只有等待条件可表述，`ExpectWait`，HS-O19）、关闭与写入的竞争、CONNECT 与协议升级（HS-IV-C3）。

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

**HS-O17 的关闭**分两层：

```coq
Corollary k_resp_arrived strict ws R s :
  KReach strict ws R s -> 0 < k_fin s \/ k_prov s <> [] -> 0 < k_read s.

Theorem k_head_arrival ws R s :
  ProtoRel R -> Forall SpecSends ws -> KReach true ws R s -> k_skip s = 0 ->
  k_head s = length (k_ends s) -> k_pos s < k_read s ->
  xlen (k_head s) ws < k_read s.
```

第一条对任意关系、两种模式都成立：发出过任何响应就说明有字节已经读到。第二条更精确：在 §9.3 之下，解析第 `k_head s` 条请求头部的那一刻，读指针已经越过这条请求的起点。头部阶段不会挡住本来能提交的接收方，因为协议关系在空输入上不接受任何请求（`HSRel.rel_rfc_empty`、`rel_commit_pos`）。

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

## 4. HS114：放弃正文

```coq
| KS_abandon s n :
    k_open s = true -> k_fin s = S (length (k_ends s)) ->
    0 < n -> k_pos s + n <= k_read s ->
    KStep strict ws R s (KAbandon n) (KS … (k_pos s + n) … (k_skip s + n))
```

前提把这个动作限定在 RFC 真正讨论的情形上：正在接收的那条请求**已经收到最终响应**（`k_fin s = S (length (k_ends s))`）。放弃的字节数记进 `k_skip`，`k_ends` 不变——也就是说，这些字节被消费掉了，但没有构成任何一条读方报文。

这是本轮与 HS-IV-C1 的本质差别：这个事件**改变请求方向的状态**（消费指针），而且它的前提**用到响应**。HS-F46 指出 HS-IV-C1 没有任何用到响应前提的请求方向结论，本轮有了。

## 5. HS115：§9.3 作为准入之外的一条协议条件

`strict = true` 时提交多一条前提 `k_skip s = 0`。它的意思正是 §9.3：答复之后要么把正文读完（于是 `k_skip` 保持 0），要么不要再在这条连接上服务请求（关闭动作任何状态可用，`HSResp.l_close_available` 与本轮的 `k_close_terminal`）。

带 §9.3 时边界不变量仍然成立：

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

放弃正文的那一步在擦除之下是原地步（`k_pos` 与 `k_skip` 同增），提交那一步因为 `k_skip = 0` 而原样对应 HS-IV-B 的提交。于是每个带 §9.3 的可达状态都擦除成一个 HS-IV-B 可达状态，而且**擦除不改变观察**（`kpi_erase`，观察只读写方字节数与读方提交终点）。

### 这是不是把安全条件塞进了域定义？

评审明确禁止「通过排除 RFC 允许的执行获得安全结论」，所以这一点必须讲清楚：

- §9.3 是 RFC 9112 的一条 MUST。被 `strict = true` 排除的执行是**协议禁止**的执行，不是协议允许的执行。
- 这条前提是对接收方**步骤**的条件（放弃正文之后不得再提交），不是对观察的安全谓词，也不提 `HopSI`、`BoundaryOn`、`RestStable` 中的任何一个。它可以在不知道结论的情况下写出来，并且本轮确实先写出模型、再分别证明两侧。
- 它确实是 HS 这条线上**第一次**需要「每次提交都是协议关系允许的解析」之外的接收方条件。这是结论的实质变化，报告不回避：在能表达「答复后放弃正文」的执行域上，分帧义务不再是安全性的充分条件。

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

观察只读两件事：写方已完整写出的报文（锚点与足迹）与读方的累计提交终点。头部阶段、响应记账、放弃的字节数都不进入观察。这一点很要紧：**走私见证不是靠改观察得到的**，它用的是 HS-I 以来同一个 `SDCore.ChainSmuggling`、同一个 `HSCons.cpi`。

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
| `KHead` | 第 0 条请求的头部已解析（`k_pos 0 < k_read kL`） |
| `KFinal 0` | 答复第 0 条请求——它还没有被提交（§10.1.1） |
| `KAbandon kg` | 放弃第 0 条请求的全部字节：`k_pos = kg`、`k_skip = kg`、`k_ends = []` |
| `KCommit` | 从 `k_pos = kg` 开始解析，缓冲区正好是第二条 `msg_get`，提交，`k_ends = [kL]` |

最后一次提交是 `RelRfc` 允许的解析（由 `HSSpec.be_spec_lenient_accepts` 给出），准入条件满足。观察是 `Hop (h1_w (xc ws1)) (h1_r [kL] [kL])`：写方锚点是 `[kg; kL]`，读方只有一条报文，横跨 `[0, kL)`。按 `SDGenericH1.h1_si_formula`，这条读方报文要求存在一条写方报文与它起止相同；`i = 0` 起点对而终点不对，`i = 1` 终点对而起点不对，于是 `StructIntegrity` 不成立，`BoundaryViolation` 成立，`ChainSmuggling` 成立。

**这就是经典走私的形式化形状**：接收方把「第 0 条请求的剩余字节 + 第 1 条请求」当成了一条请求的边界。模型里它是可达的，而它可达的唯一原因是缺了 §9.3。

与此前几轮的「模型不预设结论」见证要分清楚：`HSExec.xpi_can_violate`、`HSRel.rel_model_permits_violation` 说的是**不满足准入条件**的接收方（每五个字节切一刀的 `be_half`）能走到不安全的观察，用途是证明观察映射与域定义没有把结论写死。本轮的 `hs_keep_yes` 不同：这里的接收方**满足准入条件**，每一次提交都是协议关系允许的解析，所以这是第一次在一个准入条件完整成立的域上得到 `HSYes`。

### 9.3 §9.3 排除了它

```coq
Theorem ks_bad_not_strict : ~ KReach true ws1 RelRfc ks_bad.
Theorem hs_keep_93_necessary :
  HSNo (KeepExec true) ke_n kobs /\ HSYes (KeepExec false) ke_n kobs.
```

### 9.4 三行登记

| 域 | 接收方准入 | 新机制 | 无走私？ | 附加条件 | 定理 |
| --- | --- | --- | --- | --- | --- |
| `RelExec`（HS-IV-B） | 协议关系的任意子关系 | — | YES | 无 | `HSRel.hs_rel_no` |
| `LifeExec`（HS-IV-C1） | 同上 | 响应事件（不改请求方向状态） | YES | 无 | `HSResp.hs_resp_no` |
| `KeepExec true`（本轮） | 同上 | 头部阶段、放弃正文 + **§9.3** | YES | **§9.3（协议条件，非安全谓词）** | `hs_keep_no` |
| `KeepExec false`（本轮） | 同上 | 头部阶段、放弃正文 | **NO** | — | `hs_keep_yes` |
| 完整 HTTP/1.1 执行语义 | — | 还缺响应内容、Expect 语义、关闭竞争、CONNECT 与升级 | OPEN | 待确定 | — |

**两种「无附加条件」照旧分开**：`RelExec`、`LifeExec`、`KeepExec true` 上不需要附加的**安全**条件（已证明；`KeepExec true` 需要 §9.3 这条**协议**条件）；把域扩大到 HS-IV-C3 的那些机制之后是否仍然如此（待证明）；不安全时需要哪些附加条件（本轮给出了第一个答案：§9.3）。

## 10. HS120：规范依据与剩余义务

| 条款 | 在模型里的体现 | 状态 |
| --- | --- | --- |
| RFC 9112 §9.3（读完请求正文或关闭连接） | `strict = true` 时提交要求 `k_skip s = 0` | 写进步骤前提；其必要性已证（`hs_keep_93_necessary`） |
| RFC 9112 §9.6（连接随时可关闭） | `KS_close` 无前提，且关闭是终态 | 写进模型 |
| RFC 9110 §10.1.1（可在读完内容前发最终响应） | `KS_final` 只要求头部已解析 | 不写成禁止；见证里真的发生 |
| RFC 9112 §9.3.2（响应按请求顺序） | `KS_final` 只答复 `k_fin s` | 写进步骤前提 |
| RFC 9110 §15.2（临时响应在最终响应之前） | `KS_prov` 不改 `k_fin` | 写进步骤前提 |
| RFC 9110 §15（每请求一个最终响应） | `k_fin` 单调加一 | 写进步骤前提 |
| RFC 9110 §10.1.1 的前置条件（方法、目标、完整头部已收到） | `k_head` 阶段 | 近似：模型只记「头部已解析」这一事实，不检查头部内容 |

条款内容按评审方的独立核对与既有人工审计清单记录；本轮没有独立抓取 RFC 原文（网络白名单限制）。

| 编号 | 义务 | 性质 |
| --- | --- | --- |
| HS-O19（本轮新增） | Expect／100-continue 的服务器选择（100 对 417）、客户端超时后发送，以及它们对分帧的影响 | 执行模型覆盖（HS-IV-C3） |
| HS-O20（本轮新增） | 真实接收方「放弃正文」的行为是否就是 `KS_abandon`（前提、粒度、与 TCP 关闭的关系） | 实现对应 |
| HS-O18（HS-IV-C1 登记） | 本轮以「条件」的形式回答：§9.3 不是任意接收方的定理，而是安全性所必需的规范条件 | 已回答 |
| HS-O17（HS-IV-C1 登记） | 本轮关闭（`k_resp_arrived`、`k_head_arrival`） | 已关闭 |
| HS-O15 | 扩展域里逻辑消费有两种来源（提交、放弃），第二种的实现对应 | 建模决定 |
| HS-O3、HS-O12 余项 | 响应内容与状态码、由响应驱动的请求处理、关闭与写入竞争、CONNECT 与升级 | 执行模型覆盖（HS-IV-C3） |
| HS-O9、HS-O16a、HS-O5b、HS-O5c、HS-O6、HS-O13、HS-O14、HS-O1 余项 | 照旧 | 见 `hs-iv-c1-v1.md` 第 9.3 节 |

## 11. 本轮没有做的事

- 没有建模响应内容、状态码或正文，也没有「响应内容决定请求处理」的事件。
- 没有建模关闭与写入的竞争：关闭之后发送方不能再写（`k_close_terminal`），真实连接里半关闭与写入竞争的情形不在模型里。
- 没有建模 CONNECT 与协议升级。
- 没有证明 §9.3 是**唯一**能恢复安全性的条件，只证明了它充分（`hs_keep_no`）且在本域里不可省（`hs_keep_yes`）。最弱前提没有研究。
- 没有修改 SD 1.0、`theories/Spec.v`、`theories/Grammar.v` 或任何既有 HS 文件。
- 没有在任何真实软件上复现任何东西：本轮的「见证」是模型内的可达状态与观察，不是针对实现的攻击。

## 12. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在允许「答复之后放弃请求正文」的执行域上，RFC 9112 §9.3 是链级边界安全性的充分条件，而且不可省：带 §9.3 时每一跳都保持 SD 1.0 的结构完整性与读方互斥性（`hs_keep_no`，准入条件与 HS-IV-B 相同，无安全谓词，域非空 `hs_keep_nonvacuous`）；不带 §9.3 时存在可达的走私观察（`hs_keep_yes`）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 10 节的表。本轮关闭 HS-O17、回答 HS-O18，新增 HS-O19、HS-O20；剩下的主体是 HS-IV-C3（响应内容、Expect 语义、关闭竞争、CONNECT 与升级）。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。但发现了一件要紧的事：**分帧义务不是链级安全性的充分条件**。HS-I 到 HS-IV-C1 的每一轮里，接收方一侧的条件都只是分帧（以及它的推论），本轮第一次出现一条与分帧无关的规范条件成为必需。这说明「形式化 HTTP 协议是否保证无走私」这个问题的答案依赖于执行域里允许表达哪些动作，而不仅仅依赖于语法与分帧的形式化。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 「答复之后放弃正文并继续服务」是一条**边界不变量的破坏者**：它让消费指针与报文边界之间产生差额（`k_boundary` 的 `+ k_skip` 项），而所有既有安全证明都建立在这个差额为零之上。安全专家可以据此把注意力放在「服务器提前响应之后如何处置剩余正文」这一类实现路径上。
   - 反过来，带 §9.3 的执行可以**擦除**成 HS-IV-B 的执行（`kreach_erase`），而擦除不改变观察（`kpi_erase`）：这给出一个可复用的证明模式——新机制只要在擦除下是原地步，安全性就能直接继承。
   - 头部阶段给了「答复一条请求」一个可检查的前置条件（`k_head`），于是 §10.1.1 的提前响应与「凭空答复」可以区分开（`k_head_arrival`）。

## 13. 复现

```sh
nix develop --command dune build theories/HSKeep.vo
nix develop --command bash scripts/check-hs.sh
```
