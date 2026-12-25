# HS-IV-N：HS292——客户端侧的充分条件是**一步**，不是整个合规等级

HS-F128 要求把「SHOULD 是分界线」限定为两个形式化合规等级之间的判定分界，并登记了一项后续：提取比**整个 `Should` 配置**更局部的充分条件。本文做这件事。

结论：`HSIdle.strict_attrib_should` 里的 `obeys (c_lv c) Should` 可以换成**对一类步骤的一条禁令**，而且换完之后定理**严格变强**（覆盖了原来说不到的运行）。

## 1. 那条前提到底用在哪里

整段归纳（`HSIdle.client_step_x1`，十个 `HFClientConn.KStep` 构造子逐支）里，`obeys (c_lv c) Should` 只出现在**一个地方**：`K_extra` 那一支、并且只在客户端正停在连接自己那条 408 前面（`HSIdle.Crossing0`）的情形里，用来经 `HSIdle.unowned_blank_nil` 排除 `U_adrift`，从而说出「被丢掉的那段输入是空白的」。其余九支、以及服务器侧的每一步，都不看 `c_lv c`。

## 2. 漂移步

```coq
Definition Drifts (k k' : cconn) : Prop :=
  c_wait k = [] /\ blank (c_in k) = false /\
  k' = mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k).

Inductive JRunD (c : ccfg) (d : scfg) (a : cconn * sconn) : cconn * sconn -> Prop :=
| JD_here : JRunD c d a a
| JD_step b b' : JRunD c d a b -> JStep c d b b' -> ~ Drifts (fst b) (fst b') -> JRunD c d a b'.
```

`JRunD` 是**起止状态之间的归纳关系**（HS-F136）：它能证明某个终态可以由一条逐步无漂移的运行到达，**不能**单凭终态满足 `JRunD` 就断言到达它的所有历史都没有漂移。本文的安全结论都是终态性质（`StrictAttrib`、`SimAttrib`、`SimExact` 都只看末状态的两端记录），所以这一点不影响它们的证明；但将来与 SD-II 的带标签执行对接时，需要保留实际运行历史，而不是只保留可达性。

`Drifts` 是那一步的**足迹**：等待队列是空的、输入不是空白的、下一状态就是这一状态把输入丢掉。`HSIdle.should_no_drift` 逐一检查十个构造子，说明**没有别的构造子有这个足迹**——`K_arrive` 不可能把非空输入清空，`K_interim`／`K_final`／`K_skip` 的等待队列非空，其余几支根本不动输入——所以禁掉这个足迹就正好禁掉了漂移，不多也不少。

## 3. 新定理

```coq
Lemma client_step_nodrift c d k k' s : ~ Drifts k k' -> JRun c d jfresh (k, s) -> KStep c k k' -> Framings k' s -> MInvC k s -> MInvC k' s.
Lemma jrund_minvc c d b : JRunD c d jfresh b -> Framings (fst b) (snd b) -> MInvC (fst b) (snd b).
Theorem strict_attrib_nodrift c d k s : JRunD c d jfresh (k, s) -> Framings k s -> StrictAttrib k s.
Theorem sim_attrib_nodrift c d k s : JRunD c d jfresh (k, s) -> Framings k s -> live k -> SimAttrib k s /\ SimExact k s.
Corollary exception_attrib_nodrift c d k s : JRunD c d jfresh (k, s) -> HeadKnown k s -> (ExceptionAttrib k s <-> ReadLogged k s).
```

`exception_attrib_nodrift` 跟着 #690 的 `HSIdle.exception_attrib_should` 一起改成了双向形式：HF-R4 之后 `ExceptionAttrib` 要求客户端读到的每条响应在同一序号上都有日志记录，而提前响应（`W_early`）可以先于它的请求被记录，所以多出来的条件就是 `ReadLogged`，不多也不少。

还有两条把旧结论接回来的推论：`HSIdle.should_jrund` 把遵守 `Should` 的客户端的**每一条**运行变成一条不漂移的运行，于是 `HSIdle.strict_attrib_should_again` 与 `HSIdle.sim_attrib_should_again` 沿新路线重新证出 HS-IV-M 的两条主定理。**新条件涵盖旧条件**，这一点是机证的，不是说明文字。

`HSIdle.client_step_nodrift` 与 `HSIdle.client_step_x1` 的证明只差那一行：原来调 `unowned_blank_nil`（要 `Should`），现在从 `~ Drifts k k'` 读出 `blank (c_in k) = true`，再调 `HSIdle.blank_wrote_nil`。

## 4. 严格更弱

```coq
Theorem nodrift_not_should : exists c d k s,
  ~ obeys (c_lv c) Should /\ JRunD c d jfresh (k, s) /\ JRun c d jfresh (k, s) /\ Framings k s /\ live k /\
  RespRead k 0 smug_r /\ nth_error (c_sent k) 0 = Some gq /\ nth_error (s_said s) 0 = Some [smug_r] /\
  StrictAttrib k s /\ SimAttrib k s /\ SimExact k s.
```

见证是 `HSIdle.plain_lax_run`：客户端 `cl_lax`（`c_lv = Must`，**不**遵守 `Should`）发一条 `GET`、服务器读下来（`R1_take` ＋ `E_took`）、决定并写出一条 200、客户端读走。八步，没有一步漂移——客户端在有输入的时候等待队列都非空，`HSIdle.no_drift_wait` 与 `HSIdle.no_drift_blank` 两条小引理就把每一步的条件打发掉了。

于是在这条运行上：`strict_attrib_nodrift` 给出 `StrictAttrib`、`sim_attrib_nodrift` 给出 `SimAttrib` 与 `SimExact`，而 `strict_attrib_should` **一句话也说不出来**，因为它的前提在这里不成立。这就是「严格更弱」的含义：新定理的适用域真包含旧定理的适用域。

## 5. 和 HS291 的关系

| 侧 | 充分条件现在的形状 | 本轮结论 |
| --- | --- | --- |
| 客户端 | **一步的禁令**（`~ Drifts`），不是整个 `Should` 配置 | 已经局部化到那一支唯一用到它的步骤 |
| 服务器 | 现有表述里是 `HFMulti.Framings`（分帧依据与对方的定界依据一致） | HS291：**整个 `Should` 配置也推不出它**（`HSIdle.framings_not_free`） |

所以 HS-F128 要求的那个限定现在有了准确的说法：**`~ Drifts` 是目前已证的、更局部的客户端侧充分条件**，它比整个 `Should` 配置弱（`should_jrund`）并且足够（`strict_attrib_nodrift`）。已证的是 `ClientShould ⟹ NoDrift` 与 `NoDrift ∧ HeadKnown ⟹ StrictAttrib`；**没有**证明 `StrictAttrib ⟹ NoDrift`，所以不要把它称作分界线（HS-F137），也不再追求纯逻辑意义上的最弱条件。

要说清楚本文**没有**证明什么：HS274 与 HS291 给出的是两类不同的失效来源（前者是客户端丢弃无归属字节，后者是服务器在不知道方法时的分帧依据），但**「至少必须有两个独立条件」不是已证结论**——是否存在一条统一的不变量能够同时排除这两类来源，本轮不作判定。接下来按 HS303–HS310 推进：分别提取现有 `Should` 证明实际使用的局部义务（本文的 `~ Drifts` 是其中之一）与 `HeadKnown` 实际提供的定界一致性义务，把两者表述为可独立审查的协议性质，再证明它们联合推出严格归属，并检查是否仍然依赖整体 `Should` 配置。HS291 见证里 414 提前拒绝的规范依据另由 HS-O51 交 HF 裁决，裁决结果可能改变 HF 域本身（HS309、HS310）。

## 6. 本文没有做什么

- 没有证明 `~ Drifts` 是**最弱**的客户端侧条件，只证明了它比整个 `Should` 配置弱、并且足够；反方向 `StrictAttrib ⟹ NoDrift` 没有证明，也不是本线的目标。
- 没有在运行历史上说话：`JRunD` 只给出「存在一条无漂移的运行到达该终态」。
- 没有改动任何冻结文本，没有改 HF 的定义或陈述，没有给任何已有定理加前提；`client_step_x1` 与 `strict_attrib_should` 原样保留。
- 没有判定两类失效来源能不能由一条统一的不变量同时排除。
- 本轮已随 #690 合入后的执行域重新机证：`client_step_nodrift` 按新的 `client_step_x1` 重新抄写（`MInvC` 现在是四元，多了 `PreOk` 与 `c_owner k <= vdone s`），`siminv_nodrift` 的服务器分支跟着加了写出已结束时组不变的那一路，见证里的服务器状态补齐了 `s_pre`（恒为 `[]`）。

Rocq 改动：`theories/HSIdle.v` 从 104 条增至 122 条。HS 三十三个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 918 -->共有 918 条定理、引理与推论，无公理、无未完成证明。
