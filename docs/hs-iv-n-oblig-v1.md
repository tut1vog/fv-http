# HS-IV-N：HS303–HS308——两项义务各自写成可独立审查的协议性质

HS292 把客户端一侧的充分条件从「整个 `Should` 配置」收缩到**一步的禁令**，HS291 证明服务器一侧去不掉。但这两件事的陈述都还绑在本开发自己的概念上：`HSIdle.Drifts` 是对 `HFClientConn.KStep` 的**足迹**刻画，`HFMulti.Framings` 直接点名 `HEAD` 这个记号。要让规范专家能独立审查它们，必须换一种写法。本文做这件事，并把「各自够不够」分别判定。

## 1. HS303：客户端一侧的义务

```coq
Definition Keeps (k k' : cconn) : Prop :=
  ~ (c_wait k = [] /\ blank (c_in k) = false /\ c_in k' = [] /\ c_got k' = c_got k).
```

读出来就是：**没有任何一条自己的请求在等的、并且不是空白的输入，不会凭空消失而不被记成一条响应**。这条性质只看两个连接状态自己的字段——待读输入、等待队列、已记录的响应——不提合规等级，不提本文件的任何不变量，也不提 `KStep` 的构造子。

```coq
Lemma keeps_nodrift k k' : Keeps k k' -> ~ Drifts k k'.
Lemma keeps_step c k k' : KStep c k k' -> (Keeps k k' <-> ~ Drifts k k').
Theorem jrunk_jrund_iff c d a b : JRunK c d a b <-> JRunD c d a b.
Lemma keeps_refl k : Keeps k k.
Lemma keeps_blank k k' : blank (c_in k) = true -> Keeps k k'.
Lemma keeps_wait k k' : c_wait k <> [] -> Keeps k k'.

Inductive JRunK (c : ccfg) (d : scfg) (a : cconn * sconn) : cconn * sconn -> Prop :=
| JK_here : JRunK c d a a
| JK_step b b' : JRunK c d a b -> JStep c d b b' -> Keeps (fst b) (fst b') -> JRunK c d a b'.

Lemma jrunk_jrund c d a b : JRunK c d a b -> JRunD c d a b.
```

`HSIdle.keeps_refl` 说明**服务器的每一步都自动满足它**（服务器不动客户端状态，而「输入消失」要求 `c_in k' = []`，与「输入不空白」矛盾），所以这条义务确实只落在客户端自己的步骤上。

重新表述**没有缩小**已经证明安全的运行域，这一点现在是机证的（HS-F139）：在客户端真能走的一步上，两种读法是**同一个条件**（`HSIdle.keeps_step`：只有 `HFClientConn.K_extra` 可能有那个足迹，其余构造子要么有请求在等、要么不动输入），于是两种运行关系**等价**（`HSIdle.jrunk_jrund_iff`：`JRunK ⟺ JRunD`）。

## 2. HS304：服务器一侧的义务

`HFMulti.Framings` 要求服务器分帧用的方法与客户端在该序号上发出的方法「在是不是 `HEAD` 上一致」。它真正服务的规则是**响应能不能带正文**（RFC 9112 §6.3 第 1 条、RFC 9110 §9.3.2），而 `Response.no_body` 就是那条规则。于是义务可以直接写成那条规则的一致性：

```coq
Definition BodyAgrees (k : cconn) (s : sconn) : Prop :=
  forall i a m q, nth_error (s_log s) i = Some a -> framed a = Some m -> nth_error (c_sent k) i = Some q ->
    forall st, no_body m st = no_body (req_method q) st.

Theorem framings_body_rule k s : Framings k s <-> BodyAgrees k s.
Corollary head_known_body_agrees c d k s : JRun c d jfresh (k, s) -> HeadKnown k s -> BodyAgrees k s.
```

等价性是双向机证的：由 `Framings` 得 `BodyAgrees` 只需改写 `no_body` 的首项；反过来取 `st = 200` 就把其余三项化为 `false`，剩下的正是 `bytes_eqb m s_HEAD = bytes_eqb (req_method q) s_HEAD`。所以这不是加强也不是削弱，而是**同一条义务的规范说法**：审查者不需要知道 `Framings`，只需要核对「两端对这条响应能不能有正文的判断是否一致」。

必须说准它是什么（HS-F138）：`BodyAgrees` 同时读 `s_log` 与 `c_sent`，**是一条跨端条件**，服务器单凭自己的状态验证不了它。它约束的也只是**拒绝与空闲响应**——`HFMulti.framed` 对 `Took` 返回 `None`，只对 `Refused` 与 `Idled` 返回 `Some`，所以正常被接下的请求不在它的范围里。准确的名字是**拒绝及空闲响应的跨端分帧一致性条件**。真正只依赖服务器自身状态的充分条件，由 HS309 从 HF 的限制条件（`HFLimits.LimitsOk`、`RefusalStep`）往下推。

## 3. HS305–HS306：两项联合

```coq
Theorem local_obligations_strict c d k s : JRunK c d jfresh (k, s) -> BodyAgrees k s -> StrictAttrib k s.
Corollary local_obligations_sim c d k s : JRunK c d jfresh (k, s) -> BodyAgrees k s -> live k -> SimAttrib k s /\ SimExact k s.
Corollary local_obligations_exception c d k s : JRunK c d jfresh (k, s) -> BodyAgrees k s -> (ExceptionAttrib k s <-> ReadLogged k s).
```

两条前提里**没有任何合规等级**，也没有 `HeadKnown`、`Framings`、`Drifts` 这些本开发内部的概念。`ExceptionAttrib` 那条按 #690 之后的形式写成双向（多出来的条件就是 `ReadLogged`，HF-R4 的提前响应可以先于它的日志记录存在）。

## 4. HS307：不再依赖整体 `Should` 配置

```coq
Theorem local_obligations_not_should : exists c d k s,
  ~ obeys (c_lv c) Should /\ ~ obeys (k_lv d) Should /\ JRunK c d jfresh (k, s) /\ JRun c d jfresh (k, s) /\
  BodyAgrees k s /\ live k /\ RespRead k 0 smug_r /\ nth_error (c_sent k) 0 = Some gq /\
  nth_error (s_said s) 0 = Some [smug_r] /\
  StrictAttrib k s /\ SimAttrib k s /\ SimExact k s.
```

见证是 `HSIdle.plain_both_lax_run`：客户端 `cl_lax`（`c_lv = Must`）与服务器 `srv_lax = mkScfg false true no_limits Must (fun _ => True)`（`k_lv = Must`），**两侧都不在 `Should` 级**，一条 `GET` 正常交换八步，每一步都满足 `Keeps`。在它上面三条归属命题全部成立。HS292 的 `nodrift_not_should` 只换掉了客户端一侧的等级，这一条把服务器一侧也换掉了：这条见证证明的是**整体 `Should` 等级并非必要前提**（HS-F140）——不是「两项义务与等级无关」那种更强的说法，本轮没有判定等级与两项义务之间的一般关系。

## 5. HS308：各自单独都不够，但不等于「必须恰好两条」

| 命题 | 判定 | 见证／证明 |
| --- | --- | --- |
| `Keeps` 逐步成立 ∧ `BodyAgrees` ⟹ `StrictAttrib` | **YES** | `HSIdle.local_obligations_strict` |
| 同上 ⟹ `SimAttrib`、`SimExact`（`live`） | **YES** | `HSIdle.local_obligations_sim` |
| 同上 ⟹ `ExceptionAttrib ⟺ ReadLogged` | **YES** | `HSIdle.local_obligations_exception` |
| 只有 `Keeps`（哪怕客户端还在 `Should` 级） | **不够** | `HSIdle.keeps_not_enough`（HS291 的运行：`HSIdle.head_desync_keeps` 证明它每一步都 `Keeps`） |
| 只有 `BodyAgrees` | **不够** | `HSIdle.body_rule_not_enough`（HS274 的运行有 `HeadKnown`，于是有 `BodyAgrees`） |
| 两项义务各自是不是本侧最弱的 | **OPEN** | 未研究 |
| 是否存在一条统一的不变量同时蕴涵两者 | **OPEN** | 未判定 |

```coq
Lemma head_desync_keeps : JRunK cl_should srv_lim jfresh (dk6, ds4).
Theorem keeps_not_enough : exists c d k s,
  obeys (c_lv c) Should /\ JRunK c d jfresh (k, s) /\ ~ BodyAgrees k s /\ ~ StrictAttrib k s.
Theorem body_rule_not_enough : exists c d k s,
  ~ obeys (c_lv c) Should /\ JRun c d jfresh (k, s) /\ BodyAgrees k s /\ live k /\ ~ StrictAttrib k s.
Corollary jrunk_not_body : ~ (forall c d k s, JRunK c d jfresh (k, s) -> BodyAgrees k s).
Corollary body_not_jrunk : ~ (forall c d k s, JRun c d jfresh (k, s) -> BodyAgrees k s -> JRunK c d jfresh (k, s)).
```

两条互不蕴涵现在各有一条显式推论可引（HS-F140）：`jrunk_not_body` 由 HS291 的运行直接读出，`body_not_jrunk` 由 `local_obligations_strict` 推出——HS274 的那条运行若也是「保留字节」的运行，它就会有严格归属，而它没有。

两条「不够」的判定合起来说明：**两项义务互不蕴涵**。这比「至少必须有两个独立条件」弱得多，而且是机证的——后者本轮仍然**不作判定**，因为互不蕴涵并不排除存在第三条、同时蕴涵两者的统一不变量。

`keeps_not_enough` 还顺带说清楚了 HS291 的那条运行到底坏在哪里：客户端**没有丢任何字节**（`head_desync_keeps`），坏的是服务器的分帧依据（`~ BodyAgrees`）。HS274 的那条运行正好相反。

## 6. 判定所在的执行域（HS-F141）

#709（HS-O51）已经合入 main。它在原有执行语义之上加了有独立规范依据的条件（`HFLimits.LimitsOk`：限制触发时具备相应协议对象的证据；`RefusalStep`：方法已确定时拒绝的分帧必须一致；两者沿一条服务器路径合起来是 `RfcRefusalPath`），并且 `HFLimits.short_not_ok` 已经机证 **HS291 的原见证不满足 `LimitsOk`**（它的限制在 `HE` 上触发，而 `HE` 固定不了任何方法）。

所以本文的判定必须按执行域分开写：

| 命题 | 原始 `JRun` 域 | #709 限制后的执行域 |
| --- | --- | --- |
| 两项义务联合充分 | **YES**（`local_obligations_strict`） | **YES**（新条件只收窄执行域，前提不变） |
| `Keeps` 单独充分 | **NO**（`keeps_not_enough`） | **待重判**（HS310a） |
| `BodyAgrees` 单独充分 | **NO**（`body_rule_not_enough`） | **待重判**（HS310b） |
| 两项互不蕴涵 | **YES**（上面两条推论） | **待重判** |

原来的 NO **保留**，但**不能直接外推**到新执行域：排除一个反例不等于全称命题成立，也不等于反例不再存在。重判是 HS309–HS310 的任务。

## 7. 本文没有做什么

- 没有证明 `Keeps` 或 `BodyAgrees` 是各自一侧**最弱**的条件。
- 没有判定是否存在一条统一的不变量同时蕴涵两者（HS303–HS310 的剩余部分）。
- 没有改动任何冻结文本，没有改 HF 的定义或陈述，没有给任何已有定理加前提；`client_step_x1`、`strict_attrib_should`、`Framings`、`HeadKnown` 原样保留。
- 没有在 #709 限制后的执行域上重判任何一条 NO（HS310a、HS310b）。本文的 `BodyAgrees` 不预设 HS-O51 的裁决：无论 HF 怎样限制 `limits`，这条义务的陈述都不变，变的是哪些执行满足它。
- 没有从 HTTP/1.1 自身推出 `BodyAgrees`：这正是 HS309 要回答的问题，也决定 HS291 揭示的是模型的过度近似还是修正后协议语义里仍然存在的响应归属问题。

Rocq 改动：`theories/HSIdle.v` 从 122 条增至 142 条。HS 三十三个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 938 -->共有 938 条定理、引理与推论，无公理、无未完成证明。
