# HS-IV-N：HS309–HS310——修正后的执行域上，响应归属仍然要一条跨端条件

HF-O51 已经闭合（#709）。它没有改动执行语义，而是在语义之上加了两条**自带规范依据**的条件：`HFLimits.LimitsOk`（服务器宣称达到的限额，必须落在它所针对的协议对象上）与 `HFLimits.RefusalStep`（在已到的八位组已经定下方法时，拒绝必须按那个方法分帧），两条沿一条服务器路径合起来是 `HFLimits.RfcRefusalPath`。

评审的裁决是明确的：**排除一个反例不等于全称命题成立**。HS291 的原见证确实被排除了，但 HS291 与 HS274 必须在新执行域上**重判**。本文做这件事，并回答本轮最关心的问题：经过 HF 对规范语义的修正，HTTP/1.1 自身能不能推出 HS304 的跨端分帧一致性。

答案是**不能**。

## 1. HS309a：条件绑在同一条联合运行上

`HFLimits.RfcRefusalPath` 是对一串服务器状态说的。要让它有意义，这串状态必须是**这条联合运行实际走过的**那一串，而不是「另一条到达相同服务器终态的合规路径」。于是定义

```coq
Inductive JPathD (c : ccfg) (d : scfg) : cconn * sconn -> list sconn -> Prop :=
| JPD_here : JPathD c d jfresh [sfresh]
| JPD_client k k' s ss : JPathD c d (k, s) ss -> KStep c k k' -> Begins (c_all k') (s_out s) ->
    FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> ~ Drifts k k' -> JPathD c d (k', s) ss
| JPD_server k s s' ss : JPathD c d (k, s) ss -> SStep d s s' -> Begins (s_all s') (c_out k) ->
    FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> RefusalStep d s s' -> JPathD c d (k, s') (s' :: ss).
```

这就是 `HFConn.JStep`，把本轮的两条条件各挂在该挂的一侧：客户端的每一步不漂移（HS292），服务器的每一步保持 `RefusalStep`。它顺带记下走过的服务器状态，新的在前。

要对**服务器一侧单独**下判定，客户端必须放开，但服务器路径仍然必须是这条运行自己走过的那一串。于是另有一条只保留服务器侧条件的关系（HS-F142）：

```coq
Inductive JPath (c : ccfg) (d : scfg) : cconn * sconn -> list sconn -> Prop := …
Lemma jpathd_jpath c d b ss : JPathD c d b ss -> JPath c d b ss.
Theorem jpath_rfc c d k s ss : LimitsOk (k_lim d) -> JPath c d (k, s) ss ->
  RfcRefusalPath d ss /\ hd_error ss = Some s /\ JRun c d jfresh (k, s) /\ SRun d sfresh s.
```

`JPath` 就是 `JPathD` 去掉无漂移那一条、别的一字不改，所以 `HSLimit.jpathd_jpath` 保证前几节关于 `JPath` 的结论把无漂移的运行也盖住。

```coq
Theorem jpathd_rfc c d k s ss : LimitsOk (k_lim d) -> JPathD c d (k, s) ss ->
  RfcRefusalPath d ss /\ hd_error ss = Some s /\ JRunD c d jfresh (k, s) /\ JRun c d jfresh (k, s) /\ SRun d sfresh s.
```

`HSLimit.jpathd_refusal` 证明记下的那串状态确实是 `HFLimits.RefusalPath`，`HSLimit.jpathd_head` 证明它的头就是当前服务器状态，`HSLimit.jpathd_jrund`、`jpathd_jrun` 把它接回已有的两种运行关系。于是本文此后说「这条运行在修正后的执行域里」，指的都是**它自己的服务器步骤**满足那两条条件。

## 2. HS309b、HS309c：限额拒绝的方法是客户端发出的方法

HF 留给 HS 的那一侧是：`HFLimits.rfc_limit_head` 说「限额拒绝时，输入里已经定下了方法」，但「定下的那个方法」与**客户端在该序号上实际发出的请求**之间还隔着一层，这一层在客户端那边，由 HS 接。

```coq
Theorem limit_refusal_method … : SStep d s s' -> s_log s' = s_log s ++ [Refused st f] -> limit st ->
  nth_error (c_sent k) i = Some q -> f = req_method q.
Theorem path_limit_method c d k s ss i st f q : LimitsOk (k_lim d) -> JPathD c d (k, s) ss ->
  nth_error (s_log s) i = Some (Refused st f) -> limit st -> nth_error (c_sent k) i = Some q -> f = req_method q.
```

接法是 `HFConn.conn_split`（把服务器已读的八位组切成「前 i 条请求的文本」加「第 i 条的读点」）加 `HFServerConn.server_log` 与 `HFSeq.sequence_boundary`（同一段输入上两条同长的 `Reading` 序列读点相同），再用 `HFClientConn.client_texts`、`HFSeq.texts_nth`、`texts_unique` 把前缀消掉，最后用 `HFOctets.octets_strict` 与 `Head_start` 把「定下的方法」与「发出的请求的方法」对上（`HSLimit.step_request_start`）。`HSLimit.step_request_exists` 补上「输入非空白时该序号上一定有请求」。

由此得到服务器一侧的充分条件，前提里**只**有限额拒绝这一类记录：

```coq
Corollary path_head_known … : (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> limit st) ->
  (forall i m q, nth_error (s_log s) i = Some (Idled m) -> nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) ->
  HeadKnown k s.
Theorem path_strict_limits … : Framings k s /\ StrictAttrib k s /\ (live k -> SimAttrib k s /\ SimExact k s).
```

这是 HS310c：客户端一侧的无漂移与服务器一侧的 RFC 条件**合起来**给出严格归属。它的代价写在前提里——日志里的拒绝**都必须是限额拒绝**，连接自身的空闲记录必须不落在 `HEAD` 上。两项前提的必要性**判定不同**（HS-F145）：第一项去不掉，第 4 节给出反例；第二项目前仍是 **OPEN**——第 5 节那条带 `Idled` 记录的见证**同时**违反客户端的无漂移条件，所以它不能说明「在其余前提不变的情况下」这一项去不掉。

## 3. HS309d：HS291 的原见证被配置本身排除

```coq
Theorem head_desync_excluded :
  lim_pre2 414 (B "HE") /\ ~ LimitsOk (k_lim srv_lim) /\ (forall ss, ~ RfcRefusalPath srv_lim ss).
```

`HSIdle.srv_lim` 在两个八位组进来时就宣告 414，而那两个八位组是 `"HE"`：此刻还没有任何方法被定下（`HFLimits.he_unfixed`——`"HE"` 后面既可以接 `AD`，也可以接别的 token），所以这条限额没有它所针对的协议对象。`HFLimits.short_not_ok` 把这件事变成 `LimitsOk` 的失败，于是这台服务器的**任何**路径都不是 `RfcRefusalPath`。排除它的是**配置**，与运行怎么走无关。

## 4. HS310a：同样的两个八位组，在新执行域上重判——仍然是 NO

HS291 要服务器做的事是：**在方法还没定下时决定一条拒绝，并按一个不是 HEAD 的方法分帧**。限额给不了（上一节），但 RFC 9110 §15.5.9 的 408 给得了：两个八位组进来时没有任何请求完成，服务器可以答 408 并继续读（`HFServerRead.MayWait`、`E_waits`）。

```coq
Lemma may_wait_pre2 : MayWait pre2.
Lemma refusal_408_pre2 : Refusal no_limits Should pre2 408.
Lemma ends_408 : Ends origin_late EOpen pre2 (Refused 408 as_get) Passing false.
Lemma rfc_desync_path : JPathD cl_should origin_late (ek6, es4) [es4; es3; es2; ds1; sfresh].
```

这台服务器是 `HSRefuse.origin_late`：**没有任何限额**，所以 `LimitsOk` 自动成立（`HFLimits.no_limits_ok`）；它的日志项按 GET 分帧，而 `"HE"` 不定方法，于是 `HFLimits.RefusalEntry` 也自动成立。十步运行与 HS291 同形：客户端流水线一条 `HEAD` 和一条 `GET`，整条写出 `HEAD`，只有前两个八位组到达服务器；服务器答一条带正文的 408，正文恰好是一段完整的 200 响应文本；客户端按自己那条 `HEAD` 定界（对 HEAD 的响应没有正文，不管 `Content-Length` 写什么），读到头部就停，正文成为它读到的下一条响应，记在那条 `GET` 的序号上。

```coq
Theorem rfc_head_desync : exists c d k s ss,
  obeys (c_lv c) Should /\ obeys (k_lv d) Should /\
  JPathD c d (k, s) ss /\ RfcRefusalPath d ss /\ LimitsOk (k_lim d) /\ hd_error ss = Some s /\ … /\
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> ~ limit st) /\ … /\
  ~ ChainSmuggling (conn_obs k s) 0 /\
  ~ Framings k s /\ ~ BodyAgrees k s /\ ~ HeadKnown k s /\
  ~ StrictAttrib k s /\ ~ SimAttrib k s /\ ~ RespAttrib k s /\ ~ ExceptionAttrib k s /\ ~ RequestAttrib k s.
```

两侧都是 `Should`，客户端一步都没有漂移，服务器的**每一步**都满足 `RefusalStep`，服务器的限额满足 `LimitsOk`——而五条归属命题连同 HS304 的跨端分帧一致性**同时失败**。结论里专门留了一条 `forall i st f, … -> ~ limit st`：这条拒绝**不是**限额拒绝，所以第 2 节的桥接对它一句话也说不上。请求方向的边界安全照旧保留（`~ ChainSmuggling`）。

由此得到本轮那个问题的答案，写成两条可以直接引用的推论：

```coq
Corollary rfc_not_body : ~ (forall c d k s ss, obeys (c_lv c) Should -> obeys (k_lv d) Should ->
  JPathD c d (k, s) ss -> RfcRefusalPath d ss -> BodyAgrees k s).
Corollary rfc_not_strict : … -> StrictAttrib k s).
```

**修正后的协议语义本身推不出 `BodyAgrees`。** HS291 揭示的不只是「HF 现在已经给了依据的那种限额」带来的过度近似。

判定的域必须写清楚（HS-F131、HS-F141）：

| 命题 | 状态 |
| --- | --- |
| `∃ e ∈ HF ∧ RfcRefusalPath ∧ NoDrift. ¬StrictAttrib(e)` | **已证**（`HSLimit.rfc_head_desync`） |
| `∃ e ∈ RFCConformingHTTP. ¬StrictAttrib(e)` | **尚未证明** |

两者不可合并。本文**没有**说真实服务器会把一段完整响应文本放进 408 的正文里，也**没有**说这条运行里谁违反了 RFC：408 这条拒绝本身有规范依据，按 GET 分帧之所以在模型里通过，是因为此刻没有方法被定下、`RefusalEntry` 对它没有任何约束——这正是 HF-O51d 留下的口子。

## 5. HS310b：HS274 在新执行域上重判——也仍然是 NO

HS274 的见证是**连接自身的 408**：服务器记的是 `Idled`，从头到尾没有一条 `Refused`。`HFLimits.RefusalEntry` 对 `Idled` 记录无条件成立，服务器又没有限额，所以它的路径**原封不动**留在修正后的执行域里。

判定必须把运行与路径绑在一起说（HS-F142）：下面的 `JPath` 是**同一条**联合运行，服务器的每一步都带着 `RefusalStep`，不是「另有一条到达相同服务器终态的合规路径」。

```coq
Lemma lax_cross_path m : AnswersFor [] m ->
  JPath cl_lax origin_late (km5, sm4 m) [sm4 m; sm3 m; sm2 m; ref_s2 m; sfresh].
Theorem head_known_rfc : exists c d k s ss,
  JPath c d (k, s) ss /\ RfcRefusalPath d ss /\ hd_error ss = Some s /\ JRun c d jfresh (k, s) /\
  HeadKnown k s /\ Framings k s /\ BodyAgrees k s /\ live k /\ … /\
  ~ StrictAttrib k s /\ ~ SimAttrib k s /\ ~ RespAttrib k s /\ ~ obeys (c_lv c) Should.
Corollary rfc_body_not_enough :
  ~ (forall c d k s ss, JPath c d (k, s) ss -> RfcRefusalPath d ss -> BodyAgrees k s -> StrictAttrib k s).
```

把这条运行排除在 HS310c 前提之外的是**客户端**那一步，而且是指得出来的一步：它丢掉 408 头部的那一步正是一个漂移步（`HSLimit.idle_cross_drifts`：`Drifts km1 km2`，因而 `~ Keeps km1 km2`）。

于是 HS-F141 那张表在新执行域上填满了：

| 命题 | 原始 `JRun` 域 | 修正后的执行域 |
| --- | --- | --- |
| 两项义务联合充分 | **YES** | **YES**（`HSLimit.path_strict_limits`） |
| 客户端条件单独充分 | **NO** | **NO**（`HSLimit.rfc_head_desync`、`rfc_not_body`） |
| 服务器侧跨端条件单独充分 | **NO** | **NO**（`HSLimit.head_known_rfc`、`rfc_body_not_enough`） |
| 两项互不蕴涵 | **YES** | **YES**（上面两条各给一个方向） |

和上一轮一样，这里的「互不蕴涵」**不等于**「至少必须有两个独立条件」：是否存在同时蕴涵两者的统一不变量，本轮仍不作判定（评审要求暂不研究）。

## 6. HS310d：仍然推不出来的那几处

三处，每一处都有机证的见证（`HSLimit.rfc_gaps`）。

1. **方法未定时的拒绝。** `"HE"` 进来时，`RefusalEntry` 对 `Refused 408 f` 里的 `f` **没有任何约束**（`forall f, RefusalEntry pre2 (Refused 408 f)`）。这就是 HF-O51d，也是第 4 节见证用的那一处。
2. **连接自身的记录。** `RefusalEntry` 对每一条 `Idled` 记录无条件成立（`forall a x, RefusalEntry x (Idled a)`），所以第 5 节的见证完全不受它影响。
3. **408 随附的关闭。** 这是一条**独立策略，不是现行标准的 SHOULD**（HS-F143）：RFC 7231 §6.5.7 曾建议随 408 发送 `close`，取代它的 RFC 9110 §15.5.9 **已经删去**这条建议，而 RFC 9112 §9.6 要求的是「打算关闭连接的发送方宜发送 `close`」。HF 在 #709 里正是这样安置它的——`HFLimits.CloseOn408` 单列，没有放进 `RfcRefusalPath`。第 4 节的见证不满足它（`~ CloseOn408 origin_late ds1 es2`：那一步之后服务器仍在 `Passing`、`s_due = false`）——服务器答完 408 继续读，正是这一点让客户端能把 408 的正文读成下一条响应。

第 3 点要把话说准（HS-F144）。本文机证的只有一句：**第 4 节这条具体见证不满足 `CloseOn408`**。从「`s_due = true`」到「客户端进入 `MClosed` 因而不再读下一条」，中间还要经过 `W_answer`（它有一条前提是「`s_due = true` 且被答的是日志里最后一条时，这一组必须结束连接」）、`Told`、响应解析与 `K_final` 这几道语义环节，本轮**没有**把这条链机证出来，所以不能说同类运行全部被排除。更不能说「三条合起来（`LimitsOk`、`RefusalStep`、`CloseOn408`）就足够」：既没有证明也没有反例，别的状态码、别的时机仍然可能给出同形的错位。这些都是下一轮（HS311–HS325）的问题。

## 7. 本文没有做什么

- 没有改动任何已有定义或陈述，没有给任何已有定理加前提，没有碰冻结文本；HS291 的原判定（NO）**原样保留**，没有因为见证被新域排除而改判。
- 没有证明 `~ Drifts`、`Keeps`、`BodyAgrees`、`HeadKnown` 中任何一条是**最弱**的条件，也没有判定是否存在统一的不变量或「独立条件的最少数量」（评审要求暂不研究）。
- 没有把「模型里存在反例」说成「RFC 允许该行为」：第 4 节那张表把两个命题分开写。
- 没有判定 `LimitsOk ∧ RefusalStep ∧ CloseOn408` 是否足够（第 6 节），也没有机证「同类运行全部被 `CloseOn408` 排除」——本文只证了现有见证被排除（HS-F144）。
- 没有证明 HS310c 第二项前提（`Idled` 不落在 `HEAD` 上）在其余前提不变时去不掉，这一项仍是 **OPEN**（HS-F145）。
- 没有把「`CloseOn408` 究竟算不算现行 HTTP 标准自身的义务」这个规范解释问题判定下来：它登记在此，等 HF 裁决（HS323；HF 线目前暂停，本轮不向它发任务）。
- 没有在真实软件或真实环境里复现任何东西：全部结论都是 Rocq 里对模型的陈述。

Rocq 改动：新增 `theories/HSLimit.v`（44 条），其余文件未改。HS 三十四个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 982 -->共有 982 条定理、引理与推论，无公理、无未完成证明。
