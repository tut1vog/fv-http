# HS-IV-O：HS311–HS325——关闭语义，以及哪些前提属于标准自身

HS309–HS310 在修正后的执行域上重判完毕，留下三处口子（`HSLimit.rfc_gaps`）。本轮集中处理其中与**关闭**有关的那一处，并回答评审指定的两个问题：

1. 当前 HF 修正域加上 `HFLimits.CloseOn408`，能否推出严格响应归属？
2. 所用条件中哪些属于现行 HTTP 标准自身的义务，哪些属于额外安全策略？

第二个问题决定了最终能不能宣称「HTTP 标准本身具有该安全性质」。把安全性质写进执行域不算证明，所以本文每一条结论都把前提摆在明处。

## 1. HS311–HS313：一条路径关系，条件作为参数

`HSLimit.JPathD` 与 `HSLimit.JPath` 只差「客户端那一步要不要无漂移」。本轮不再为每个新条件造一条关系，而是把条件变成参数：

```coq
Inductive JPathG (P : ccfg -> cconn -> cconn -> Prop) (Q : scfg -> sconn -> sconn -> Prop) (c : ccfg) (d : scfg)
  : cconn * sconn -> list sconn -> Prop := JG_here | JG_client … P c k k' … | JG_server … Q d s s' … .
Definition NoDriftStep (_ : ccfg) (k k' : cconn) : Prop := ~ Drifts k k'.
Definition BothStep (Q1 Q2 : scfg -> sconn -> sconn -> Prop) (d : scfg) (s s' : sconn) : Prop := Q1 d s s' /\ Q2 d s s'.
```

HS312 证明已有的两条关系都是它的实例，而且是**双向**的：

```coq
Theorem jpathg_jpathd c d b ss : JPathG NoDriftStep RefusalStep c d b ss <-> JPathD c d b ss.
Theorem jpathg_jpath c d b ss : JPathG AnyStep RefusalStep c d b ss <-> JPath c d b ss.
```

HS313 给出条件的弱化与拆分（`jpathg_weaken`、`jpathg_both_left`、`jpathg_both_right`、`jpathg_close_refusal`、`jpathg_both_jpath`、`jpathg_both_jpathd`），于是「同时带 `RefusalStep` 与 `CloseOn408` 的路径」既能直接用，又能把 HS309–HS310 对 `JPath`／`JPathD` 证过的一切读出来。判定因此从不离开它所针对的那条运行。

## 2. HS314、HS315：关闭条件对服务器做了什么

`HFLimits.CloseOn408` 只管**做出 408 记录的那一步**：它要求那一步之后 `s_mode = Halted`、`s_due = true`。它值多少，要看下一步——服务器答复这条记录的时候。`W_answer` 有一条前提是「`s_due = true` 且被答的是日志里最后一条时，这一组必须结束连接」。于是：

```coq
Lemma answer_due_closes d s s' a ws : obeys (k_lv d) Should -> SStep d s s' ->
  nth_error (s_log s) (s_done s) = Some a -> (forall ws0 w, ~ Replied a ws0 w CTunnel) ->
  s_due s = true -> S (s_done s) = length (s_log s) -> s_said s' = s_said s ++ [ws] ->
  says_close (rsp_fields (last ws none_yet)) = true /\ s_mode s' = Halted /\ s_write s' = WLast.
Lemma refusal_answer_closes … (* a = Refused st f，用 HFSwitch.refused_not_tunnel 排除 W_switch *)
Theorem idle_answer_closes … (* a = Idled m，用 HFServerConn.idled_no_tunnel 排除 W_switch *)
```

两点要说准。第一，**拒绝不可能用隧道组答复**，所以 `W_switch` 不是出口（`HFSwitch.refused_not_tunnel`、`HFServerConn.idled_no_tunnel`）。第二，「最后一条响应声明 close」这一步**只在 `Should` 级服务器上成立**：它来自 `HFDuplex.Told`，而 `Told lv ws Stop` 的前提就是 `obeys lv Should`。这是 HS315，也是第 7 节要清点的前提之一。

## 3. HS316：被声明的关闭对客户端做了什么

模型里没有任何东西让客户端去看服务器的写方。到得了客户端的只有响应本身。而客户端一旦**归档**了一条声明 close 的响应，它自己的不变量（`HFClientConn.KInv` 的 `ki_told`，每一步都保持，`krun_inv`）就把它放进 `MClosed` 或 `MSwitched`，于是它不再读取；而归档响应的三个构造子（`K_interim`、`K_final`、`K_skip`）都要求 `reads`。

```coq
Theorem close_stops_client c k i r : KRun c cfresh k -> In (i, r) (c_got k) -> says_close (rsp_fields r) = true -> ~ reads k.
Corollary stopped_files_nothing c k k' : ~ reads k -> KStep c k k' -> c_got k' = c_got k.
Theorem close_stops_filing … (* 两者合起来：此后任何一步都不再归档任何响应 *)
```

这一条**不需要任何附加条件**：它是每一条客户端运行都成立的性质。

## 4. HS320：读取停下之后，日志不再增长

`HFSeq.Reads1` 里**每一个产生记录的构造子都从 `Reading` 或 `Bodying` 出发**；从 `Halted` 出发只有 `R1_halt`，而它不产生记录。于是

```coq
Lemma halted_step d s s' : s_mode s = Halted -> SStep d s s' -> s_log s' = s_log s /\ s_mode s' = Halted /\ s_due s' = s_due s.
Lemma halted_run d s s' : s_mode s = Halted -> SRun d s s' -> s_log s' = s_log s /\ s_mode s' = Halted /\ s_due s' = s_due s.
```

这正是第 2 节那条前提的来源：`CloseOn408` 在做出 408 的那一步把读取停下，此后日志永不再增长，所以那条 408 **永远是最后一条**，服务器答复它时 `W_answer` 必然走到「这一组结束连接」那一支。

```coq
Theorem close408_group_closes d s0 s1 s2 s3 f ws : obeys (k_lv d) Should -> SRun d sfresh s2 ->
  SStep d s0 s1 -> CloseOn408 d s0 s1 -> s_log s1 = s_log s0 ++ [Refused 408 f] ->
  SRun d s1 s2 -> SStep d s2 s3 -> s_done s2 = length (s_log s0) -> s_said s3 = s_said s2 ++ [ws] ->
  says_close (rsp_fields (last ws none_yet)) = true /\ s_mode s3 = Halted /\ s_write s3 = WLast.
```

## 5. HS317–HS319：连接自身的记录，以及 HS-F145 那个 OPEN

`HFServerConn.log_idled` 说每一条 `Idled` 记录都是在**空白输入**上做出的，`idle_framed` 于是说它不按 HEAD 分帧。所以只要有一条 HEAD 落在它的序号上，跨端分帧条件必然失败，而且**不需要客户端一侧的任何条件**：

```coq
Theorem idle_head_breaks c d k s i m q : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> req_method q = s_HEAD -> ~ HeadKnown k s /\ ~ Framings k s /\ ~ BodyAgrees k s.
```

HS-F145 把 `HSLimit.path_strict_limits` 第二项前提（`Idled` 不落在 HEAD 序号上）的必要性留成 OPEN，因为上一轮带这种记录的见证（HS274 的）同时违反了客户端条件。本轮的见证不违反：客户端流水线一条 HEAD 和一条 GET，**一步都没有越界**，服务器一个字节都没收到，于是按 §8 做出连接自身的 408，这条记录正落在那条 HEAD 的序号上。服务器的每一步同时满足 `RefusalStep` 与 `CloseOn408`（后者空成立，因为这条记录不是 `Refused`）：

```coq
Lemma idle_head_path m : AnswersFor [] m ->
  JPathG NoDriftStep (BothStep RefusalStep CloseOn408) cl_should origin_late (dk3, ref_s2 m) [ref_s2 m; sfresh].
Theorem idle_head_witness : …（两端 Should、JPathD、RfcRefusalPath、日志里没有任何 Refused、
  ~ HeadKnown ∧ ~ Framings ∧ ~ BodyAgrees，而 StrictAttrib 成立）
Corollary idle_premise_needed : ~ (forall c d k s ss, LimitsOk (k_lim d) -> JPathD c d (k, s) ss ->
  (forall i st f, nth_error (s_log s) i = Some (Refused st f) -> limit st) -> Framings k s).
```

**HS-F145 的 OPEN 由此关闭，答案是「必要」**：那一项前提不能删，加上 `CloseOn408` 也救不回来。同时要注意失败的是**条件**而不是归属：这条运行上客户端什么都还没归档，所以 `StrictAttrib` 成立。把两件事分开说，是因为第 6 节正要用这个区别。

## 6. HS320–HS322：第一个问题的答案是 **OPEN**，但 408 那条路线已经封上

对第 1 节那个问题，本文**不作判定**，理由写在下面；同时本轮确实把 HS310a 用的那条路线封上了。

已经机证的链条是：`CloseOn408` ⟹ 读取停下（定义）⟹ 日志冻结（HS320）⟹ 那条 408 永远是最后一条 ⟹ 答复它的那一组必须结束连接（HS314）⟹ `Should` 级服务器在最后一条响应里声明 close（HS315）⟹ 客户端归档它之后不再归档任何响应（HS316）。而 HS310a 的见证**恰恰需要客户端在归档 408 之后再归档一条**，并且它确实不满足 `CloseOn408`（`HSLimit.rfc_gaps`：那一步之后服务器仍在 `Passing`、`s_due = false`）。连接自身的记录那一侧更强：`idle_answer_closes` 说它**不需要任何附加条件**就会结束连接，因为它总是 due 且总是最后一条。

还缺的是三件事，都不作判定：

1. **既不是限额状态、也不是 408 的拒绝，在方法还没定下时做出**。`HFServerRead.Refusal` 的各支看上去都要先读到请求行（因而方法已定，`RefusalStep` 就能把分帧钉住），但 HS **没有证明**不存在这样的状态码。这是对规范的判定，交 HF（HS323）。
2. **「同类运行全部被排除」仍未机证**（HS-F144 的要求）：本轮机证的是上面那条通用链条，加上「HS310a 的见证不满足 `CloseOn408`」，**不是**「满足 `CloseOn408` 的运行里不存在同形见证」。
3. **不带 `Framings` 前提的归属归纳**没有做：现有归属定理（`HSIdle.strict_attrib_nodrift` 一系）都以跨端分帧条件为前提，而第 5 节说明在有 `Idled` 记录时那个条件本身就会失败。要在这种运行上直接证出 `StrictAttrib`，需要重做 `HSIdle.MInvC` 那一整条归纳。

所以：**HF 修正域 + `CloseOn408` ⟹ 严格响应归属，目前是 OPEN**。本轮把它从「有已知反例」推进到「已知反例被排除，且剩余缺口被定位成三件具体的事」。

## 7. 第二个问题：哪些前提是标准自身的义务

| 前提 | 性质 | 依据 |
| --- | --- | --- |
| `HFLimits.LimitsOk` | **标准自身**：限额必须落在它所针对的协议对象上（RFC 9112 §3、RFC 9110 §15.5.15 等） | HF-O51，#709 |
| `HFLimits.RefusalStep` | **标准自身**：方法已定时，响应的正文规则按那个方法（RFC 9110 §9.3.2） | HF-O51，#709 |
| `HFLimits.CloseOn408` | **额外安全策略**，不是现行标准的 SHOULD | RFC 7231 §6.5.7 曾建议，取代它的 RFC 9110 §15.5.9 已删去；RFC 9112 §9.6 只对「打算关闭连接的发送方」提出该建议（HS-F143） |
| `obeys (k_lv d) Should`（`HFDuplex.Told` 要用） | **标准自身的 SHOULD 级义务**，但形式化合规等级与 RFC 全部允许行为的对应由 HF 负责 | HS-F127 |
| `~ Drifts`／`Keeps`（客户端） | **标准自身**：客户端按自己请求的方法定界，不丢弃可归属的字节 | HS292、HS303 |
| `HSRefuse.HeadKnown`／`HSIdle.BodyAgrees`（跨端） | **尚未判定**是否可由标准推出——这正是 HS309–HS310 的 NO 所在 | `HSLimit.rfc_not_body` |

一句话：**只要结论的前提里有 `CloseOn408`，它就是关于「遵守那条策略的服务器」的结论，不是关于 HTTP/1.1 的结论。** 本文所有陈述都把这些前提留在明处，不往执行域里藏。

## 8. HS324：同一条运行上的两个方向，交付 SD-II

`HSLimit.rfc_head_desync` 一次性给出两个方向，这正是 SD-II 需要的：

```coq
Corollary sd_two_directions : exists c d k s ss,
  obeys (c_lv c) Should /\ obeys (k_lv d) Should /\ JPathD c d (k, s) ss /\ RfcRefusalPath d ss /\
  ~ ChainSmuggling (conn_obs k s) 0 /\ ~ BodyAgrees k s /\ ~ StrictAttrib k s.
```

请求方向安全（`HSJoint.hs_conn_no`，前提只有 `JRun`），而响应方向的归属在同一条运行上失败。**已有的请求边界安全结论覆盖不了响应语义失步**，两者必须在同一条运行上分别陈述、分别证明。

## 9. HS323，以及本文没有做什么

- HS323 登记在此：**既不是限额状态也不是 408 的拒绝，能不能在方法未定时做出**，是规范解释问题，交 HF 裁决。HF 这条线目前暂停，所以本轮只登记，不发任务。
- 没有判定 `LimitsOk ∧ RefusalStep ∧ CloseOn408` 是否足够（第 6 节），也没有机证「同类运行全部被排除」。
- 没有证明 `CloseOn408` 是标准自身的义务——按 HS-F143，它不是。
- 没有改动任何已有定义、陈述或冻结文本；本轮只新增一个文件。
- 没有在真实软件或真实环境里复现任何东西。

Rocq 改动：新增 `theories/HSClose.v`（25 条），其余文件未改。HS 三十五个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 1007 -->共有 1007 条定理、引理与推论，无公理、无未完成证明。
