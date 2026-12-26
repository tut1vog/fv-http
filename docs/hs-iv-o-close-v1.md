# HS-IV-O：HS311–HS325——关闭语义，以及哪些前提属于标准自身

HS309–HS310 在修正后的执行域上重判完毕，留下三处口子（`HSLimit.rfc_gaps`）。本轮集中处理其中与**关闭**有关的那一处，并回答评审指定的两个问题：

1. 当前 HF 修正域加上 `HFLimits.CloseOn408`，能否推出严格响应归属？（按 HS-F146，这个问题按客户端一侧的条件拆成三个，见第 6 节）
2. 所用条件中哪些属于现行 HTTP 标准自身的义务，哪些属于 HF 的形式化解释，哪些属于额外安全策略？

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

**HS-F145 的 OPEN 由此关闭，答案是「必要」**：那一项前提不能删，加上 `CloseOn408` 也救不回来。

但按 HS-F148，这个「必要」有明确的作用范围。失败的是**条件**而不是归属：这条运行上客户端什么都还没归档，所以 `StrictAttrib` 在它上面是**空成立**的。因此这条见证不能用来说那项前提对严格归属也必要。

| 目标结论 | 「`Idled` 不落在 HEAD 序号上」是否必要 | 依据 |
| --- | --- | --- |
| `HSRefuse.HeadKnown` | 是 | `idle_head_breaks`、`idle_head_witness` |
| `HFMulti.Framings` | 是 | `idle_premise_needed` |
| `HSIdle.BodyAgrees` | 是 | `idle_head_breaks` |
| `HSParse.StrictAttrib` | **尚未判定**（见证上空成立） | —— |

## 6. HS320–HS322：第一个问题，按客户端一侧的条件拆成三个

按 HS-F146，「修正域 + `CloseOn408` 能否推出严格响应归属」要按对客户端的要求分开问，三个问题的答案不同：

| 执行域 | `StrictAttrib` | 依据 |
| --- | --- | --- |
| 修正域 + `CloseOn408`，**对客户端无任何要求** | **NO** | `close_policy_free_client`、`close_policy_not_strict` |
| ＋ 客户端不漂移（`NoDriftStep`），服务器等级任意 | OPEN | 见证的客户端恰好漂移 |
| ＋ 客户端不漂移 ＋ 服务器 `Should` | OPEN | 同上 |

第一行不需要另找见证。`CloseOn408` 只约束一种步骤形状——往日志里追加 `Refused 408` 的那一步——所以日志里根本没有这种记录的运行，自动满足这条策略，升级一次就够了：

```coq
Lemma jpathg_add_close P Q c d b ss : JPathG P Q c d b ss ->
  (forall i f, nth_error (s_log (snd b)) i <> Some (Refused 408 f)) -> JPathG P (BothStep Q CloseOn408) c d b ss.
Theorem close_policy_free_client : exists c d k s ss, LimitsOk (k_lim d) /\ RfcRefusalPath d ss /\
  JPathG AnyStep (BothStep RefusalStep CloseOn408) c d (k, s) ss /\ … /\ ~ StrictAttrib k s /\ … /\ ~ obeys (c_lv c) Should.
```

用的就是上一轮 `HSLimit.head_known_rfc` 那条运行：它的日志里只有连接自身的记录，一条 `Refused` 都没有。**第一行的 NO 因此成立**，而且它同时说明了后两行为什么还开着：这条运行之所以失败，原因在客户端一侧（`HSLimit.idle_cross_drifts`：它丢弃了可归属的字节，也不遵守它违反的那条 SHOULD）。**真正要攻的是第三行。**

### 408 那条路线上，已经成立的和还没成立的

按 HS-F147，这里必须把四件事分开说。

1. **HS310a 的那条具体见证已被排除。** 已机证的链条是：`CloseOn408` ⟹ 读取停下（定义）⟹ 日志冻结（HS320）⟹ 那条 408 永远是最后一条 ⟹ 答复它的那一组必须结束连接（HS314）⟹ `Should` 级服务器在最后一条响应里声明 close（HS315）⟹ 客户端归档这样一条响应之后不再归档任何响应（HS316）。而 HS310a 的见证**恰恰需要客户端在归档 408 之后再归档一条**，并且它确实不满足 `CloseOn408`（`HSLimit.rfc_gaps`：那一步之后服务器仍在 `Passing`、`s_due = false`）。
2. **服务器侧与客户端侧的关闭性质各自成立。** 服务器侧是 HS314、HS315（`refusal_answer_closes`、`close408_group_closes`）；客户端侧是 HS316（`close_stops_client`、`close_stops_filing`）。连接自身的记录那一侧不需要 `CloseOn408` 这条**额外策略**（`idle_answer_closes`），但服务器 `Should` 仍然是它的前提，不是「不需要任何条件」。
3. **跨端的关闭声明保持尚未证明。** 服务器声明关闭的那条响应，与客户端在同一序号上实际归档的那条响应之间，close 字段是否保持，本文没有证，也没有假设。它不能从现有归属定理借：那些定理都以 `HFMulti.Framings` 为前提，而这正是争议运行上失败的条件，借过来就是循环。本文把它命名下来，留给 HS333–HS336：

```coq
Definition CloseKept (k : cconn) (s : sconn) : Prop :=
  forall i ws r, nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
    says_close (rsp_fields (last ws none_yet)) = true -> says_close (rsp_fields r) = true.
Theorem close_kept_stops c k s i ws r : KRun c cfresh k -> CloseKept k s -> … -> ~ reads k.
```

   `close_kept_stops` 说明这一条正好是 HS315 到 HS316 之间缺的那一步，而且只缺这一步。
4. **同类运行的普遍排除仍为 OPEN**（HS-F144 的要求）：本轮机证的是上面那条链条，加上「HS310a 的见证不满足 `CloseOn408`」，**不是**「满足 `CloseOn408` 的运行里不存在同形见证」。要在这种运行上直接证出或证伪 `StrictAttrib`，还需要一条不以 `Framings` 为前提的归属归纳，也就是重做 `HSIdle.MInvC` 那一整条归纳（HS337–HS340）。

## 7. 第二个问题：规范原文、HF 的形式化解释、HS 的充分条件

按 HS-F149，这三者要分开。写进执行域的安全性质不算证明，所以下表的第二列才是结论能说什么的依据。

| 条件 | 身份 | 依据 |
| --- | --- | --- |
| `HFLimits.LimitsOk` | **有规范依据的 HF 形式化限制**：限额必须落在它所针对的协议对象上 | RFC 9112 §3、RFC 9110 §15.5.15；HF-O51，#709 |
| `HFLimits.RefusalStep` | **有规范依据的 HF 分帧限制**：方法已定时，响应的正文规则按那个方法 | RFC 9110 §9.3.2；HF-O51，#709 |
| `HFDuplex.Told`（要 `obeys (k_lv d) Should`） | **规范 SHOULD 的形式化表达** | RFC 9112 §9.6；合规等级与 RFC 允许行为的对应由 HF 负责（HS-F127） |
| `HSIdle.Keeps`／`NoDriftStep` | **已证可由当前 HF `Should` 客户端推出的局部充分条件**，不是规范原文 | HS292、HS303；RFC 9112 §9.2 只说没有未决请求时收到的数据不得当作有效响应、并建议关闭（纯 CRLF 例外），与状态转换式的 `Keeps` 之间仍有形式化解释的距离 |
| `HFLimits.CloseOn408` | **额外安全策略**，不是现行标准的 SHOULD | RFC 7231 §6.5.7 曾建议，取代它的 RFC 9110 §15.5.9 已删去；RFC 9112 §9.6 只对「打算关闭连接的发送方」提出该建议（HS-F143） |
| `HSIdle.BodyAgrees`（含 `HSRefuse.HeadKnown`、`HFMulti.Framings`） | **跨端语义条件，当前模型中无法普遍推出** | `HSLimit.rfc_not_body` |

两句话：**只要结论的前提里有 `CloseOn408`，它就是关于「遵守那条策略的服务器」的结论，不是关于 HTTP/1.1 的结论**；而 `Keeps`／`NoDrift` 虽有规范依据，形式化的是 HS 自己选的充分条件，不能当成规范原文引用。本文所有陈述都把这些前提留在明处。

## 8. HS324：同一条运行上的两个方向，交付 SD-II

`HSLimit.rfc_head_desync` 一次性给出两个方向，这正是 SD-II 需要的：

```coq
Corollary sd_two_directions : exists c d k s ss,
  obeys (c_lv c) Should /\ obeys (k_lv d) Should /\ JPathD c d (k, s) ss /\ RfcRefusalPath d ss /\
  ~ ChainSmuggling (conn_obs k s) 0 /\ ~ BodyAgrees k s /\ ~ StrictAttrib k s.
```

请求方向安全（`HSJoint.hs_conn_no`，前提只有 `JRun`），而响应方向的归属在同一条运行上失败。**已有的请求边界安全结论覆盖不了响应语义失步**，两者必须在同一条运行上分别陈述、分别证明。

## 9. HS323 的两半，以及本文没有做什么

按 HS-F150，HS323 其实是两个问题，只有后一个要等 HF：

1. **当前 `HFServerRead.Refusal` 的定义允不允许**「既不是限额状态、也不是 408 的拒绝，在方法还没定下时做出」——这是 HS 自己的证明工作，本轮已经开工。
2. **规范应不应该允许**这种情形——这要 HF 裁决，HF 这条线暂停，所以只登记，不发任务。

第一问本轮推进如下。联合运行里服务器读到的是客户端写出的东西的前缀，而客户端写的是完整的严格请求（`HFOctets.ReqOctets strict`）。光凭这一点就排除掉九支里的两支，因为它们都说「再来什么也成不了请求」，而请求的剩余部分恰恰就能：

```coq
Lemma prefix_not_hopeless u q cl x : ReqOctets strict u q cl -> Begins x u -> ~ Hopeless x.
Lemma prefix_not_bad_line u q cl x : ReqOctets strict u q cl -> Begins x u -> ~ BadRequestLine x.
Theorem prefix_refusal_cases … : Refusal lim lv x st -> (st = 411 /\ LengthRequired x) \/ (st = 400 /\ EmptyHost x)
  \/ (st = 501 /\ UnimplementedMethod x) \/ (st = 417 /\ ExpectOther x) \/ (st = 408 /\ …) \/ limit st.
```

剩下的五支里，501 和 417 自己就把方法定下了（两者都已读到请求行，`HFLimits.method_fixed_start`），于是 `RefusalStep` 对它们的分帧有约束：

```coq
Lemma unimplemented_fixed x : UnimplementedMethod x -> exists m, MethodFixed x m.
Lemma expect_other_fixed x : ExpectOther x -> exists m, MethodFixed x m.
Theorem refusal_open_cases … : Refusal lim lv x st -> ~ limit st -> st <> 408 ->
  (exists m, MethodFixed x m) \/ (st = 411 /\ LengthRequired x) \/ (st = 400 /\ EmptyHost x).
```

**所以模型内部还开着的只剩两支：411 和空 Host 的 400。** 这两支的分类是 HS329–HS332，不等 HF。顺带，HS291／HS310a 那个具体输入上，前两支也已确认不可用（`pre2_not_hopeless`），所以那里 408 确实是唯一能做的早期拒绝。

本文没有做的：

- 没有判定第 6 节表里的后两行，也没有机证「满足 `CloseOn408` 的运行里不存在同形见证」。
- 没有证明跨端的 `CloseKept`，也没有把它当作前提使用。
- 没有证明 `CloseOn408` 是标准自身的义务——按 HS-F143，它不是。
- 没有判定「`Idled` 不落在 HEAD 序号上」对 `StrictAttrib` 是否必要（第 5 节的表）。
- 没有研究最弱条件、统一不变量或独立条件的最少数量。
- 没有改动任何已有定义、陈述或冻结文本；本轮只新增一个文件。
- 没有在真实软件或真实环境里复现任何东西。

Rocq 改动：新增 `theories/HSClose.v`（36 条），其余文件未改。HS 三十五个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 1018 -->共有 1018 条定理、引理与推论，无公理、无未完成证明。
