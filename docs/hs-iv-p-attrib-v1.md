# HS-IV-P：HS326–HS345——严格响应归属，能定则定

HS-IV-O 把第一个问题按客户端一侧的条件分成三档，只判定了最宽的那一档。本轮冻结这三档，把能判定的判定掉；判定不下来的地方，说清楚缺的是哪一条，而不是再加一条前提。

本轮的出发点是评审给的判断：**`HFMulti.Framings` 是现有证明所用的充分条件，可能强于真正需要的安全性质。** 所以本轮不以恢复它为目标，直接对着归属性质做，并回答三个问题：形式化协议自身能保证什么、哪些保证不了、加哪些具体条件能恢复。

## 1. HS326–HS328：三个执行域，以及最宽那一档的判定

三档都带 #709 的修正域（`HFLimits.LimitsOk` 与 `HFLimits.RefusalStep`）和关闭策略（`HFLimits.CloseOn408`），都落在同一条联合运行上（`HSClose.JPathG`），区别只在对客户端的要求，第三档再加服务器等级：

```coq
Definition DomFree   … := LimitsOk (k_lim d) /\ JPathG AnyStep      (BothStep RefusalStep CloseOn408) c d b ss.
Definition DomKeep   … := LimitsOk (k_lim d) /\ JPathG NoDriftStep  (BothStep RefusalStep CloseOn408) c d b ss.
Definition DomShould … := DomKeep c d b ss /\ obeys (k_lv d) Should.
```

`dom_should_keep`、`dom_keep_free` 给出包含关系，`dom_free_run` 说三档都是真正的联合运行且服务器路径就是它自己的（`RfcRefusalPath`），`dom_should_nonvacuous`、`dom_keep_nonvacuous` 说三档都不空（HS319 的见证落在最窄的那一档里，两端 `Should`，服务器日志非空）。

| 执行域 | `StrictAttrib` | 依据 |
| --- | --- | --- |
| `DomFree`（对客户端无要求） | **NO** | `dom_free_not_strict`（HS-IV-O 的 `close_policy_free_client`） |
| `DomFree` ＋ 服务器 `Should` | **NO** | `dom_free_should_not_strict`（本轮，见第 6 节） |
| `DomKeep`（客户端不漂移） | **OPEN** | 第 5 节 |
| `DomShould` | **OPEN** | 第 3、5、6 节 |
| `DomKeepSeen`（`DomKeep` ＋ 两个守卫）＋ 无 408 拒绝 ＋ `Idled` 不在 HEAD 序号上 | **YES** | `dom_keep_seen_strict`，第 5 节 |

## 2. HS329–HS332：拒绝条件的分类，以及 HS310c 前提的放宽

**本轮最主要的结果在这里。** HS310c 原来的前提是「日志里每一条拒绝都是限额状态」，现在放宽成「日志里没有 408 拒绝」。

### 2.1 一条拒绝是怎么做出来的

`HFServerRead.ServerSays` 有两支会拒绝。一支是 `Refusal`（经 `Spec.Allowed`），另一支是 §8 允许的「连接已不能再读时，对已经开始但不完整的请求回一个错误」。后者对方法不作任何要求，所以它和 408 是同一形状的洞：

```coq
Theorem refusal_or_closing d e x st f : MayRefuse d e x st f ->
  Refusal (k_lim d) (k_lv d) x st \/ (e <> EOpen /\ NoRequest x /\ (st = 400 \/ st = 408)).
```

### 2.2 `Allowed` 那一支：方法必定已定

服务器在联合运行里读到的，是客户端写出的完整严格请求的前缀（或者包含了它），两者作为字符串可比。于是九支里有两支当场出局，因为它们都说「再来什么也成不了请求」——而请求的剩余部分恰恰就能（`text_req`、`text_not_hopeless`、`text_not_bad_line`）。

余下的四个具名状态都是在读到完整请求行之后才做出的：411 和 417 要字段，空 Host 的 400 要整条请求，501 要方法。其中 411 的头部是按 `Spec.lenient` 读的，它与 `Spec.lenient_req` 只差一个标志——字段冒号前的空白——而这个标志在起始行位置上根本不被查询（`Spec.ws_colon_at`），所以它读到的行同样是 `lenient_req` 的行：

```coq
Lemma reqline_req c rl : ReqLine lenient c rl -> ReqLine lenient_req c rl.
Lemma reqstart_req x rl x1 : ReqStart lenient x rl x1 -> ReqStart lenient_req x rl x1.
Theorem refusal_line … : ReqOctets strict u q cl -> x ++ w = u ++ rest -> Refusal lim lv x st ->
  ~ limit st -> st <> 408 -> exists m t v x1, ReqStart lenient_req x (m, t, v) x1.
```

一旦输入里有完整请求行，`HFDuplex.AnswersFor`（`HFLimits.MayRefuse` 本来就带着它）直接把分帧钉死，不需要再加条件：

```coq
Theorem mayrefuse_line_method … : MayRefuse d e x st f -> ReqStart lenient_req x (m, t, v) x1 -> f = m.
```

### 2.3 运行层面：两个守卫

要把这件事搬到运行上，需要两个守卫，它们正是 `HFLimits.RefusalEntry` 与 §8 留下的空档：

```coq
Definition SeenRefusalStep (c : scfg) (s s' : sconn) : Prop :=
  forall st f, s_log s' = s_log s ++ [Refused st f] ->
    limit st \/ st = 408 \/ (s_end s = EOpen /\ blank (s_in s) = false).
```

即：既不是限额状态也不是 408 的拒绝，是在读侧仍开着、并且确实收到了字节的情况下做出的。状态是限额时这条什么也没多要（`LimitsOk` 经 `HFLimits.basis_fixed` 本来就给出这两件事）。有了它：

```coq
Theorem path_refusal_method … : LimitsOk (k_lim d) ->
  JPathG NoDriftStep (BothStep RefusalStep SeenRefusalStep) c d (k, s) ss ->
  nth_error (s_log s) i = Some (Refused st f) -> st <> 408 -> nth_error (c_sent k) i = Some q -> f = req_method q.
Theorem path_head_known_seen … (HeadKnown，前提只剩「没有 408 拒绝」与「`Idled` 不落在 HEAD 序号上」)
Theorem path_strict_seen … (Framings ∧ StrictAttrib ∧ (live -> SimAttrib ∧ SimExact))
```

### 2.4 还需要 HF 解释的部分

- §8 的那一支：规范允许在连接收尾时对不完整请求回 400，但没有说这种响应该按哪个方法分帧。`SeenRefusalStep` 的第三个析取支就是这件事的形式化。**规范是否应当允许这样分帧，属于 HF 的裁决（HS323 的后一半）。**
- `Refusal` 的 408 支要求「输入里还没有完整的严格请求」，所以 408 必然在方法未定时也能做出——这是本来就知道的那个洞，不是本轮新增。

## 3. HS333–HS336：跨端的关闭保持，在宽域上是 NO

`HSClose.CloseKept`（服务器声明 close 的那条响应，与客户端在同一序号上归档的那条之间，close 字段保持）在**最宽的那一档上不成立**：

```coq
Theorem close_not_kept : exists c d k s ss, DomFree c d (k, s) ss /\ ~ CloseKept k s /\ ~ StrictAttrib k s.
```

HS328 那条运行上，服务器写的第 0 组是一条带 close 的 408，而客户端在序号 0 上归档了一个 200——它读的是 408 正文里的那条响应。关闭策略帮不上忙：那条运行的日志里一条 `Refused` 都没有，策略空成立。同一条见证在 `Should` 级服务器上也成立（第 6 节）。

**但这条见证的客户端是漂移的**，所以它对不漂移的两档什么也没说：

| 命题 | 判定 | 依据 |
| --- | --- | --- |
| `DomFree ⟹ CloseKept` | **NO** | `close_not_kept` |
| `DomFree` ＋ 服务器 `Should` `⟹ CloseKept` | **NO** | `dom_free_should_not_strict` |
| `DomKeep ⟹ CloseKept` | **OPEN** | —— |
| `DomShould ⟹ CloseKept` | **OPEN** | —— |

它也不能从归属定理借：精确形式的归属**反过来蕴涵**它，

```coq
Definition GotDecided (k : cconn) (s : sconn) : Prop := forall i r, In (i, r) (c_got k) -> nth_error (s_said s) i = Some [r].
Theorem got_decided_close_kept k s : GotDecided k s -> CloseKept k s.
```

所以拿它去证归属是循环的。**非循环的路线在响应层，而且是 HS 自己的证明工作，不必等 HF**：`Response.RHead` 的定义根本不提请求方法，而 `Response.v` 里已有现成的证明套路——同一输入上的两次 `RHead` 经 `Response.RHead_mono` 搬到同一个 profile，再由 `Response.rhead_exec_complete` 得到同一个执行结果，字段语义的一致由 `SpRun.field_values_sim` 给出。所以「同一段字节在两个不同请求方法下的解析，头部字段语义一致」是可证的，`Response.resp_unique` 只对同一方法成立这件事并不构成障碍——它是整条响应（含正文）的唯一性，而这里只需要头部。这是下一轮 HS346–HS349。

另外，`CloseKept` 现在的写法比链条实际需要的强：它要求服务器那一组**最后一条**响应的 close 声明，传到客户端在该序号下归档的**每一条**记录，而同一组里还可能有中间响应。应当改成只针对最终响应的命题（HS350–HS352）。

## 4. HS337–HS340：豁免一个序号确实放宽了条件，但现有归纳套不上

`HeadKnown`、`Framings`、`BodyAgrees` 都是逐序号陈述的，所以「豁免一个序号」立刻可写：

```coq
Definition HeadKnownBut (n : nat) (k : cconn) (s : sconn) : Prop := forall i a m q, i <> n -> … -> m = s_HEAD.
Theorem head_known_but_head n k s : HeadKnownBut n k s ->
  (forall q, nth_error (c_sent k) n = Some q -> req_method q <> s_HEAD) -> HeadKnown k s.
Corollary head_known_but_none n k s : HeadKnownBut n k s -> nth_error (c_sent k) n = None -> HeadKnown k s.
Theorem head_known_but_equiv n k s q : nth_error (c_sent k) n = Some q -> req_method q <> s_HEAD ->
  (HeadKnownBut n k s <-> HeadKnown k s).
```

也就是说：**豁免一个序号，只有当那个序号上正好压着一条 HEAD 时才真的放宽**，而那恰恰就是争议见证的形状——`but_not_enough` 给出 HS319 的见证满足 `HeadKnownBut 0` 而不满足 `HeadKnown`，这正说明这条放宽**是有实质内容的**。

本节没有证伪「`HeadKnownBut n` ＋ 豁免序号上的某个终止条件 ⟹ `StrictAttrib`」，这个方向保留。已经确定的只是：现有归属定理以整体 `Framings` 为前提，所以不能原样套到这些运行上，需要调整归纳不变量（`HSIdle.MInvC`，HS356–HS358）。

## 5. HS341–HS342：不漂移的客户端，两个执行域要分开记

把第 2 节的两个守卫加进服务器步骤，得到一个比 `DomKeep` 更窄的域：

```coq
Definition DomKeepSeen … := LimitsOk (k_lim d) /\
  JPathG NoDriftStep (BothStep (BothStep RefusalStep CloseOn408) SeenRefusalStep) c d b ss.
Theorem dom_keep_seen_strict … : DomKeepSeen c d (k, s) ss ->
  (日志里没有 408 拒绝) -> (`Idled` 不落在 HEAD 序号上) -> Framings k s /\ StrictAttrib k s /\ ….
```

`dom_keep_seen_keep` 只给出 `DomKeepSeen ⟹ DomKeep` 一个方向，所以两个域的剩余义务必须分开登记：

| 执行域 | 还没覆盖的情况 |
| --- | --- |
| `DomKeepSeen` | (1) 408 拒绝；(2) HEAD 序号上的连接自身记录（`Idled`） |
| `DomKeep` | 以上两类，外加 (3) **不满足 `SeenRefusalStep` 的拒绝**——读侧已不开，或者输入是空白的那些 |

第 (3) 类是否真的存在，取决于两个守卫能不能从原始执行域推出来，这一条本轮**未判定**，是 HS359–HS360。在它判定之前，不能说 `DomKeep` 只剩两类记录。

条件链本身是完整的，缺的只有第 3 节那一条：

```coq
Theorem close408_stops_filing … : SRun d sfresh s -> obeys (k_lv d) Should -> SStep d s s' ->
  nth_error (s_log s) (s_done s) = Some (Refused st f) -> … -> KRun c cfresh k -> CloseKept k s' ->
  In (length (s_said s), r) (c_got k) -> ~ reads k /\ (forall k', KStep c k k' -> c_got k' = c_got k).
```

即：`Should` 级服务器答复那条拒绝时必然声明 close（HS315），**若**跨端保持成立，客户端自己归档的那条也带 close，于是它此后一条都不再归档（HS316）。整条链里唯一未证的前提就是 `CloseKept`。

## 6. HS343：服务器等级弥补不了漂移的客户端

HS328 的 NO 在**遵守 §9.6 SHOULD 的服务器**上同样成立：

```coq
Theorem dom_free_should_not_strict : exists c d k s ss,
  DomFree c d (k, s) ss /\ obeys (k_lv d) Should /\ ~ obeys (c_lv c) Should /\ ~ StrictAttrib k s /\ ~ CloseKept k s.
```

所以服务器等级**弥补不了一个漂移的客户端**：它逼出关闭声明（HS315），而声明本身到不了那个客户端的归档（第 3 节）。

这没有回答另一个问题：**客户端已经不漂移时，服务器 `Should` 能不能改变判定**，也就是 `DomKeep` 与 `DomShould` 之间有没有实质区别。本轮不作判定，它是 HS363–HS364。上一版报告里「服务器 Should 不是缺的那一环」这句话超出了见证能支持的范围，撤回。

## 7. HS344：SD-II 的响应侧实例败在同一个见证上

`SOResp.InstAttribRV` 同样以 `Framings` 为前提，失败在同一个状态上（`SOResp.lax_not_rv`）；而同一个服务器状态下，把 408 整条读完的客户端满足它（`SOResp.idle408_rv`）：

```coq
Theorem sd_rv_same_hole : exists m,
  ~ InstAttribRV km5 (sm4 m) l_lax /\ InstAttribRV k408 (sm4 m) l408 /\ InstAttribV km5 (sm4 m) l_lax.
```

**在这个共享见证上，失败的是客户端的读法，不是服务器的记录。**

两条线的适用域并不相同，这一点上一版说过头了：`SOResp.inst_attrib_rv` 的前提是 `STRun c d l (k, s)`、`Framings k s`、`reads k`——除了分帧条件，还要求带标签的运行和客户端仍在读。因此下面两条是**待验证事项**，本轮没有证明：

- HS 建立不起 `Framings` 的地方，`InstAttribRV` 是否必然失败；
- HS 把 `Framings` 换成更弱的条件之后，SD-II 的证明能否原样复用。

## 8. HS345：三个问题的回答

**形式化协议自身能保证什么。** 请求方向的 SD 1.0 无走私，前提只有 `HFConn.JRun`（`HSJoint.hs_conn_no`，继续保留）。响应方向：在修正域上，只要两个守卫成立、日志里没有 408 拒绝、`Idled` 不落在 HEAD 序号上，严格归属成立（`path_strict_seen`、`dom_keep_seen_strict`）——这是本轮把前提从「每条拒绝都是限额状态」放宽到「没有 408 拒绝」的结果。

**哪些保证不了。** 对客户端不作要求时，严格归属为 NO，服务器遵守 SHOULD 也不行（`dom_free_not_strict`、`dom_free_should_not_strict`）；同一条运行上跨端关闭保持也为 NO（`close_not_kept`）。`Framings` 在有 `Idled` 落在 HEAD 序号上时必然失败（HS-IV-O 的 HS317–HS319）。

**加哪些条件能恢复。** 按本轮已证的部分：客户端不漂移、两个守卫、没有 408 拒绝、`Idled` 不落在 HEAD 序号上，四者合起来足够（`dom_keep_seen_strict`）。其中「两个守卫能否从原始执行域推出」（HS359–HS360）、「没有 408 拒绝这一条能否由关闭保持替代」（HS350–HS352 ＋ HS346–HS349）都还开着。

当前最准确的判定表：

| 性质 | 判定 |
| --- | --- |
| `JRun` 上请求方向 SD 1.0 无走私 | **YES** |
| `DomFree` 上严格响应归属 | **NO** |
| `DomFree` ＋ 服务器 `Should` | **NO** |
| `DomKeep` 上严格响应归属 | OPEN |
| `DomShould` 上严格响应归属 | OPEN |
| `DomShould` 上全局 `BodyAgrees` | **NO** |
| `DomKeepSeen` ＋ 无 408 拒绝 ＋ `Idled` 条件 | **YES** |
| `DomFree ⟹ CloseKept`（含 `Should` 级服务器） | **NO** |
| `DomKeep`／`DomShould ⟹ CloseKept` | OPEN |
| 完整形式化 HTTP 协议安全性 | OPEN |

## 9. 本文没有做什么

- 没有判定 `DomKeep` 与 `DomShould`（第 5 节），也没有为此另加安全前提。
- 没有判定 `SeenRefusalStep` 的两个守卫能否从原始执行域推出（第 5 节第 (3) 类）。
- 没有证明 `CloseKept`，没有假设它，也没有用它去证任何无条件结论——它只出现在 `close408_stops_filing` 的前提里；它在不漂移的两档上是 OPEN，不是 NO。
- 没有判定服务器 `Should` 在客户端不漂移时是否起作用（第 6 节）。
- 没有证伪「豁免一个序号 ＋ 别的终止条件 ⟹ 严格归属」这个方向（第 4 节）。
- 没有重做 `HSIdle.MInvC` 的归纳。
- 没有研究最弱条件、统一不变量或独立条件的最少数量。
- 没有改动任何已有定义、陈述或冻结文本；本轮只新增一个文件。
- 没有在真实软件或真实环境里复现任何东西。

Rocq 改动：新增 `theories/HSFixed.v`（39 条），其余文件未改。HS 三十六个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 1057 -->共有 1057 条定理、引理与推论，无公理、无未完成证明。
