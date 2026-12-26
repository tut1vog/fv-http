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
| `DomKeep`（客户端不漂移） | **OPEN**，缺口已收窄到两类记录 | 第 5 节 |
| `DomShould` | **OPEN**，缺的是跨端关闭保持 | 第 3、5 节 |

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

## 3. HS333–HS336：跨端的关闭保持不是定理

`HSClose.CloseKept`（服务器声明 close 的那条响应，与客户端在同一序号上归档的那条之间，close 字段保持）**不成立**：

```coq
Theorem close_not_kept : exists c d k s ss, DomFree c d (k, s) ss /\ ~ CloseKept k s /\ ~ StrictAttrib k s.
```

HS328 那条运行上，服务器写的第 0 组是一条带 close 的 408，而客户端在序号 0 上归档了一个 200——它读的是 408 正文里的那条响应。关闭策略帮不上忙：那条运行的日志里一条 `Refused` 都没有，策略空成立。

它也不能从归属定理借：精确形式的归属**反过来蕴涵**它，

```coq
Definition GotDecided (k : cconn) (s : sconn) : Prop := forall i r, In (i, r) (c_got k) -> nth_error (s_said s) i = Some [r].
Theorem got_decided_close_kept k s : GotDecided k s -> CloseKept k s.
```

所以拿它去证归属是循环的。**真正非循环的路线是响应层的一条引理**：同一段字节在两个不同请求方法下的两次解析，头部字段一致。现有的 `Response.resp_unique` 只对**同一个方法**成立，所以这条引理目前不存在；它与归属无关，属于响应层（HF），是 HS333–HS336 真正缺的东西。本轮把这件事定位清楚，没有假设它，也没有换个说法绕过去。

## 4. HS337–HS340：只豁免末尾记录的放宽，买不到东西

`HeadKnown`、`Framings`、`BodyAgrees` 都是逐序号陈述的，所以「豁免一个序号」立刻可写：

```coq
Definition HeadKnownBut (n : nat) (k : cconn) (s : sconn) : Prop := forall i a m q, i <> n -> … -> m = s_HEAD.
Theorem head_known_but_head n k s : HeadKnownBut n k s ->
  (forall q, nth_error (c_sent k) n = Some q -> req_method q <> s_HEAD) -> HeadKnown k s.
Corollary head_known_but_none n k s : HeadKnownBut n k s -> nth_error (c_sent k) n = None -> HeadKnown k s.
Theorem head_known_but_equiv n k s q : nth_error (c_sent k) n = Some q -> req_method q <> s_HEAD ->
  (HeadKnownBut n k s <-> HeadKnown k s).
```

也就是说：**豁免一个序号，只有当那个序号上正好压着一条 HEAD 时才真的放宽**，而那恰恰就是争议见证的形状（`but_not_enough`：HS319 的见证满足 `HeadKnownBut 0` 而不满足 `HeadKnown`）。所以沿着「复用现有归纳」这条路走，放宽的那一部分正好是要证的那一部分。要在这种运行上直接判定，剩下的只有把 `HSIdle` 的归纳本身逐序号重做——本轮没有做，也不假装做到了。

## 5. HS341–HS342：不漂移的客户端，判定与条件链

把第 2 节的两个守卫加进服务器步骤，就得到：

```coq
Definition DomKeepSeen … := LimitsOk (k_lim d) /\
  JPathG NoDriftStep (BothStep (BothStep RefusalStep CloseOn408) SeenRefusalStep) c d b ss.
Theorem dom_keep_seen_strict … : DomKeepSeen c d (k, s) ss ->
  (日志里没有 408 拒绝) -> (`Idled` 不落在 HEAD 序号上) -> Framings k s /\ StrictAttrib k s /\ ….
```

`dom_keep_seen_keep` 说它确实窄于 `DomKeep`，`dom_keep_seen_nonvacuous` 说它不空。**于是 `DomKeep` 上还能坏事的只剩两类记录：408 拒绝，以及 HEAD 序号上的连接自身记录。** 这两类都不能判定为安全，也没有反例，所以 `DomKeep` 与 `DomShould` 的判定仍是 **OPEN**。

条件链本身是完整的，缺的只有第 3 节那一条：

```coq
Theorem close408_stops_filing … : SRun d sfresh s -> obeys (k_lv d) Should -> SStep d s s' ->
  nth_error (s_log s) (s_done s) = Some (Refused st f) -> … -> KRun c cfresh k -> CloseKept k s' ->
  In (length (s_said s), r) (c_got k) -> ~ reads k /\ (forall k', KStep c k k' -> c_got k' = c_got k).
```

即：`Should` 级服务器答复那条拒绝时必然声明 close（HS315），**若**跨端保持成立，客户端自己归档的那条也带 close，于是它此后一条都不再归档（HS316）。整条链里唯一未证的前提就是 `CloseKept`。

## 6. HS343：服务器等级做了什么，没做什么

HS328 的 NO 在**遵守 §9.6 SHOULD 的服务器**上同样成立：

```coq
Theorem dom_free_should_not_strict : exists c d k s ss,
  DomFree c d (k, s) ss /\ obeys (k_lv d) Should /\ ~ obeys (c_lv c) Should /\ ~ StrictAttrib k s /\ ~ CloseKept k s.
```

所以缺的不是服务器等级。它的作用是**逼出关闭声明**（HS315），而声明本身到不了客户端的归档（第 3 节）。

## 7. HS344：SD-II 的响应侧实例是同一个洞

`SOResp.InstAttribRV` 用的前提与 HS 相同（`SOResp.inst_attrib_rv` 以 `Framings` 为前提），失败在同一个状态上（`SOResp.lax_not_rv`）；而同一个服务器状态下，把 408 整条读完的客户端满足它（`SOResp.idle408_rv`）：

```coq
Theorem sd_rv_same_hole : exists m,
  ~ InstAttribRV km5 (sm4 m) l_lax /\ InstAttribRV k408 (sm4 m) l408 /\ InstAttribV km5 (sm4 m) l_lax.
```

**失败的是客户端的读法，不是服务器的记录。** 两条线的适用域一致：HS 建立不起 `Framings` 的地方，SD-II 的 `InstAttribRV` 同样建立不起来；HS 若把 `Framings` 换成更弱的条件，SD-II 的实例可以照搬。

## 8. HS345：三个问题的回答

**形式化协议自身能保证什么。** 请求方向的 SD 1.0 无走私，前提只有 `HFConn.JRun`（`HSJoint.hs_conn_no`，继续保留）。响应方向：在修正域上，只要日志里没有 408 拒绝、`Idled` 不落在 HEAD 序号上，并且两个守卫成立，严格归属成立（`path_strict_seen`、`dom_keep_seen_strict`）——这是本轮把前提从「每条拒绝都是限额状态」放宽到「没有 408 拒绝」的结果。

**哪些保证不了。** 对客户端不作要求时，严格归属为 NO，服务器遵守 SHOULD 也不行（`dom_free_not_strict`、`dom_free_should_not_strict`）。跨端的关闭保持不成立（`close_not_kept`）。`Framings` 在有 `Idled` 落在 HEAD 序号上时必然失败（HS-IV-O 的 HS317–HS319），而豁免那个序号等于没放宽（第 4 节）。

**加哪些条件能恢复。** 按本轮的证明，恢复严格归属需要的是：(1) 客户端不漂移；(2) 日志里没有 408 拒绝，或者有一条响应层的头部一致引理把关闭保持接上；(3) `Idled` 不落在 HEAD 序号上；(4) 两个守卫（读侧仍开、确实有字节）。其中 (2) 的后半与 (4) 的第二支是**规范解释问题**，交 HF；(1)、(3) 是客户端与服务器行为的条件，身份分类见 HS-IV-O 第 7 节。

## 9. 本文没有做什么

- 没有判定 `DomKeep` 与 `DomShould`（第 5 节），也没有为此另加安全前提。
- 没有证明 `CloseKept`，没有假设它，也没有用它去证任何无条件结论——它只出现在 `close408_stops_filing` 的前提里。
- 没有重做 `HSIdle.MInvC` 的归纳。
- 没有研究最弱条件、统一不变量或独立条件的最少数量。
- 没有改动任何已有定义、陈述或冻结文本；本轮只新增一个文件。
- 没有在真实软件或真实环境里复现任何东西。

Rocq 改动：新增 `theories/HSFixed.v`（39 条），其余文件未改。HS 三十六个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 1057 -->共有 1057 条定理、引理与推论，无公理、无未完成证明。
