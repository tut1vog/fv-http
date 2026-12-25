# HS-IV-K：客户端对响应组字节的解析（HS217 到 HS224）

HS-IV-J 把响应组的字节区间与客户端记录接在了同一条定理里，但桥是服务端那一项响应序列 `ws`，不是对区间的解析，HS-O48 因此留着。本轮按协调者指出的路线——`HFDuplex.wrote_all`——把解析一侧做到现有 HF 结果允许的尽头，并说清剩下的是什么。

三条结论：

1. **区间的字节解析回该响应组本身**：`RespSpan` 里本来就带着 `Wrote … false h`，经 `wrote_all` 即得：按 HF 的客户端读取语义，这段字节（后面接任何东西）解析成的记录恰好是 `map (pair i) ws`，而且**消费恰好到区间末尾**（HS219、HS221）。
2. **存在一条运行把这组响应原样记下来**：站在该区间起点、还等着这个请求的客户端，有一条后继运行使 `c_got` 正好多出这组响应——是 `ws` 本身，不是它的 `SentAs` 副本（HS220，经 `HFClientConn.answers_run`）。
3. **解析一侧是确定的，缺口不在解析**：同一串字节针对同一请求的任意两次完整解析，读出的响应逐条 `rsp_sim`，并停在同一字节（HS223，经 `HFAssoc.answers_exchange` ＋ `Response.exchange_unique`）。所以 HS-O48 剩下的不是解析歧义，而是**反方向**的一条引理：把一条运行自身的 `K_interim`／`K_final` 步骤读成一条 `Answers` 派生。现有的只有 `Answers → 运行`。

Rocq 改动：新增 `theories/HSRead.v`（14 条结果）。HS 二十五个文件<!-- hs-count: HSAnswer HSBridge HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrip = 684 -->共有 684 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改，HF 与 SD-II 的定义一行未动；没有新建执行模型，也没有预取 HF 尚未落地的 HS-O44 定义。

## 1. 本轮任务与完成情况

| 编号 | 任务 | 完成情况 |
| --- | --- | --- |
| HS217 | 完成 HS-F100–F102 | 已完成，随 #678 合入 |
| HS218 | 从 `RespSpan` 提取显式的 `Wrote` 见证 | **本轮**：`resp_span_wrote` |
| HS219 | 用 `wrote_all` 建立区间的完整解析关系 | **本轮**：`span_answers`、`resp_span_answers` |
| HS220 | 解析结果与 `got_of` 的对应 | **本轮**：`span_records`、`span_got_exact`（存在性形式，见第 4 节的「要说准」） |
| HS221 | 实际消费的起止偏移是否一致 | **本轮**：`span_consumed`（可以证），并由 `answers_one` 给出「停在同一字节」 |
| HS222 | 覆盖组内临时响应与最终响应 | **本轮**：定理对任意 `ws` 成立；`span_group_interim` 给出两条一组（100 Continue ＋ 最终响应）的具体见证 |
| HS223 | 解析结果相等与 `SentAs` 对应之间的差距 | **本轮**：`answers_one`、`span_read_back`、`sent_as_not_eq` |
| HS224 | HS-O48 的明确判定及剩余条件 | **本轮**：`hs_span_read` ＋ 第 7 节 |

## 2. HS218：区间里本来就有 `Wrote`

```coq
Theorem resp_span_wrote k s i a b : RespSpan k s i a b ->
  exists w q ws h, nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ b - a = length w /\
    firstn (b - a) (skipn a (c_all k)) = w /\ firstn (b - a) (skipn a (s_out s)) = w.
```

要点是 `d = false`：`RespSpan` 只谈**已完成**的响应组，所以 `Wrote` 的「还没写完」标记是假的，`wrote_all` 的那条前提（`d = true -> z = [] /\ e = EFin`）就自动满足，后续字节 `z` 可以是任意的。

## 3. HS219 与 HS221：解析成什么、消费到哪里

```coq
Theorem span_answers ro e kk q ws w h z : Wrote (req_method q) (offers_upgrade q) ws w false h ->
  Answers ro e kk [q] (w ++ z) (map (pair kk) ws) ([], after z h).
```

`Answers ro e kk [q] x l n` 是 HF 的客户端读取关系：针对序号 `kk` 起的请求表 `[q]`，把字节 `x` 读成记录 `l`，并停在 `n`。结论里的 `([], after z h)` 说明两件事：请求表读空了（这一组读完），而且剩下的是 `z`——**消费恰好是 `w`**，一个字节不多。

偏移形式写在 `span_consumed` 里：若客户端已收入的流是 `u ++ w ++ z`、未读部分是 `w ++ z`，则后继状态的读取位置是 `length u + length w`，而 `[length u, length u + length w)` 上的字节正是 `w`。

`answers_one`（第 6 节）补上另一半：同一串字节的**任何**一次完整解析都停在同一字节。所以「起止偏移一致」在这个意义上是可证的。

## 4. HS220：有一条运行把这组响应原样记下来

```coq
Corollary span_got_exact c k q ws w h z : KRun c cfresh k -> reads k -> c_wait k = [q] -> c_in k = w ++ z ->
  Wrote (req_method q) (offers_upgrade q) ws w false h -> got_of (c_owner k) (c_got k) = [] ->
  exists k', KRun c k k' /\ got_of (c_owner k) (c_got k') = ws /\ c_sent k' = c_sent k.
```

走的是 `HFClientConn.answers_run`：一条 `Answers` 派生可以照着走成真实的 `KStep` 序列，记录正好增加 `map (pair (c_owner k)) ws`。配合 `got_of` 对追加的分配律即得上式。

**要说准**：

- 这是**存在性**结论：存在一条后继运行把这组响应原样记下来。它**不**是说任意一条运行都这样记。
- 前提里的状态是**站在区间起点**的状态：`c_wait k = [q]`、`c_in k = w ++ z`。`RespSpan` 自己描述的状态已经读过这一组了（`c_all k = v0 ++ w ++ t ++ c_in k`，`c_in` 在该组之后），所以两者是连接上**不同时刻**的状态，本轮没有把它们接成一条。
- `got_of (c_owner k) (c_got k) = []` 是必要的：若该组的临时响应已被读掉一部分，记录就不是整组。

## 5. HS222：组内的临时响应

`Wrote` 由 `W_interim` 递归构造，所以 `ws` 可以不止一条，上面所有定理都是对**整组**讲的。具体见证取自 HF 自己的例子：

```coq
Theorem span_group_interim ro e kk z :
  Answers ro e kk [HFExpectEx.q_e] ((HFExpectEx.t100 ++ ok3) ++ z)
    [(kk, HFExpectEx.r100); (kk, ok3_r)] ([], after z CKeep).
```

一条 100 Continue 加一条最终响应，两条都按原顺序出现在记录里。

## 6. HS223：解析是确定的，差距在别处

```coq
Theorem answers_one ro e kk q x l1 n1 l2 n2 :
  Answers ro e kk [q] x l1 ([], n1) -> Answers ro e kk [q] x l2 ([], n2) ->
  Forall2 rsp_sim (map snd l1) (map snd l2) /\ exists x' c1 c2, … (* 同一个 x'：停在同一字节 *)
```

经 `HFAssoc.answers_exchange` 转成 `Response.Exchange`，再用 `Response.exchange_unique`（同一串字节、同一方法、同一 eof 下两次读取逐条 `rsp_sim` 且 rest 相同）。于是：

```coq
Theorem span_read_back … : Wrote … ws w false h -> Answers ro e kk [q] (w ++ z) l ([], n) -> Forall2 rsp_sim ws (map snd l) /\ …
```

**差距在哪里**：运行自己的记录与服务端的决定之间，HF 维持的不变量只给到 `SentAs`（`HSAnswer.RespExact`），而 `SentAs` 严格弱于相等——客户端可以只拿到内容的开头（连接被切断，或请求是 HEAD）：

```coq
Theorem sent_as_not_eq : exists r r', SentAs r r' /\ r <> r'.
```

所以「任意运行上的实际记录 = 解析结果」不能由本轮的解析结论直接推出。

## 7. HS224：HS-O48 的判定

| 子问题 | 判定 | 依据 |
| --- | --- | --- |
| HS-O48a-1：区间的字节能否按 HF 客户端语义完整解析成该响应组 | **YES** | `span_answers`（经 `HFDuplex.wrote_all`） |
| HS-O48a-2：解析是否恰好消费该区间、起止偏移是否一致 | **YES** | `span_answers` 的 `([], after z h)`、`span_consumed`、`answers_one` |
| HS-O48a-3：是否存在一条运行把该组原样记下来 | **YES** | `span_got_exact`（经 `HFClientConn.answers_run`） |
| HS-O48a-4：同一串字节的两次解析是否一致 | **YES**（逐条 `rsp_sim`，停在同一字节） | `answers_one`、`span_read_back` |
| HS-O48b：**任意**运行上客户端对该区间的实际记录是否等于解析结果 | **OPEN** | 缺一条反方向引理：把运行自身的 `K_interim`／`K_final` 步骤读成一条 `Answers` 派生；并且 `RespExact` 只给 `SentAs`，而 `SentAs` 严格弱于相等（`sent_as_not_eq`） |

剩余条件写明白：要关掉 HS-O48b，需要（其一即可）

1. 一条 **运行 → `Answers`** 引理：对已完成的响应组，客户端在该组上的读取步骤序列构成一条 `Answers` 派生（**HS-O50**，新）；或
2. 把 `RespExact` 的 `SentAs` 在该组上加强为相等——这需要排除内容被截断的情形（连接切断、HEAD），即给 `SentAs` 加上足以反推相等的边条件。

汇总定理 `hs_span_read` 把本轮四项 YES 与仍然只有 `SentAs` 的那一项并排放在一条结论里，便于下一轮直接引用而不混淆强度。

## 8. 本轮没有做的事

- 没有证明 HS-O48b；也没有为了得到 YES 去收窄执行域或改 `SentAs` 的定义。
- 没有把 `RespSpan` 的状态与「站在区间起点」的状态接成一条运行（第 4 节第二条「要说准」）。
- 没有碰 HF 的 HS-O44 连接级记录（HS213、HS214、例外一侧的归属命题仍等 HF）。
- 没有碰代理改写、多连接与 HTTP/2。

## 9. OPEN

- **HS-O40**（续）：组内单条响应的区间。
- **HS-O41a–c**：三种意义下 `Steady`／`NoRefusal`／`HeadKnown` 的必要性。
- **HS-O42**（续）：严格归属是否会在某条可达的、非 `Steady` 的运行上失效。
- **HS-O43**：HEAD 被盲拒在连接层是否可达。
- **HS-O44a–c**（在 HF）：传输语义、空输入与不完整请求的区分、连接级错误响应是否占响应序号。
- **HS-O45**：响应方向是否也能建立 SD 1.0 意义下的字节载体。
- **HS-O46**：是否存在别的证明能去掉 `Steady`。
- **HS-O47**（续）：严格归属与允许连接级例外的归属分别判定（例外一侧待 HF）。
- **HS-O48**：按第 7 节拆为 **HS-O48a（四项，已证）** 与 **HS-O48b（任意运行上的实际记录，仍 OPEN）**。
- **HS-O49**：与 SD-II 候选性质 `R1p_resp` 的对接，待 SD-II 给出可对接的定义形式。
- **HS-O50**（新）：运行 → `Answers` 方向的引理，即把客户端自身的读取步骤读成一条解析派生。这是 HS-O48b 目前唯一已知的缺口。

## 10. 复现

```
dune build theories/HSRead.vo
bash scripts/check-hs.sh
python3 scripts/check-readme-theorems.py
python3 scripts/entry-docs.py check-pr --base origin/main
```

## 11. RFC 条文

本轮没有引用规范条文：结论都是对 HF 既有定理（`wrote_all`、`answers_run`、`answers_exchange`、`exchange_unique`）的组合。**本会话没有独立抓取 RFC 原文**（网络白名单不含 RFC 条文站点）。
