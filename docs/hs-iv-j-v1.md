# HS-IV-J：严格归属命题的固定与字节区间的解析侧对接（HS209 到 HS216）

HS-IV-I 把响应组的区间说到了字节，但那段字节与**客户端自己记下的响应**之间还隔着一层；而且按评审 O44c 的裁决，连接级响应一旦进入 HF，严格归属命题必须先被固定下来，不能被「允许例外」的版本顶掉。本轮做这两件事。

交叉评审后按 HS-F100–F102 做了三项整改，改动点在第 2、3、5 节。

三条结论：

1. **严格归属命题已经单独固定**：`HSParse.StrictAttrib` 要求客户端记在第 `i` 个请求名下的每条响应，都来自服务端对**第 `i` 条记录**的决定，并且该序号上客户端自己的请求列表里确有一项（HS210）；按 HS-F100，后者是「已登记」，不是「已写出」。
2. **区间与客户端的记录在同一个响应组上对接**：第 `i` 组的那段字节 `w` 正是服务端为记录 `i` 决定的响应序列 `ws` 的文本，而 `ws` 又与客户端在该请求名下记的响应**逐条**对应（HS211，三个层次里的前两个；第三个——客户端实际解析该区间产生这些记录——仍待证，HS-O48）。
3. **五个阶段分开成立**：决定、开始写、写完、字节到达两端账上、客户端记录与归属，对已完成的响应组五者同时成立，但这是五个不同的命题，没有任何一条说它们一般地重合（HS212）。

Rocq 改动：新增 `theories/HSParse.v`（7 条结果）。HS 二十四个文件<!-- hs-count: HSAnswer HSBridge HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSProto HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrip = 670 -->共有 670 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改，HF 与 SD-II 的定义一行未动；本轮没有新建执行模型，也没有新的评价体系，没有预取 HF 尚未落地的 HS-O44 定义。

## 1. 本轮任务与完成情况

| 编号 | 任务 | 完成情况 |
| --- | --- | --- |
| HS209 | 完成 HS-F97–F99 | 已完成，随 #675 合入 main |
| HS210 | 固定原始严格响应归属命题 | **本轮**：`StrictAttrib`、`conn_got_request`、`strict_attrib_iff`、`strict_attrib_head`、`strict_attrib_no_refusal` |
| HS211 | 响应组区间与客户端实际解析记录的对应 | **部分完成**：`resp_span_parsed` 接上前两个层次，实际解析对应待证（HS-O48） |
| HS212 | 区分响应的产生、写出、到达、解析与归属 | **本轮**：`resp_five_stages` |
| HS213 | 接入 HF 修改后的连接级响应记录 | **未开始**：HF 的 HS-O44 定义修改尚未落地，本轮不预设其形式 |
| HS214 | 重新判定修改后的 `Steady` 与数量界 | **未开始**：同上 |
| HS215 | 严格归属与允许连接级例外的归属分别判定 | **部分完成**：严格一侧**条件性**成立（两类运行，`hs_conn_strict`，见第 5 节），全域判定保持 OPEN；例外一侧等 HF |
| HS216 | 汇总对 SD 1.0 与 SD-II 候选性质的影响 | **本轮**：第 6 节，分析性结论，没有新证明 |

## 2. HS210：严格命题的固定

```coq
Definition StrictAttrib (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' ->
    exists q r, nth_error (c_sent k) i = Some q /\ RespDecided s i r /\ SentAs r r'.
```

`RespRead k i r'` 就是 `In (i, r') (c_got k)`：客户端把 `r'` 记在了自己的第 `i` 个请求名下。命题要求两件事同时成立：那个序号上客户端自己的请求列表里**有一项**，而且这条响应来自服务端对**同一序号**记录的决定。

### 两处不能多读（HS-F100）

定义保持原样，等价定理也保留，但措辞要收紧：

- `nth_error (c_sent k) i = Some q` 只说明客户端把该请求**登记**进了自己的列表。`HFClientConn.KStep` 的 `K_start` 与 `K_write` 是各自独立的构造子，所以这**不**等于「请求的字节已经发出去了」。
- `RespDecided s i r` 与 `SentAs r r'` 合起来，是在同序号的记录里**找出一条匹配的**响应；它**没有**证明那条记录是这个响应事件的唯一来源。
- 因此 HF 引入连接级响应之后，「序号相同」本身不再够用：必须另外检查响应的**来源**，才能说它属于对应的请求。

### 两半的强度不一样

请求那一半在任意可达运行上无条件成立：

```coq
Theorem conn_got_request c d k s i r : JRun c d jfresh (k, s) -> RespRead k i r ->
  exists q, nth_error (c_sent k) i = Some q.
```

证明只用 `HFClientConn.client_owner`——客户端只会把响应记在 `c_owner` 这个位置上，而 `HFClientConn.Owns` 的定义里就带着 `nth_error sent i = Some q`。所以客户端这一侧永远不会把响应挂到一个不存在的请求上。

于是在运行上，严格命题与 `HSAnswer.RespAttrib` 实际等价：

```coq
Theorem strict_attrib_iff c d k s : JRun c d jfresh (k, s) -> (StrictAttrib k s <-> RespAttrib k s).
```

**要说准**：本节没有证明出比 `RespAttrib` 更强的东西，它也不比上一小节列出的两点更强。固定是**定义层面**的：给这个命题一个自己的名字和自己的文件位置，使得将来 HF 引入连接级 408、HS 证出某个「允许例外」的归属命题时，不能用后者替换前者。等价性本身还告诉我们一件事：连接级响应如果真的破坏严格归属，破坏的一定是**「记录 `i` 决定了它」**这一半，而不是「序号 `i` 上有请求」那一半——因为后者只依赖客户端的记账方式，与服务端怎么产生响应无关。

现在站得住的两类运行：

```coq
Corollary strict_attrib_no_refusal c d k s : JRun c d jfresh (k, s) -> NoRefusal s -> StrictAttrib k s.
Corollary strict_attrib_head     c d k s : Steady c d (k, s) -> HeadKnown k s -> StrictAttrib k s.
```

其余运行上是否成立仍是 **HS-O42**，本轮没有推进。

## 3. HS211：区间与客户端记录的对接

```coq
Theorem resp_span_parsed c d k s i : Steady c d (k, s) -> HeadKnown k s -> reads k -> i < c_owner k ->
  exists a b w q ws, RespSpan k s i a b /\ b - a = length w /\
    firstn (b - a) (skipn a (c_all k)) = w /\ firstn (b - a) (skipn a (s_out s)) = w /\
    nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
    Forall2 SentAs ws (got_of i (c_got k)).
```

接法是让两条已有结论在**同一个 `ws`** 上相遇：`HSSpan.resp_span_fixed` 给出「`[a, b)` 上的字节是 `w`，而 `w` 是 `s_said s` 第 `i` 项 `ws` 的文本」；`HSAnswer.RespExact`（经 `resp_attrib_head`）给出「`s_said s` 第 `i` 项与客户端在该请求名下的记录 `got_of i (c_got k)` 逐条 `SentAs` 对应」。两处的 `ws` 都来自同一个 `nth_error`，所以是同一个。

**要说准**：这不是「客户端解析了 `[a, b)` 这段字节」。三个层次要分开记（HS-F102）：

| 层次 | 状态 |
| --- | --- |
| 响应组字节区间 ⇄ 服务端对该记录的决定 | **已证**（`HSSpan.resp_span_fixed`，本轮经 `resp_span_parsed` 并入同一结论） |
| 服务端决定 ⇄ 客户端记录逐条 `SentAs` 对应 | **已证**（`HSAnswer.RespExact`，经 `resp_attrib_head`） |
| 客户端**实际解析**该字节区间产生这些记录 | **待证**，HS-O48 |

- 结论里的桥是 `ws`，不是一个作用在区间上的解析函数。`Forall2 SentAs ws (got_of i (c_got k))` 说的是每条决定的响应与每条客户端记录之间的序列化对应，它来自 `Steady` 维持的记账不变量，**不是**对 `c_all` 上那段偏移重新跑一遍 `HFAssoc.Answers` 得到的。
- 因此「客户端对 `[a, b)` 的解析结果恰好等于 `got_of i (c_got k)`」仍未证明，留在 **HS-O48**。
- 前提没有放松：仍然要 `Steady`、`HeadKnown`、`reads k` 和 `i < c_owner k`，并且只对**已完成**的响应组成立。

相对 HS-IV-I，本轮多出来的是：字节级的 `w` 与记录级的 `got_of i (c_got k)` 第一次出现在同一条定理的结论里，中间不再隔着一次人工对照。

## 4. HS212：五个阶段

```coq
Theorem resp_five_stages c d k s i : Steady c d (k, s) -> HeadKnown k s -> reads k -> i < c_owner k ->
  HFMulti.Decided s i /\ HFMulti.Begun s i /\ HFMulti.Written s i /\
  (exists a b, RespSpan k s i a b) /\
  (exists ws, nth_error (s_said s) i = Some ws /\ Forall2 SentAs ws (got_of i (c_got k))) /\
  (exists r, RespRead k i r).
```

| 阶段 | 形式 | 含义 | 已知的分离 |
| --- | --- | --- | --- |
| 产生（决定） | `HFMulti.Decided s i` | 服务端为记录 `i` 定下了响应序列 | HS-IV-H 的 `done_can_pass_sent` 见证里，响应只被决定、字节留在 `s_left`，`s_out = []` |
| 开始写 | `HFMulti.Begun s i` | 写出进度已经进入该组 | 与「写完」不同：`Begun` 不含组尾 |
| 写完 | `HFMulti.Written s i` | 写出进度越过了整组 | **不**表示对端已读走 |
| 到达 | `exists a b, RespSpan k s i a b` | 该组字节同时出现在 `s_out` 与 `c_all` 的同一对偏移上 | `c_all` 是客户端**已收入**的流，不是已解析 |
| 解析与归属 | `Forall2 SentAs ws (got_of i …)`、`exists r, RespRead k i r` | 客户端在该请求名下记下了这些响应 | 桥是 `ws`，不是对区间的解析（第 3 节） |

五者在**已完成的响应组**上同时成立。本定理没有说它们一般地重合，也没有给出任何一对之间的蕴涵关系：表里「已知的分离」那一列就是反方向的证据。

## 5. HS215 的严格一侧

```coq
Theorem hs_conn_strict c d k s : JRun c d jfresh (k, s) ->
  ~ ChainSmuggling (conn_obs k s) 0 /\
  (NoRefusal s -> StrictAttrib k s) /\
  (Steady c d (k, s) -> HeadKnown k s -> StrictAttrib k s) /\
  (forall i r, RespRead k i r -> exists q, nth_error (c_sent k) i = Some q).
```

按 HS-F101，`HeadKnown` 只进第三项，不再放在整条定理的前提里：**请求方向无走私这一项仍然只依赖 `JRun`**，这个强度不能被汇总定理的写法稀释。

安全命题（第一项）与严格归属（第二、三项）并排放在一起，是为了让后续工作无法悄悄用归属的弱化版本替换安全结论。严格一侧现在是**条件性**结论——两类运行上成立，全域判定仍是 HS-O42。例外一侧的命题（A_exception）本轮**没有**写出：它需要 HF 的连接级记录形式，而 HF 的 HS-O44 修改还没落地。按评审裁决，它落地后要作为**第二个**命题与本节并列公布；若出现 A_strict = NO 而 A_exception = YES，那是一项协议语义发现，不能用来覆盖 A_strict 的否定结论。

## 6. HS216：对 SD 1.0 与 SD-II 候选性质的影响

- **SD 1.0**：无影响。本轮没有新增 hop 级载体，响应方向仍然没有 SD 1.0 意义下的字节载体（**HS-O45** 未动）。`SDCore`、`SDGeneric`、`SDGenericH1`、`SDTrans` 的冻结载体一行未改。
- **安全命题本身**：`~ ChainSmuggling (conn_obs k s) 0` 的前提与形式都没有变，本轮只是把它与严格归属并排陈述。
- **SD-II 候选性质（DCore v0.2 = `R1p_req ∧ R1p_resp ∧ R3keep ∧ R7p`）**：本轮的结果最多只是**响应方向那一项的输入材料**，不是对任何一项的判定。具体对应要等 SD-II 把 `R1p_resp` 的定义给定到可对接的形式，本轮没有读到那一层，因此不做映射断言（**HS-O49**）。按评审裁决记录一条约束：HF 若允许连接级响应，**不得**据此自动判定 SD-II 的任一项成立——那只是执行域里多了一类响应，不是候选性质被满足。

## 7. 本轮没有做的事

- 没有接入 HF 的连接级响应记录（HS213）、没有重判 `Steady` 与数量界（HS214）：都等 HF 的定义修改。
- 没有写出允许例外的归属命题（HS215 的另一半）。
- 没有为了让严格命题成立而收窄执行域，也没有为了恢复已有证明去改规范语义。
- 没有证明「同序号即同来源」：`StrictAttrib` 里的匹配不是唯一性（HS-F100）。
- 没有碰代理改写、多连接与 HTTP/2。

## 8. OPEN

- **HS-O40**（续）：组内单条响应的区间。
- **HS-O41a–c**：三种意义下 `Steady`／`NoRefusal`／`HeadKnown` 的必要性。
- **HS-O42**（续）：严格归属（= 运行上的 `RespAttrib`）是否会在某条可达的、非 `Steady` 的运行上失效。
- **HS-O43**：HEAD 被盲拒在连接层是否可达。
- **HS-O44a–c**（在 HF）：传输语义、空输入与不完整请求的区分、连接级错误响应是否占响应序号。
- **HS-O45**：响应方向是否也能建立 SD 1.0 意义下的字节载体。
- **HS-O46**：是否存在别的证明能去掉 `Steady`；HS-O44 落地后重判。
- **HS-O47**（续）：严格归属与允许连接级例外的归属分别判定——严格一侧本轮已固定，例外一侧待 HF。
- **HS-O48**（新）：客户端对区间 `[a, b)` 的**解析结果**是否恰好等于 `got_of i (c_got k)`；本轮的桥是 `ws`，不是作用在区间上的解析函数。第 3 节三层表里的第三层就是它。
- **HS-O49**（新）：本轮结果与 SD-II 候选性质 `R1p_resp` 的对接关系，待 SD-II 给出可对接的定义形式。

## 9. 复现

```
dune build theories/HSParse.vo
bash scripts/check-hs.sh
python3 scripts/check-readme-theorems.py
python3 scripts/entry-docs.py check-pr --base origin/main
```

## 10. RFC 条文

本轮没有引用规范条文：三条结论都是对 HF 与 HS 既有定理的读法与组合，连接级 408 的规范依据属于 HF 的 HS-O44 工作。**本会话没有独立抓取 RFC 原文**（网络白名单不含 RFC 条文站点）。
