# HS-IV-I：响应组的字节区间（HS201 到 HS208）

HS-IV-H 把响应方向的区间命题带上了响应序号（HS-F96），但还没说那段偏移上的**字节**是什么。本轮把它说完，并把 `HFMulti.Steady` 的用途查清楚。

交叉评审后按 HS-F97–F99 做了三项整改，改动点在第 3、4 节。

三条结论：

1. **区间上两端的字节是同一串**：第 `i` 个已完成响应组在服务端写出流 `s_out` 与客户端已收入流 `c_all` 的同一对偏移 `[a, b)` 上，取出来的字节完全相同（HS205）。
2. **区间不会移动**：连接继续往后走——继续写、继续读、关掉写侧、关闭连接——那段区间仍是**同一对偏移**，而且组内字节不变（HS206）。
3. **现有 HF 定理离不开 `Steady`，但「消不掉」没有被证明**：它们全部经由 `steady_minv` 或 `steady_xinv`，二者都是对 `Steady` 本身的归纳，所以**照原样**用就必须带着这个前提；**这不等于不存在别的证明可以去掉它**，也不等于 `Steady` 对响应方向是必要的（HS207，按 HS-F98 收紧）。能做的是给出蕴涵它的条件，现在有三条。

Rocq 改动：新增 `theories/HSSpan.v`（10 条结果）。HS 二十三个文件<!-- hs-count: HSAnswer HSBridge HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSProto HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrip = 663 -->共有 663 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改，HF 与 SD-II 的定义一行未动；本轮没有新建执行模型，也没有新的评价体系。

## 1. 本轮任务与完成情况

| 编号 | 任务 | 完成情况 |
| --- | --- | --- |
| HS201 | 完成 HS-F92–F96 | 已完成，随 #671 合入 |
| HS202 | 可达运行上 `HeadKnown ⇔ Framings` | 已完成（`HSRefuse.head_known_iff`，随整改交付） |
| HS203 | 用已有见证澄清 `Steady`、`NoRefusal` 的逐执行必要性 | 已完成（`HSRefuse.resp_integrity_without_steady`，四档登记见 HS-IV-H 报告第 5 节） |
| HS204 | 与实际请求序号绑定的响应组字节区间 | 已完成（`HSAnswer.RespSpan` 带序号 `i`，随整改交付） |
| HS205 | 完整响应组的实际写出与消费区间一致性 | **本轮**：`SpanAt`、`span_at_bytes`、`resp_span_at`、`resp_span_agree` |
| HS206 | 用 `interval_kept` 检查后续步骤与关闭对已有区间的影响 | **本轮**：`grows_firstn`、`resp_span_fixed`、`resp_span_kept_agree` |
| HS207 | 独立审查 `Steady` 的具体用途，判断哪些结果可以去掉该前提 | **本轮**：审查见第 4 节；`jrun_steady_if`、`jrun_steady_reading` |
| HS208 | 汇总请求与响应的记录级、字节级结论 | **本轮**：`hs_conn_span` |

## 2. HS205：区间上两端的字节一致

`HFMulti.group_interval` 给的是两条等式：

```
c_all k  = v0 ++ w ++ t ++ c_in k      (* 客户端已收入的流 *)
s_out s  = v0 ++ w ++ t'               (* 服务端已写出的流 *)
```

同一个 `v0`、同一个 `w`。本轮把它抽象成一个只讲字节的谓词，再把结论读成按偏移取字节：

```coq
Definition SpanAt (x y : bytes) (a b : nat) : Prop :=
  exists v0 w t t', x = v0 ++ w ++ t /\ y = v0 ++ w ++ t' /\ a = length v0 /\ b = length v0 + length w.

Lemma span_at_bytes x y a b : SpanAt x y a b ->
  a <= b /\ firstn (b - a) (skipn a x) = firstn (b - a) (skipn a y).
```

于是对任何已完成的响应组（`Steady ∧ Framings ∧ reads k ∧ i < c_owner k`）：

```coq
Theorem resp_span_agree … : exists a b, RespSpan k s i a b /\ a <= b /\
  firstn (b - a) (skipn a (c_all k)) = firstn (b - a) (skipn a (s_out s)).
```

**要说准**：这说的是「第 `i` 组的那段字节在两边账上是同一串，位置也相同」。它**不**说组内每条响应各自占哪一段（HS-O40 的剩余部分），也**不**说客户端已经把这段解析成了响应——解析那一步是 `HFAssoc.Answers` 的事，本轮没有接。

## 3. HS206：后续步骤与关闭不移动区间

`HFMulti.interval_kept` 对中间的步骤不加任何条件，所以写、读、`W_shut`、`W_gone`、客户端关闭都包含在内。但它的结论里偏移是重新存在量化的，单看命题并不能断定「还是原来那一对偏移」。本轮把这一点补上：

- 前缀相同：`c_sent` 与 `s_said` 沿运行只增（`HFMulti.completed_kept`），而 `i` 小于它们在早先状态的长度，所以 `firstn i` 两边一样（`grows_firstn`）；于是两个 `GTexts` 讲的是同一对列表，`HFMulti.gtexts_unique` 给出 `v0` 相同。
- 组内字节相同：`s_said` 在 `i` 处的值不变（`HFMulti.grows_nth`），所以两次 `Wrote` 的是同一组响应，`HFMulti.wrote_unique` 给出 `w` 相同。

按 HS-F97 整改，证明内部那些事实现在**直接写进结论**：同一个块 `w` 出现在四个地方，而且那个序号上的请求与响应组记录没有变。

```coq
Theorem resp_span_fixed … : JRun c d (k, s) (k', s') ->
  exists a b w q ws,
    RespSpan k s i a b /\ SpanAt (c_all k') (s_out s') a b /\ HFMulti.Written s' i /\
    b - a = length w /\
    firstn (b - a) (skipn a (c_all k))  = w /\ firstn (b - a) (skipn a (s_out s))  = w /\
    firstn (b - a) (skipn a (c_all k')) = w /\ firstn (b - a) (skipn a (s_out s')) = w /\
    nth_error (c_sent k) i = Some q  /\ nth_error (c_sent k') i = Some q /\
    nth_error (s_said s) i = Some ws /\ nth_error (s_said s') i = Some ws.
```

即

```
c_all[a:b] = s_out[a:b] = c_all'[a:b] = s_out'[a:b]
```

`resp_span_kept_agree` 是同一组事实的推论形式。所以**一个已完成的响应组在连接余下的时间里保持它的位置与内容**，关闭也不改变它。

**要说准**：`HFMulti.Written s' i` 是 HF 的「已完整写出」，它说的是写出进度越过了这一组，不是说这些字节已被对端读走。客户端一侧这里用的是 `c_all`（已收入的流），不是「已解析成响应」。

## 4. HS207：`Steady` 到底被用在哪里（按 HS-F98、HS-F99 整改）

逐条查了 `theories/HFMulti.v` 里带 `Steady` 的每一条：

| 定理 | 怎么用 `Steady` |
| --- | --- |
| `steady_done` | 直接取出数量界 |
| `steady_minv` | **对 `Steady` 归纳**：`HFMulti.server_step`／`client_step` 的归纳假设就是每一步的数量界 |
| `steady_xinv` | 同上，另加 `steady_minv` |
| `conn_responses`、`conn_exchange`、`received_decided`、`received_written`、`received_recorded` | 经 `steady_minv` |
| `group_interval`、`owner_interval`、`final_interval`、`interval_kept` | 经 `steady_xinv`（＋`steady_minv`） |

**结论要收紧到位（HS-F98）**，五件事分开：

| 命题 | 判定 |
| --- | --- |
| 现有证明依赖 `Steady` | **已确认** |
| 现有定理可以不加修改直接去掉 `Steady` | **不可以** |
| 不存在别的证明能够去掉 `Steady` | **未证明** |
| `Steady` 是响应方向安全的必要条件 | **未证明** |
| 换一个归纳不变量能否得到更一般的结论 | **仍然开放** |

所以准确的说法是：**目前尚未找到消除 `Steady` 的证明**。HS-O44 的定义修改之后，`Steady` 本身可能需要重新定义（连接级响应若不再计入普通请求记录，旧数量界的含义也会变），届时这几行要重判。

HS 现在能给的是**蕴涵 `Steady` 的条件**，三条，都只以运行和状态为条件：

| 条件 | 定理 |
| --- | --- |
| 这次运行服务端没有拒绝过 | `HSAnswer.jrun_steady` |
| 每个相关状态都满足数量界 | `jrun_steady_if` |
| 每个相关状态服务端都还在读取 | `jrun_steady_reading`（由 HS194 的 `conn_done_reading` 得到） |

第三条是本轮新的实用判据：**只要服务端一直处在 `Reading`，`Steady` 就自动成立**——因为读取中的每条记录都消费了客户端的一整条请求。HS-IV-H 的反例正是在服务端停读之后才出现的。

**「每个相关状态」要说准（HS-F99）**。两条判据的前提都是

```coq
forall k s, JRun c d jfresh (k, s) -> JRun c d (k, s) b -> …
```

它量化的是**所有从初态可达、且还能继续到达目标状态 `b` 的中间状态**，比「某一条指定运行路径上的所有状态」范围更宽：同一个 `b` 可能由多条路径到达，这个前提要求它们经过的状态统统满足条件。这是本轮采用的形式，没有另建执行模型；要换成「沿某一条给定路径」的形式，得改成对派生本身的量化。

## 5. HS208：汇总

```coq
Theorem hs_conn_span c d k s i : JRun c d jfresh (k, s) -> HeadKnown k s -> Steady c d (k, s) ->
  reads k -> i < c_owner k ->
  ~ ChainSmuggling (conn_obs k s) 0 /\
  RespAttrib k s /\ RespExact k s /\
  (exists a b, RespSpan k s i a b /\ a <= b /\
     firstn (b - a) (skipn a (c_all k)) = firstn (b - a) (skipn a (s_out s))) /\
  (forall k' s', JRun c d (k, s) (k', s') ->
     exists a b w q ws, RespSpan k s i a b /\ SpanAt (c_all k') (s_out s') a b /\ HFMulti.Written s' i /\
       b - a = length w /\ … /\ nth_error (s_said s') i = Some ws).
```

一条运行上现在有四件事：请求方向无条件无走私；响应归属在记录级成立；第 `i` 组在字节级两端一致；这段区间在后续步骤中不动。

## 6. 本轮没有做的事

- 没有给组内单条响应建区间（HS-O40 的剩余部分）；
- 没有把字节区间接到客户端的**解析**一侧（`HFAssoc.Answers`），所以「客户端把这段读成了哪些响应」仍然只有记录级的 `RespExact`；
- 没有在字节区间上建立任何安全结论（例如响应方向的 SD 1.0 载体）；
- 没有改 HF，也没有对 HS-O44a–c 做任何判断——那三项在 HF 手上；
- 没有碰代理改写、多连接与 HTTP/2。

## 7. OPEN

- **HS-O40**（续）：组内单条响应的区间；字节区间与客户端解析一侧的对接。
- **HS-O41a–c**：三种意义下 `Steady`／`NoRefusal`／`HeadKnown` 的必要性。
- **HS-O42**：`RespAttrib` 是否会在某条可达的、非 `Steady` 的运行上失效。
- **HS-O43**：HEAD 被盲拒在连接层是否可达。
- **HS-O44a–c**（在 HF）：传输语义、空输入与不完整请求的区分、连接级错误响应是否占响应序号。
- **HS-O45**（新）：响应方向是否也能建立 SD 1.0 意义下的字节载体——本轮的区间是接出来了，但还没有被读成 hop。
- **HS-O46**（新）：是否存在别的证明（别的归纳不变量）能去掉 `Steady`；以及 HS-O44 修改之后 `Steady` 的新定义下这几条要重判（HS-F98）。
- **HS-O47**（新）：严格归属命题与允许连接级超时例外的归属命题要**分别**证明、分别公布，不能因为后者成立就覆盖前者的否定结论（评审 O44c 的要求，待 HF 的定义修改落地后执行）。

## 8. 复现

```
dune build theories/HSSpan.vo
bash scripts/check-hs.sh
python3 scripts/check-readme-theorems.py
python3 scripts/entry-docs.py check-pr --base origin/main
```

## 9. RFC 条文

本轮没有新引用规范条文：三条结论都是对 HF 既有定理的读法与组合。涉及条文含义处沿用 HF 文件里的注释与定义，**本会话没有独立抓取 RFC 原文**（网络白名单不含 RFC 条文站点）。
