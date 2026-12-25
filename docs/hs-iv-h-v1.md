# HS-IV-H：拒绝路径（HS191 到 HS200）

本轮回答的是 HS-IV-G 留下的那条路径：**服务端拒绝一个请求时，记录是什么、从哪些字节来、消费掉哪些字节，以及这对 `HFMulti.Steady` 与 `HFMulti.Framings` 两个前提意味着什么。**

交叉评审后按 HS-F92–F96 做了五项整改，改动点集中在第 3、4、5、7、10 节。

结论先说三条：

1. **`Framings` 可能失效的范围被精确定位了**：在可达运行上，它与「HEAD 没有被盲拒」是**同一个条件**（`HeadKnown ⟺ Framings`，HS196＋HS-F93）。这不是「`Framings` 不需要额外前提」——那个笼统说法已撤回。
2. **`Steady` 要求的数量界不是 `JRun` 的事实**：给出了可达运行的见证（HS195）。日志长度界则成立到 `+1`（HS194），且这一条界是紧的。
3. 因此**任意 `JRun` 上的响应归属完整性，目前卡在 `Steady` 而不是 `Framings`**。要分清两件事：`Steady` 的普遍成立性已判为 **NO**；**响应归属完整性的普遍成立性仍然 OPEN**，本轮既没有证成立也没有证不成立（HS-F92）。缺口交还 HF 审查，但**本轮不认定「就是 `W_end` 少了一条规范义务」**（第 5 节）。

Rocq 改动：新增 `theories/HSRefuse.v`（26 条结果），并按 HS-F96 改写 `HSAnswer.RespSpan` 使其带上响应序号。HS 二十二个文件<!-- hs-count: HSAnswer HSBridge HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSProto HSRecv HSRefuse HSRel HSResp HSSend HSSpec HSTrip = 653 -->共有 653 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改，HF 与 SD-II 的定义一行未动；本轮没有新建执行模型，也没有新的评价体系。

## 0. 四个问题

| 问题 | 本轮的答案 |
| --- | --- |
| 拒绝记录的状态码从哪来？ | 要么是语法允许的拒绝（`HFServerRead.Refusal`），要么是输入已结束、里面没有请求（`SS_incomplete`），后者只能是 400 或 408（HS192） |
| 它是在哪些字节上判定的？ | 在当时已到达字节的一个**前缀**上，不是整条消息（HS192） |
| 它消费掉哪些字节？ | 要么整条消息（`Q_pass`，连接继续），要么一个字节都不消费，而那时它是最后一条记录、读取已停止（HS192） |
| 它与客户端第 i 条请求对得上吗？ | 记录里的方法就是那条请求的方法，否则它既不是 HEAD 也不是 CONNECT（HS193） |

## 1. 结果

| 编号 | 名字 | 内容 | 依据 |
| --- | --- | --- | --- |
| HS192 | `refused_source` | 状态码的两个来源，各自的条件 | `HFServerRead.ServerSays` |
| HS192 | `refused_prefix` | 判定发生在已到达字节的前缀上 | `HFSeq.RefusedAt` |
| HS192 | `refused_span` | 消费范围二选一：整条消息，或什么都不消费＋就此停读 | `HFSeq.Sequence` |
| HS192 | `refused_record_free` | `Sequence` 不约束记录里的方法字节：换成任何字节，序列照样成立 | `HFSeq.Sequence` |
| HS193 | `conn_refused_text` | 第 i 条拒绝是在客户端第 i 条请求开始处的字节上做的 | `HFServerConn.log_refused_at`、`HFMulti.texts_nth` |
| HS193 | `conn_refused_method` | 记录的方法 = 那条请求的方法，或既非 HEAD 亦非 CONNECT | `HFDuplex.refused_method` |
| HS194 | `reading_count` | 还在读取的序列，记录条数不超过客户端请求条数 | `HFSeq.reading_uncons` |
| HS194 | `conn_log_reading` | 运行中若服务端仍在读取，`length (s_log) ≤ length (c_sent)` | 上条＋`HFConn.conn_ends` |
| HS194 | `conn_log_bound` | 一般情形：`length (s_log) ≤ length (c_sent) + 1` | 上条＋`HFSeq.sequence_split` |
| HS195 | `conn_done_log`、`conn_done_bound`、`conn_done_reading` | `s_done ≤ length (s_log)`；故 `s_done ≤ length (c_sent) + 1`，读取中时为 `≤ length (c_sent)` | `HFServerConn.said_done`、`replies_length` |
| HS195 | `ref_run`、`done_can_pass_sent` | **见证**：可达运行里 `s_done = 1`、`c_sent = []`，故 `¬ Steady`；同时 `s_out = []`、`s_left ≠ []`，即只是**决定**了响应，字节还没出去（HS-F95） | `W_end`、`SS_incomplete`、`W_answer` |
| HS195 | `log_can_pass_sent` | 故 HS194 的 `+1` 是紧的 | 上条 |
| HS196 | `HeadKnown`、`conn_framings` | `JRun ∧ HeadKnown ⇒ Framings` | HS193 |
| HS196 | `conn_framings_no_head` | 没有 HEAD 请求时，`Framings` 由 `JRun` 单独推出 | 上条 |
| HS-F93 | `framings_head_known`、`head_known_iff` | 反方向无需任何前提，故在可达运行上 `HeadKnown ⟺ Framings` | 布尔相等 |
| HS-F94 | `resp_integrity_without_steady` | 同一条见证上 `RespAttrib ∧ RespExact ∧ ¬Steady ∧ ¬NoRefusal`（两个量化范围都为空） | `ref_run` |
| HS198 | `conn_log_extra` | 超出客户端请求的那条记录：一定是拒绝、一定是最后一条、一定在下标 `length (c_sent)`、且读取已停止 | HS194、`HFConn.conn_requests` |
| HS198 | `conn_done_cases` | 数量界的两种情形，中间没有留口子 | 上条 |
| HS197 | `HSAnswer.RespSpan`（改写）、`resp_group_span_head` | 响应组字节区间**带上响应序号 i**，并保留 `group_interval` 的全部对应关系；前提里的 `Framings` 换成 `HeadKnown`（HS-F96） | `HFMulti.group_interval` |
| HS199 | `resp_attrib_head`、`resp_stages_head` | 响应归属与四阶段，前提里的 `Framings` 换成 `HeadKnown` | `HSAnswer.resp_attrib_steady`、`resp_stages` |
| HS200 | `hs_conn_answer` | 一条运行上两个方向并排 | 以上各条 |

核心形式：

```coq
Theorem hs_conn_answer c d k s : JRun c d jfresh (k, s) -> HeadKnown k s ->
  ~ ChainSmuggling (conn_obs k s) 0 /\ Framings k s /\
  length (s_log s) <= S (length (c_sent k)) /\ s_done s <= S (length (c_sent k)) /\
  (NoRefusal s -> RespAttrib k s /\ RespExact k s) /\
  (Steady c d (k, s) -> RespAttrib k s /\ RespExact k s).
```

## 2. HS192：拒绝记录是什么

HF 的拒绝语义分三层，本轮把三层各自说清楚，没有改动任何一层：

- **状态码是否允许**：`HFServerRead.Refusal lim lv x st` 要求 `Allowed x (OReject st)`；限制类状态（413、414、431）要求 `Stopped lim st x`，即在某个字节处确实触到了服务端自己的限制，而且在那之前还没出现要 400 的错误；408 要求当时确实还可以等（`MayWait`）；在 Should 以上，请求行前那个可忽略的空行不能成为拒绝的理由。
- **输入已结束**：`SS_incomplete` 允许在连接结束、输入里没有完整请求时答一个状态码，但只能是 400 或 408，而且输入若本来就只配 400，就必须是 400。
- **记录在哪做的**：`HFSeq.RefusedAt lim lv x st` 把前两层包在一个前缀上——`x = u ++ y` 且服务端在 `u` 上就说了 `SRefuse (Some st)`。所以**判定点可以早于消息结束**，这是 `refused_prefix` 说的事。

消费范围（`refused_span`）是三个构造子的直接读数：

| 构造子 | 消费 | 之后 |
| --- | --- | --- |
| `Q_pass` | 整条消息（`PassedBy`：头部与消息体都读完，且对这一跳而言连接持续） | 继续读下一条 |
| `Q_passing` | 无 | 转入 `Passing`（排空中），该记录是最后一条 |
| `Q_stop` | 无 | 转入 `Halted`，该记录是最后一条 |

`refused_record_free` 则指出：`Sequence` 对记录里那段方法字节**没有任何约束**。约束它的是上一层的 `HFServerConn.MayRefuse`，经由 `HFDuplex.AnswersFor`：请求行若读得出来，记录的方法必须是它；读不出来，记录的方法至少不能是 HEAD 或 CONNECT。

## 3. HS193 与 HS196：`Framings` 的规范依据与它唯一的缺口

`Framings k s` 要求的是：拒绝记录里的方法与客户端那条请求的方法，在「是不是 HEAD」这一点上一致。为什么只看 HEAD——因为 HEAD 的响应不得带内容，框定错了，客户端会把内容当成下一条响应的开头。

把 `HFServerConn.log_refused_at`（第 i 条拒绝是在「前 i 条记录结束处」的字节上做的）与 `HFMulti.texts_nth`（客户端字节流在第 i 条请求处的切分）接起来，`HFDuplex.refused_method` 就能用，于是：

```coq
Theorem conn_refused_method … : a = req_method q \/ (a <> s_HEAD /\ a <> s_CONNECT).
```

由此 `Framings` 只剩一种失效方式：**客户端那条请求是 HEAD，而服务端在读出请求行之前就拒绝了**（于是记录的方法不是 HEAD）。把这一种单独命名就有

```coq
Definition HeadKnown (k : cconn) (s : sconn) : Prop :=
  forall i st a q, nth_error (s_log s) i = Some (Refused st a) -> nth_error (c_sent k) i = Some q ->
    req_method q = s_HEAD -> a = s_HEAD.
Theorem conn_framings c d k s : JRun c d jfresh (k, s) -> HeadKnown k s -> Framings k s.
```

反方向不需要任何前提：`Framings` 在该位置要求两边对「是不是 HEAD」判断一致，若客户端那条是 HEAD，布尔相等直接给出记录里的方法也是 HEAD（`framings_head_known`）。所以在可达运行上

```coq
Theorem head_known_iff c d k s : JRun c d jfresh (k, s) -> (HeadKnown k s <-> Framings k s).
```

**要说准（HS-F93 整改）**：本轮并没有把 `Framings` 这个前提消掉，`HeadKnown` 仍是一个附加条件——两者在可达运行上是同一个条件。本轮的贡献是**精确识别了 `Framings` 可能失效的范围**：只有「HEAD 被盲拒」这一种。

`HFMultiEx.blind_head` 正是这个缺口在具体字节上的样子：一个 414 带 38 字节内容，客户端按 HEAD 读会把那 38 字节留在流里，按 GET 读则正好读完。**要说准**：这是 `Framings` 失效的条件，不是本轮构造出的可达运行；那条运行没有构造（HS-O43）。

## 4. HS194 与 HS195：两个计数界，分别判定

两个量不同，结论也不同（这是 HS-IV-G 里 HS-F88 要求分开登记的那两条）：

| 界 | 判定 | 依据 |
| --- | --- | --- |
| 日志长度界 `length (s_log s) ≤ length (c_sent k)` | **不成立**，但只差一条：`≤ length (c_sent k) + 1` 成立，且界是紧的 | `conn_log_bound`、`log_can_pass_sent` |
| 响应决定数量界 `s_done s ≤ length (c_sent k)`（`Steady` 要的那条） | **不成立**：可达运行里就能超出 | `done_can_pass_sent` |

证明的骨架很短：在**还在读取**的序列里，每条记录都消费了一整条消息（`reading_uncons`：要么 `Req`，要么 `PassedBy`），而在客户端的字节上，每条这样的消息都正好是它的一条请求（`req_one_cut`、`passed_end`），所以读取中的记录条数不超过请求条数（`reading_count`）。一般情形下，第 i 条记录之前的那一段序列总是读取中的（`HFSeq.sequence_split`），所以除最后一条外都受这个界管——于是 `+1`。

见证（`ref_run`、`done_can_pass_sent`）是这样一条运行：客户端什么都没发；服务端认为输入已结束（`W_end`），在**零字节**上按 `SS_incomplete` 记下一条 `Refused 400`，再**决定**这条 400 的响应（`W_answer`）。于是 `s_done = 1 > 0 = length (c_sent k)`，`HFMulti.steady_done` 直接给出 `¬ Steady`。

**要说准（HS-F95 整改）**：这条见证里服务端只是**决定**了一组响应——`s_done` 与 `s_said` 增长了，字节放在 `s_left` 里，而输出流 `s_out` 仍然是空的。所以被突破的是「已决定响应组数」这个计数，不是「已写出字节」。`done_can_pass_sent` 现在把 `s_out s = []` 与 `s_left s <> []` 一并给出。

`conn_log_extra` 把偏差限死：**超出客户端请求的那条记录一定是拒绝、一定是最后一条、一定在下标 `length (c_sent k)` 上，而且那时服务端已经不在读取了。** `conn_done_cases` 把数量界的两种情形并排列出，中间没有留口子。

## 5. 这个见证说明了什么、没说明什么

**说明了**：`Steady` 是对运行的限制，不是 `JRun` 的推论。任何以 `Steady` 为前提的响应方向结论，都不能靠「反正运行总是 Steady 的」来卸掉前提。

**没说明**：它不是走私见证。见证里客户端一条请求都没发，所以没有任何一条自己的响应被错配；`RespAttrib` 与 `RespExact` 在那条运行上都成立，只不过两个量化范围都是空的（`resp_integrity_without_steady`）。

**关于必要性（HS-F94 整改）**：正因为上面那条，必要性要分四档登记，不能一律写成 OPEN。

| 必要性问题 | 状态 |
| --- | --- |
| 全域逐执行的必要性（存在一条运行同时满足归属、`¬Steady`、`¬NoRefusal`） | **已否定**：`resp_integrity_without_steady`。但结论依赖空真的量化范围 |
| 客户端确实读到过响应时的必要性 | OPEN（HS-O41a） |
| 存在完整交换时的必要性 | OPEN（HS-O41b） |
| 要让所有被允许的执行都安全，所需的统一条件 | OPEN（HS-O41c） |

**卡点在哪，以及本轮不下的判断**：`HFServerConn.W_end` 只要求 `s_end s = EOpen` 与新值不是 `EOpen`，`HFConn` 的服务端一侧只额外要求 `Begins (s_all s') (c_out k)`，而 `W_end` 不动 `s_all`。所以模型允许服务端在客户端仍在发送时单方面认定输入已结束。**但本轮不认定「这就是 `W_end` 少了一条规范义务」**，理由有三（交叉评审的裁决）：

1. RFC 9112 §9.5 明确允许客户端、服务端或代理随时关闭连接，还专门讨论了客户端刚开始发下一条请求、服务端恰好关闭空闲连接的情形。所以**不能普遍要求服务端结束连接前客户端必须已停止发送**。
2. RFC 9293 §3.6.1 规定 TCP 两个方向可独立关闭，正常关闭会可靠交付已缓冲的数据。所以**若 `EFin` 表示正常收到对端发送方向的结束信号**，它确实需要与对端的发送历史建立传输语义上的联系——但这条要求不能推广到异常中止、超时与主动关闭。
3. 更值得先审的是「零字节是否构成不完整请求」：`HFServerRead.NoRequest x := ~ exists q r c, Req strict x q r c`（不存在完整请求）并不蕴涵「存在一条已开始但未完成的请求」。即使修正 `W_end`，客户端也完全可能正常建连、什么都不发、然后关闭发送方向。所以**只同步 FIN 与发送状态，未必能消除这个数量界反例**。

因此 HS-O44 拆成三项交还 HF 审查（见第 10 节），**HF 不应以「恢复 `Steady`」为整改目标**：它应独立依据规范决定哪些行为合法，改完之后即使仍推不出 `Steady`，也可能是正确的。

需要强调一句：**模型中某种行为可达，并不自动说明 RFC 允许该行为**；反过来，模型里一条行为可达也不自动说明模型少了约束——究竟是 HF 的建模缺口，还是现有安全证明采用了过强的条件，正是交还 HF 的那三项要判的。

## 6. HS197 与 HS199：响应方向，前提换掉之后

既然 `Framings` 能从运行里来，HS-IV-G 的三条结论的前提就可以换：

| 结论 | 原前提 | 现前提 |
| --- | --- | --- |
| 响应归属（`RespAttrib`、`RespExact`） | `Steady ∧ Framings` | `Steady ∧ HeadKnown` |
| 四个阶段（已决定／已开始／已完整写出／已读取） | `Steady ∧ Framings ∧ reads ∧ i < c_owner` | `Steady ∧ HeadKnown ∧ reads ∧ i < c_owner` |
| 响应组字节区间（现在带响应序号 i） | 同上 | 同上 |

`HeadKnown` 只讲拒绝记录，而且只讲 HEAD 这一点，比 `Framings` 更接近规范里的实际义务。没有拒绝的运行仍然可以完全不要这两个前提（`HSAnswer.jrun_attrib`）。

## 7. HS200：二值结论现在的样子

| 问题 | 结论 |
| --- | --- |
| 请求方向，任意 `JRun` 上无走私 | **成立**，无附加前提（HS-IV-F `hs_conn_no`） |
| 响应方向，服务端没有拒绝 | **成立**，无附加前提（HS-IV-G `jrun_attrib`） |
| 响应方向，`Steady` 的运行 | **成立**，只需 `HeadKnown`（本轮 `resp_attrib_head`） |
| `Steady` 的普遍成立性（`∀ e, JRun(e) ⇒ Steady(e)`） | **NO**（本轮见证） |
| 响应归属完整性的普遍成立性（`∀ e, JRun(e) ⇒ RespIntegrity(e)`） | **OPEN**：本轮既没有证成立，也没有证不成立。`Steady` 卸不掉，不等于归属不成立（HS-F92、HS-O42） |
| 充分条件 | `NoRefusal`；或 `Steady ∧ HeadKnown` |
| 必要性 | 全域逐执行意义下，`Steady` 与 `NoRefusal` 都**不**必要（`resp_integrity_without_steady`，依赖空真）；有实际响应读取、有完整交换、以及「让所有允许执行都安全」三种意义下仍 OPEN（HS-O41a–c） |
| `HeadKnown` 与 `Framings` 的关系 | 可达运行上**等价**，所以 `HeadKnown` 仍是附加条件，不是被消掉的前提（HS-F93） |
| 规范对应缺口 | 交还 HF 的三项审查（HS-O44a–c）；本轮**不**认定缺口就在 `W_end` 上（第 5 节） |

## 8. 本轮没有做的事

- 没有构造「客户端仍在发送、服务端宣布输入结束」的运行，也没有构造 HEAD 被盲拒后继续读取的运行（HS-O42、HS-O43）；
- 没有判定 `RespAttrib` 在没有 `Steady` 时是否会真的失效；
- 没有改 HF 的任何定义，也没有给出修法：本轮只把三项待审问题交还 HF；
- 没有与 SD-II 的 `DCore` 建立对应（见下）；
- 没有新建执行模型，也没有新的评价体系。

## 9. 与 SD-II 的衔接

SD-II 已推进到 **DCore v0.2**，主要候选为 R1p_req ∧ R1p_resp ∧ R3keep ∧ R7p，所以不再以旧版 `SKHist.core_h1` 为唯一对接目标。本轮按「保留后续版本能直接使用的协议事实」来攒料：

| 协议事实 | 本轮给出的形式 |
| --- | --- |
| 实际发送 | `HSJoint.Written`、`conn_write_at`（上一轮） |
| 实际消费 | `HSJoint.conn_read_at`；拒绝的消费范围 `refused_span`（本轮） |
| 处理与拒绝 | `refused_source`、`conn_refused_method`、`conn_log_extra`（本轮） |
| 响应来源 | `HSAnswer.RespDecided`、`conn_said`；归属 `resp_attrib_head`（本轮换前提） |
| 字节归属 | `HSAnswer.RespSpan`、`resp_group_span_head`（本轮换前提） |

## 10. OPEN

- **HS-O38**（续）：是否存在含拒绝的 `JRun` 使 `Framings` 失效——现在收窄为 HS-O43。
- **HS-O39a**：**已关闭**。日志长度可以超过客户端请求条数（`log_can_pass_sent`），上界是 `+1` 且紧。
- **HS-O39b**：**已关闭**。`Steady` 的数量界在可达运行上会被超出（`done_can_pass_sent`）。
- **HS-O40**（续）：响应组级字节区间现在带上了响应序号与 `group_interval` 的全部对应关系（HS-F96）；**组内单条响应**的区间仍然没有，连接后续步骤与关闭对已有区间的影响也还没核对。
- **HS-O41a**（细分自 HS-O41）：客户端确实读到过响应时，`Steady`／`NoRefusal`／`HeadKnown` 是否必要。
- **HS-O41b**：存在完整交换时的必要性。
- **HS-O41c**：要让所有被允许的执行都安全，所需的统一条件是什么。
- **HS-O42**：`RespAttrib` 本身是否会在某条可达的、非 `Steady` 的运行上失效（客户端在服务端宣布输入结束之后继续发请求）。**注意**：全域逐执行意义下的必要性已由 `resp_integrity_without_steady` 否定，但那条结论依赖空真的量化范围，与本条不是一回事。
- **HS-O43**：HEAD 被盲拒（`HFMultiEx.blind_head` 那种）在连接层是否可达——即 `HeadKnown`／`Framings` 是否真的会在某条 `JRun` 上失效。
- **HS-O44a**（交还 HF）：`EFin`、`ELost`、主动关闭与超时的传输语义是否准确（RFC 9293 §3.6.1 的独立半关闭、可靠交付已缓冲数据）。
- **HS-O44b**（交还 HF）：空输入、空闲连接、不完整请求与无效请求是否被正确区分——`NoRequest`（不存在完整请求）不蕴涵「存在一条已开始但未完成的请求」。
- **HS-O44c**（交还 HF）：没有对应请求的连接级错误响应，应否占用正常请求的响应序号。
- HF 审查这三项时**不应以恢复 `Steady` 为目标**；改完之后即使仍推不出 `Steady`，也可能是正确的，那时要判的就变成「现有安全证明是否采用了过强的条件」。

## 11. 复现

```
dune build theories/HSRefuse.vo
bash scripts/check-hs.sh
python3 scripts/check-readme-theorems.py
python3 scripts/entry-docs.py check-pr --base origin/main
```

## 12. RFC 条文

本轮用到的规范点（HEAD 响应不得带内容、§9.3 读完消息体或关闭、§8 输入结束时可答错误、§2.2 请求行前的空行）都沿用 HF 已形式化的读法，**本会话没有独立抓取 RFC 原文**：网络白名单不含 RFC 条文站点。凡涉及条文含义的判断，依据都是 HF 文件里的注释与定义。

第 5 节引用的 RFC 9112 §9.5（随时关闭连接、客户端刚开始发送而服务端恰好关闭空闲连接）、RFC 9293 §3.6.1（TCP 两方向独立关闭、正常关闭可靠交付已缓冲数据）与 RFC 9110 对 408 的定义，**来自交叉评审方对原文的核对**，不是本会话自己查的；本轮据此调整了对缺口性质的判断，但没有把这些条文形式化。
