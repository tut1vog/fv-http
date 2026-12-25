# HS-IV-H：拒绝路径（HS191 到 HS200）

本轮回答的是 HS-IV-G 留下的那条路径：**服务端拒绝一个请求时，记录是什么、从哪些字节来、消费掉哪些字节，以及这对 `HFMulti.Steady` 与 `HFMulti.Framings` 两个前提意味着什么。**

结论先说三条：

1. **`Framings` 不需要额外前提**：只要没有「HEAD 在请求行被读出之前就被拒绝」，它从 `JRun` 单独可证（HS196）。
2. **`Steady` 要求的数量界不是 `JRun` 的事实**：给出了可达运行的见证（HS195）。日志长度界则成立到 `+1`（HS194），且这一条界是紧的。
3. 因此**任意 `JRun` 上的响应归属完整性目前走不通的地方是 `Steady`，而不是 `Framings`**；卡点落在 HF 的 `W_end` 上，属于规范对应缺口，应交还 HF 判定（HS200）。

Rocq 改动：新增 `theories/HSRefuse.v`（22 条结果）。HS 二十二个文件<!-- hs-count: HSAnswer HSBridge HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSProto HSRecv HSRefuse HSRel HSResp HSSend HSSpec HSTrip = 649 -->共有 649 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改，HF 与 SD-II 的定义一行未动；本轮没有新建执行模型，也没有新的评价体系。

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
| HS195 | `done_can_pass_sent` | **见证**：可达运行里 `s_done = 1`、`c_sent = []`，故 `¬ Steady` | `W_end`、`SS_incomplete`、`W_answer` |
| HS195 | `log_can_pass_sent` | 故 HS194 的 `+1` 是紧的 | 上条 |
| HS196 | `HeadKnown`、`conn_framings` | `JRun ∧ HeadKnown ⇒ Framings` | HS193 |
| HS196 | `conn_framings_no_head` | 没有 HEAD 请求时，`Framings` 由 `JRun` 单独推出 | 上条 |
| HS198 | `conn_log_extra` | 超出客户端请求的那条记录：一定是拒绝、一定是最后一条、一定在下标 `length (c_sent)`、且读取已停止 | HS194、`HFConn.conn_requests` |
| HS198 | `conn_done_cases` | 数量界的两种情形，中间没有留口子 | 上条 |
| HS197 | `resp_group_span_head` | 响应组字节区间，前提里的 `Framings` 换成 `HeadKnown` | `HSAnswer.resp_group_span` |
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

由此 `Framings` 只剩一种失效方式：**客户端那条请求是 HEAD，而服务端在读出请求行之前就拒绝了**（于是记录的方法不是 HEAD）。把这一种排除掉就有

```coq
Definition HeadKnown (k : cconn) (s : sconn) : Prop :=
  forall i st a q, nth_error (s_log s) i = Some (Refused st a) -> nth_error (c_sent k) i = Some q ->
    req_method q = s_HEAD -> a = s_HEAD.
Theorem conn_framings c d k s : JRun c d jfresh (k, s) -> HeadKnown k s -> Framings k s.
```

`HFMultiEx.blind_head` 正是这个缺口在具体字节上的样子：一个 414 带 38 字节内容，客户端按 HEAD 读会把那 38 字节留在流里，按 GET 读则正好读完。**要说准**：这是 `Framings` 失效的条件，不是本轮构造出的可达运行；那条运行没有构造（HS-O43）。

## 4. HS194 与 HS195：两个计数界，分别判定

两个量不同，结论也不同（这是 HS-IV-G 里 HS-F88 要求分开登记的那两条）：

| 界 | 判定 | 依据 |
| --- | --- | --- |
| 日志长度界 `length (s_log s) ≤ length (c_sent k)` | **不成立**，但只差一条：`≤ length (c_sent k) + 1` 成立，且界是紧的 | `conn_log_bound`、`log_can_pass_sent` |
| 响应决定数量界 `s_done s ≤ length (c_sent k)`（`Steady` 要的那条） | **不成立**：可达运行里就能超出 | `done_can_pass_sent` |

证明的骨架很短：在**还在读取**的序列里，每条记录都消费了一整条消息（`reading_uncons`：要么 `Req`，要么 `PassedBy`），而在客户端的字节上，每条这样的消息都正好是它的一条请求（`req_one_cut`、`passed_end`），所以读取中的记录条数不超过请求条数（`reading_count`）。一般情形下，第 i 条记录之前的那一段序列总是读取中的（`HFSeq.sequence_split`），所以除最后一条外都受这个界管——于是 `+1`。

见证（`done_can_pass_sent`）是这样一条运行：客户端什么都没发；服务端认为输入已结束（`W_end`），在**零字节**上按 `SS_incomplete` 记下一条 `Refused 400`，再把这条 400 写出去（`W_answer`）。于是 `s_done = 1 > 0 = length (c_sent k)`，`HFMulti.steady_done` 直接给出 `¬ Steady`。

`conn_log_extra` 把偏差限死：**超出客户端请求的那条记录一定是拒绝、一定是最后一条、一定在下标 `length (c_sent k)` 上，而且那时服务端已经不在读取了。** `conn_done_cases` 把数量界的两种情形并排列出，中间没有留口子。

## 5. 这个见证说明了什么、没说明什么

**说明了**：`Steady` 是对运行的限制，不是 `JRun` 的推论。任何以 `Steady` 为前提的响应方向结论，都不能靠「反正运行总是 Steady 的」来卸掉前提。

**没说明**：它不是走私见证。见证里客户端一条请求都没发，所以没有任何一条自己的响应被错配；`RespAttrib` 在那条运行上是空真的。要变成真正的错配，需要客户端在服务端宣布「输入已结束」之后仍在发请求——那正是下面这个缺口。

**卡点在哪**：`HFServerConn.W_end` 只要求 `s_end s = EOpen` 与新值不是 `EOpen`，`HFConn.J_step` 的服务端一侧只额外要求 `Begins (s_all s') (c_out k)`，而 `W_end` 不动 `s_all`。所以**模型允许服务端在客户端仍在发送时单方面认定输入已结束**。真实连接里，客户端的 FIN 意味着它已经发完；模型里没有这条义务。按用户给的三种可能，这属于第三种：**当前形式化模型遗漏了一条规范义务，应交还 HF 修正规范语义后再判定**。可能的修法（HS 不自行改 HF）：`W_end` 在连接层要求 `s_all s = c_out k` 且客户端已停止发送。

需要强调一句：**模型中某种行为可达，并不自动说明 RFC 允许该行为**，反过来也一样——这里是模型少了一条约束，不是 RFC 少了一条约束。

## 6. HS197 与 HS199：响应方向，前提换掉之后

既然 `Framings` 能从运行里来，HS-IV-G 的三条结论的前提就可以换：

| 结论 | 原前提 | 现前提 |
| --- | --- | --- |
| 响应归属（`RespAttrib`、`RespExact`） | `Steady ∧ Framings` | `Steady ∧ HeadKnown` |
| 四个阶段（已决定／已开始／已完整写出／已读取） | `Steady ∧ Framings ∧ reads ∧ i < c_owner` | `Steady ∧ HeadKnown ∧ reads ∧ i < c_owner` |
| 响应组字节区间 | 同上 | 同上 |

`HeadKnown` 只讲拒绝记录，而且只讲 HEAD 这一点，比 `Framings` 更接近规范里的实际义务。没有拒绝的运行仍然可以完全不要这两个前提（`HSAnswer.jrun_attrib`）。

## 7. HS200：二值结论现在的样子

| 问题 | 结论 |
| --- | --- |
| 请求方向，任意 `JRun` 上无走私 | **成立**，无附加前提（HS-IV-F `hs_conn_no`） |
| 响应方向，服务端没有拒绝 | **成立**，无附加前提（HS-IV-G `jrun_attrib`） |
| 响应方向，`Steady` 的运行 | **成立**，只需 `HeadKnown`（本轮 `resp_attrib_head`） |
| 响应方向，任意 `JRun` | **目前不成立**：`Steady` 卸不掉（本轮见证）。是否 `RespAttrib` 本身会在可达运行上失效，仍然 OPEN（HS-O42） |
| 充分条件 | `NoRefusal`；或 `Steady ∧ HeadKnown` |
| 必要性 | 三个前提（`NoRefusal`、`Steady`、`Framings`／`HeadKnown`）对可达运行上的归属完整性是否必要，全部 OPEN（HS-O41） |
| 规范对应缺口 | `W_end` 与客户端的关闭没有绑定（第 5 节），交还 HF |

## 8. 本轮没有做的事

- 没有构造「客户端仍在发送、服务端宣布输入结束」的运行，也没有构造 HEAD 被盲拒后继续读取的运行（HS-O42、HS-O43）；
- 没有判定 `RespAttrib` 在没有 `Steady` 时是否会真的失效；
- 没有改 HF 的任何定义，第 5 节的修法只是建议；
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
- **HS-O40**（续）：响应组字节区间已经接出偏移对，组内单条响应的区间仍然没有；关闭之后的适用范围仍未核对。
- **HS-O41**：`NoRefusal`、`Steady`、`HeadKnown` 的必要性都没有研究，也不能由状态级见证否定。
- **HS-O42**（新）：`RespAttrib` 本身是否会在某条可达的、非 `Steady` 的运行上失效（客户端在服务端宣布输入结束之后继续发请求）。
- **HS-O43**（新）：HEAD 被盲拒（`HFMultiEx.blind_head` 那种）在连接层是否可达——即 `HeadKnown` 是否真的会在某条 `JRun` 上失效。
- **HS-O44**（新）：`W_end` 与客户端关闭的绑定属于 HF 的规范语义，HS 不自行修改；在 HF 定了之前，任意 `JRun` 上的响应归属判定只能停在这里。

## 11. 复现

```
dune build theories/HSRefuse.vo
bash scripts/check-hs.sh
python3 scripts/check-readme-theorems.py
python3 scripts/entry-docs.py check-pr --base origin/main
```

## 12. RFC 条文

本轮用到的规范点（HEAD 响应不得带内容、§9.3 读完消息体或关闭、§8 输入结束时可答错误、§2.2 请求行前的空行）都沿用 HF 已形式化的读法，**没有独立抓取 RFC 原文**：本会话的网络白名单不含 RFC 条文站点。凡涉及条文含义的判断，依据都是 HF 文件里的注释与定义，不是对原文的重新核对。
