# HSD-III-A：HTTP/1.1 空闲 408 的多解释语义

本阶段按用户 2026-12-30 下发的任务书做 A01–A10。HF 的执行语义、冻结的 SD 2.0 定义与事实提取都没有改动；一种“解释”只决定哪些执行被准入。Rocq 源码是 `theories/HSDInterp.v`，没有引入公理；主定理的 `Print Assumptions` 都是 “Closed under the global context”。

**基线。** 任务书核对的是 `1c868e5f`（PR 1015 当时的 head）。本阶段的实际基线是 `15c92c4`：它在 `1c868e5` 之上只多了一个提交，改的是 1015 报告里的归档表，没有动证明。本阶段依赖 1015 的 `HSDOne`、`HSDIdle`，所以要在 1015 合入之后合入。PR 1015 在原解释下的两项 NO 及其复验状态不变；本文的跨解释结论另行标示，不覆盖它们。

**适用域与来源前提（按 2026-12-30 重启 SD 分支的裁决注明）。** 本文的失步判定一律用冻结的 SD 2.0（`HSDOne.Desync1`，即 `TRPledge.deeds_` 上的 `TRUnits.Desync_u`），执行是 HF 的单条 HTTP/1.1 连接（`HFXRun.XRun`）。冻结提取里的响应来源取自服务器开始作答时的记录位置：`TRBook.enter` 在 `XsAnswer` 时按 `bk_en` 把响应的单位登记到当时的请求，为 `Idled` 记录作出的响应登记为“为无请求而作”（`TRDesync.H_made`、`H_unasked`）。HF 的服务器按次序作答，在这个前提下位置来源与生成来源一致；任意次序作答时要改用 `TRMade` 的生成事件来源，本文不涉及。原见证的失步正是 `DA_none`（`Made_unasked` 与客户端的 `Used`），所以它依赖这个来源前提。SD-2.1 关于来源忠实性的研究不改变本文的定理，但可能影响这些定理在更丰富的执行语义上的解释。

## 一、A01：条文与解释

| 条文 | 内容 | 对谁 | 效力 | 对本问题的意义 |
| --- | --- | --- | --- | --- |
| RFC 9110 §7.5 | 任何响应都“可以在收到请求之后的任何时候”发送，请求尚未完整时也可以 | 服务器 | 描述性，无 BCP 14 关键词 | **支持严格的服务器解释**：条文允许的是收到请求之后的响应；没有收到请求的任何部分时的响应，不在这句话的范围内。**反向证据**：这句话说的是什么时候可以发，没有说别的时候不可以 |
| RFC 9110 §15.5.9 | 408 表示服务器在愿意等待的时间内没有收到**完整**请求；客户端有请求在途时 MAY 重发 | 服务器（语义）、客户端（MAY） | 语义定义加 MAY | 没有收到任何字节也符合“没有收到完整请求”，所以 408 的定义本身不排除空闲 408；条文还明确考虑了请求在途的情形。MAY 重发不能推成必须重发，也不能推成不得使用 |
| RFC 9112 §8 | 服务器收到不完整的请求时，MAY 在关闭前发送错误响应 | 服务器 | MAY | 它授权的是对“收到的不完整请求”作答；零字节是否算“不完整的请求”，条文没有说。是严格解释的弱支持，不是禁止 |
| RFC 9112 §9.2 | 按次序关联；有多个未答请求时 MUST 关联到第一个；没有未答请求时 MUST NOT 当作有效响应 | 客户端 | MUST、MUST NOT | 恰有一个未答请求时，两条 MUST 都不直接适用；按第一段的次序对应把 408 关联到这个请求（用户 2026-12-30 的裁决）。**不支持**严格的客户端解释 |
| RFC 9112 §9.5 | 想要超时的一方 SHOULD 优雅关闭；任何一方 MAY 随时关闭；并举了“服务器决定关闭空闲连接时客户端刚开始发送新请求”的例子 | 双方 | SHOULD、MAY | 标准预见到这场竞争，给出的手段是**关闭**而不是 408。它没有要求服务器在关闭前不发 408，也没有要求客户端不用它 |

分类：

| 项 | 类别 |
| --- | --- |
| 服务器在本次请求还没有任何字节到达时不作出 408（S 严格） | **待裁决解释**：§7.5、§9112 §8 是弱支持，没有条文义务 |
| 恰有一个未答请求的客户端不把 408 用作最终响应（C 严格） | **额外策略**：没有条文支持，与 §9.2 第一段的次序对应相反；任务书要求先列为对照 |
| 408 之后关闭连接 | 已裁定的部署策略（HSD-I 的 HSD-H1-03） |
| `Idled` 日志记录不区分“零到达”与“只到达空行” | **日志投影的信息损失**，不是 HF 执行语义的缺口；事件轨迹与服务器状态仍可区分，见 A02 |

**历史解释争议。** 408 能否用在没有收到任何请求字节的连接上，HTTP 工作组的邮件列表 2014 年讨论过，编辑 RFC 9110 时又涉及 408 的措辞。下面是转述，带引号的英文是原文；个人意见不等同于工作组裁决。

| 来源 | 观点 | 对应的服务器解释 |
| --- | --- | --- |
| [陈智昌（Chromium），2014-06-02](https://lists.w3.org/Archives/Public/ietf-http-wg/2014AprJun/1050.html) | 提出问题：HAProxy 在没有请求时用 408 关闭空闲连接是否合适；客户端复用连接时会与它竞争。并问“没有收到完整请求”是否包括根本没有请求 | 质疑空闲 408，未下结论 |
| [Fielding，2014-06-03](https://lists.w3.org/Archives/Public/ietf-http-wg/2014AprJun/1052.html) | 在空闲连接上发 408 是缺陷（“That's a bug”），也浪费字节；多数客户端把空闲连接的关闭当作超时 | S₂ |
| [Tarreau（HAProxy），2014-06-03](https://lists.w3.org/Archives/Public/ietf-http-wg/2014AprJun/1053.html) | **区分首次请求与持久连接复用。** 这种 408 只在等待连接上的第一个请求时发（“it's when waiting for the *first* request of that connection”）；第一个请求之后，持久连接空闲时不发（“it refrains from emitting it”），因为客户端本来就应当重试。等待首个请求时，408 是告诉客户端请求完全没有被处理、可以安全重试的唯一办法 | **S₁** |
| [Zink，2014-06-04](https://lists.w3.org/Archives/Public/ietf-http-wg/2014AprJun/1107.html) | 认为条文字面允许在空闲连接上发 408，“even when no byte was received”；其实现因一些客户端处理有误，后来改为至少收到一个字节才发，否则只关闭连接 | 条文读作 S₀，实现取 S₂ |
| [http-core #579，2020-12](https://github.com/httpwg/http-core/issues/579) | 讨论 408 条文中“连接”的措辞。Fielding 认为 408 意味着已部分收到最后一个请求；随后赞同改写重发一句，与 RFC 9110 §15.5.9 现在的文字一致 | Fielding 的说明支持 S₂，但这层意思没有写进条文 |

由此把服务器的候选解释细分为三种：

| 解释 | 首次请求零到达 | 持久连接空闲 | 依据 |
| --- | --- | --- | --- |
| S₀ | 允许 | 允许 | 条文字面（Zink 的读法） |
| S₁ | 允许 | 禁止 | HAProxy 的工程实践（Tarreau） |
| S₂ | 禁止 | 禁止 | Fielding 的意见；§7.5、9112 §8 的弱支持 |

最终条文没有明说零字节的情形，所以三种解释都还是待裁决的候选。上述讨论中没有人主张“客户端恰有一个未答请求时不得使用 408”是条文义务，C 严格仍是策略。S₁ 不是条文义务，是有历史实践依据的候选。

## 二、A02：服务器参数 S

### 基于 `Idled` 的限制

```
Answers_idle t1 e := ∃ j gs w m, e = XsAnswer j gs w ∧ s_log(replay t1)[j] = Idled m
ServerIdled t    := ∀ n e, t[n] = e → ¬ Answers_idle (firstn n t) e         (HSDInterp.ServerIdled)
```

**判定点是生成响应**（`XsAnswer`），不是超时决定（`XsTake … (Idled _)`），也不是写出（`XsWrite`）。所以只做了决定而没有作出响应的前缀不会被删掉：`stray_` 的前三个事件（开始、写出请求、服务器记下 `Idled`）在两项都严格时仍被准入（`HSDInterp.decided_strict`）。

**`Idled` 表达什么。** 它只来自 `HFSeq.R1_idle`：服务器在 `Reading` 状态下，未读的已到达字节 `z` 满足 `blank z = true`，即为空或只有空行。HF 的服务器每取用一个请求就消费它的字节，所以“未读的已到达字节全为空白”就是“本次请求没有任何非空白字节到达”。这同时覆盖首个请求与持久连接上的后续请求，用的是本次的未读字节，不是连接历史上的总字节数。

四个名字分属两层：`HFSeq.R1_idle` 是读取规则，说明在空白的未读字节上可以记下 `Idled` 并停止读取；`HFServerConn.E_idle` 是连接层的条件，另外要求服务器已等到愿意等待的时限（`k_late`），并让这条记录结束连接；`Idled m` 是由此得到的日志记录；`Refused 408 m` 则由 `MayRefuse` 约束，要求请求已经开始（`ReqBegun`），所以与 `Idled` 不重叠。

| 情形 | HF 中的记录 | S 严格是否排除它的 408 |
| --- | --- | --- |
| 零到达 | `Idled`（`blank [] = true`），且 `XsTake` 之前 `s_in = []` | 排除 |
| 只到达空行 | `Idled`，但 `XsTake` 之前 `s_in ≠ []` | 排除；RFC 9112 §2.2 允许服务器忽略请求行前的空行，所以把空行当作“没有请求字节”有依据 |
| 到达但未读 | 不会是 `Idled`：`R1_idle` 看的是全部已到达未读字节 | 不排除 |
| 部分请求 | `Refused 408`（`RefusedAt`），请求级的记录 | 不排除 |
| 完整请求 | `Took` | 不适用 |

**它是基于 `Idled` 的限制。** `Idled` 记录把“零到达”与“只有空行到达”记成同一种，所以 `ServerIdled` 排除的是“记为 `Idled` 的等待之后作出的 408”，比“零字节 408”宽（多排除了只有空行的情形）。这是**日志投影的信息损失**，不是 HF 执行语义的表达能力缺口：事件 `XsArrive`、状态 `s_in` 与 `s_all`，以及 `XsTake` 之前由 `replay` 得到的服务器状态，都保留了区别；`R1_idle` 要求 `blank z = true`，不妨碍再检查 `z = []`。`ServerIdled` 也**不是**“禁止全部 `Idled`”：服务器仍可以记下 `Idled` 并关闭而不作答。

### 精确的零到达

```
ZeroWait t j        := ∃ k, t[k] = XsTake j (Idled _) … ∧ s_in (snd (replay (firstn k t))) = []
AnswersZero t1 e j  := e = XsAnswer j … ∧ ZeroWait t1 j
ZRule z t           := ∀ n e j, t[n] = e → AnswersZero (firstn n t) e j → ZOk z j
ZOk ZAny j = True；ZOk ZFirst j = (j = 0)；ZOk ZNone j = False            （对应 S₀、S₁、S₂）
AdmitZ L z cx c d t := Base L c d t ∧ ZRule z t ∧ CRule cx t
```

看的状态是服务器决定空闲（`XsTake`）之前的状态，被拒绝的事件仍是生成响应（`XsAnswer`），所以只有决定的前缀仍然准入。条目编号 `j = 0` 是连接上的首次请求，`j ≠ 0` 是持久连接上的后续请求。只有空行到达的情形不算零到达，这三个规则都不限制它。

| 定理 | 内容 |
| --- | --- |
| `first_all`、`first_zero` | **首次请求是精确的。** 第一个条目记为 `Idled` 时，未读字节就是连接上到达过的全部字节；未读为空，当且仅当此前的每个 `XsArrive` 都没有带来字节 |
| `idled_zero` | 每条 HF 执行上，`ServerIdled` 蕴含 S₂：基于 `Idled` 的限制至少与精确的限制一样强。反向没有证明 |
| `zadmit_any`、`zadmit_mono`、`admit_zero` | S₀ 就是原来的宽松；S₂ ⊆ S₁ ⊆ S₀；`ServerIdled` 严格的域含于三者 |
| `zsafe_strict` | 任一精确解释下的安全都传给 `ServerIdled` 严格的域 |
| `stray_zero` | 原见证的 408 是首次请求的零到达：服务器决定空闲时，整条连接上没有到达过字节（`s_all = []`） |
| `stray_zadmit` | 两个层级上，原见证被准入当且仅当解释不是 S₂ 且 C 宽松 |
| `stray_zcounter` | 所以 S₀、S₁ 在 C 宽松时，两个层级都有反例 |
| `zall_inhabited` | 三种精确解释与 C 的每个组合都非空 |

**持久连接还缺的一般性不变量。** `ZeroWait` 对任意 `j` 都有定义，但 `j ≠ 0` 时 `s_in = []` 只说明“服务器取用前面的条目之后没有剩余字节”。要把它读成“下一个请求没有任何字节到达”，还需要：

1. **取用边界。** `HFServerConn.server_log` 给出 `s_all` 与 `s_in` 之间的 `Sequence`，但还没有证明 `s_in` 恰好从前 `j` 个条目的消息边界开始。报文之后多出的空行归前一个请求还是后一个请求，也要先约定。
2. **两端边界对齐。** `HFConn.conn_ends` 给出 `s_all` 是客户端写出字节的前缀。还要证明服务器取用的前 `j` 个条目恰好对应客户端的前 `j` 个请求，否则 `s_in = []` 不排除服务器已把下一个请求的一部分当作前一个请求取走。
3. **拒绝之后的跳过。** 前面的条目是 `Refused` 时，要说明跳过（`XsPass`）停在被拒请求的末尾。
4. **决定与生成之间的到达。** 请求可能在服务器决定空闲之后、生成 408 之前到达。这里在决定时判定；若改为生成时判定，准入会不同，需要另行比较。这一点对首次请求也成立。

## 三、A03：客户端参数 C

```
cview t          := 客户端在每个客户端事件之前的状态，与该事件，按次序       (HSDInterp.cview)
UseFinal408 k e  := ∃ i r a z m, e = XcRead i r a z true m ∧ status r = 408 ∧ |c_wait k| = 1
ClientStrict t   := cview t 中每一项都不是 UseFinal408                         (HSDInterp.ClientStrict)
```

- **只用客户端本地可观察的东西**：客户端自己的状态 `cconn`（已到达字节、已发请求、待答队列 `c_wait`、已收响应）与它自己的事件。`cview` 中只有客户端事件（`HSDInterp.cview_client`），它不含服务器状态，因此客户端不知道服务器是否记了 `Idled`、响应的生成来源，也不知道以后的事件。`HSDInterp.client_local`：两条执行的 `cview` 相同，准入就相同。
- 它限制的是**使用**：`XcRead … true …` 是客户端把一条最终响应读作答复，SD 的 `Used` 事实来自它（`TRDesync.H_used`）。到达（`XcArrive`）、关闭不受限制。它只排除使用，**没有**模拟重发。
- 它对所有满足本地条件的 408 生效，也排除为这个请求而作的正常超时 408。所以它是策略对照，不是规范解释。“只拒绝无来源的 408”需要客户端知道对端的内部事实，不可观察，本阶段不列。

**分类。** C 严格是额外的客户端策略，不是规范解释：§9.2 按次序关联响应，对多个未答请求和没有未答请求分别给出 MUST、MUST NOT，没有要求恰有一个未答请求的客户端拒绝 408；§15.5.9 的 MAY 只是允许重试。§8 与 §9.5 讲不完整请求的错误响应与超时关闭，也没有解决零到达的争议。

五个动作要分开：

| 动作 | 在 HF 中 | C 严格是否限制 |
| --- | --- | --- |
| 收到响应 | `XcArrive`：字节到达 | 不限制 |
| 关联响应 | 没有单独的事件；`XcRead`、`XcSkip` 总是针对队首的待答请求（`c_owner`） | 不单独限制 |
| 使用响应 | `XcRead … true …`：读作最终响应，SD 的 `Used` 由此而来 | **限制**（408 且恰有一个待答请求） |
| 放弃事务 | 不读而关闭：`XcClose`。`XcSkip` 只用于客户端判为无效的响应，不能用来跳过有效的 408 | 不限制 |
| 重试 | 单条连接的模型不表达换连接重发 | 不涉及 |

**尚未说明的一点。** C 严格能否由完全符合 RFC 的客户端行为实现，本阶段没有证明。可能的做法是收到 408 后不使用它，按 §9.5 关闭连接（MAY），再按 §15.5.9 在新连接上重发（MAY）。这需要另行建立关闭与重发的完整行为，并检查不使用一个可以按次序关联的响应是否违反其他要求。`ClientStrict` 只排除了特定的使用动作，不能当作已经给出了替代处理。

## 四、A04–A06：同一条事件轨迹上的准入

```
StepOk Q d t := ∀ n e, t[n] = e → Q d (snd(replay(firstn n t))) (snd(replay(firstn n t ++ [e])))
TraceRfc c d t  := LimitsOk (k_lim d) ∧ XRun c d t (replay t) ∧ StepOk RefusalStep d t
TraceBoth c d t := TraceRfc c d t ∧ obeys (c_lv c) Should ∧ obeys (k_lv d) Should
Admit L sx cx c d t := Base L c d t ∧ SRule sx t ∧ CRule cx t
D c d t      := HSDOne.Desync1 c d t
Safe L sx cx    := ∀ c d t, Admit L sx cx c d t → ¬ D c d t
Counter L sx cx := ∃ c d t, Admit L sx cx c d t ∧ D c d t
```

原域的义务（`ExecRfc` 中服务器每一步的 `RefusalStep`）在事件列表的同一步上检查，状态取自 `replay`，所以合规与失步是同一串事件的性质，不是两条终态相同的路径。准入没有用到 `Core`、`Desync1`、归属、见证名或事件编号。

| 定理 | 内容 |
| --- | --- |
| `trace_exec`、`trace_both` | 轨迹域的每条执行都给出原域（`ExecRfc`、`DomBoth`）中终点相同的一条路径 |
| `exec_trace`、`both_trace` | 原域的每条路径都是轨迹域中某条执行的运行，终点相同 |
| `admit_lax` | 两项都宽松时，准入就是轨迹域 |
| `admit_mono`、`admit_level` | 收紧任一项得到子域；同一解释下 SHOULD 域含于 MUST 域 |
| `safe_down`、`counter_up` | 安全从大域传到小域，反例从小域传到大域 |
| `safe_counter` | 同一格不能既安全又有反例 |

**保守性的范围。** 两个方向都对每条执行、每条路径成立，但保留的路径信息不同：轨迹域记下全部事件，原域只记服务器状态序列。所以这里证明的是“终点相同的对应”，不是两个域逐项同构。

## 五、A07–A08：原见证、对照与非空

| 定理 | 内容 |
| --- | --- |
| `stray_admit L sx cx` | 在两个层级上，`TRNeed.stray_` 被准入当且仅当 `sx = Lax ∧ cx = Lax` |
| `stray_server_at` | S 严格在第 4 个事件（`XsAnswer 0 [late_g] true`，下标 3）排除它：那时服务器的记录 0 是 `Idled` |
| `stray_client_at` | C 严格在第 7 个事件（`XcRead … true MClosed`，下标 6）排除它：那时客户端恰有一个待答请求，读的是 408 |
| `stray_counter L` | 两项都宽松时，两个层级都有反例（`stray_desync1`） |
| `unread_admit`、`unread_no_desync1` | 去掉客户端的读取（前 6 个事件）：C 严格下仍被准入，并且按冻结的 `Desync1` **不**失步。这里补了从 `unread_fine` 的 `¬Desync (deeds1 …)` 到 `¬Desync1` 的证明：这个前缀上服务器从未读过请求头，没有边界承诺（`unread_unbound`） |
| `unread_server` | 同一前缀在 S 严格下被排除，因为它已含生成 408 的事件 |
| `decided_strict` | 前 3 个事件（含服务器记下 `Idled`）在两项都严格时被准入：S 不删除只有决定的前缀 |
| `normal_admit`、`all_inhabited` | 一个普通的 GET 与 200（`cl2`、`origin2`）在 SHOULD 层、两项都严格时被准入；由包含关系，八格每格都非空 |

结果与任务书的预期一致：S 与 C 同时宽松是准入的充要条件。规则没有为迎合表格而调整。

## 六、A09：两张表

### 表一：原见证 `TRNeed.stray_` 的准入（两个层级相同）

| S | C | 原见证 | 最早排除的步骤 | 定理 | 标记 |
| --- | --- | --- | --- | --- | --- |
| 宽松 | 宽松 | 准入，且失步 | — | `stray_admit`、`stray_counter` | 原解释（用户已裁决） |
| 严格 | 宽松 | 排除 | 第 4 个事件，生成 408 | `stray_admit`、`stray_server_at` | 规范解释候选 |
| 宽松 | 严格 | 排除 | 第 7 个事件，读作最终响应 | `stray_admit`、`stray_client_at` | 含策略的对照 |
| 严格 | 严格 | 排除，两项各自成立 | 第 4 个事件（S），第 7 个事件（C） | 同上 | 含策略的对照 |

### 表二：全域结论

| S | C | MUST 全域 | SHOULD 全域 | 证据 |
| --- | --- | --- | --- | --- |
| 宽松 | 宽松 | **NO** | **NO** | `stray_counter LMust`、`stray_counter LShould` |
| 严格 | 宽松 | OPEN | OPEN | 只排除了旧见证；没有安全定理，也没有新反例 |
| 宽松 | 严格 | OPEN | OPEN | 同上 |
| 严格 | 严格 | OPEN | OPEN | 同上 |

### 表三：精确零到达的解释（HSD-F07 新增，两个层级相同）

| 服务器 | C | 原见证 | MUST 全域 | SHOULD 全域 | 证据 | 标记 |
| --- | --- | --- | --- | --- | --- | --- |
| S₀ | 宽松 | 准入 | **NO** | **NO** | `stray_zcounter`；与表二第一行相同（`zadmit_any`） | 原解释 |
| S₁ | 宽松 | 准入 | **NO** | **NO** | `stray_zcounter`：原见证是首次请求 | 规范解释候选 |
| S₂ | 宽松 | 第 4 个事件排除 | OPEN | OPEN | `stray_zadmit` | 规范解释候选 |
| S₀、S₁、S₂ | 严格 | 排除 | OPEN | OPEN | `stray_zadmit` | 含策略的对照 |

表三是新增结果，不改变表一、表二。S₁ 的 NO 说明：只在持久连接空闲时不发 408，不足以排除这类失步。

OPEN 是证明状态。排除一条见证只让这条证据失效，不推出该格安全。

## 七、A10：回答首轮的四个问题

1. **哪些结论已成为定理？** 轨迹域与原域的双向对应；参数化准入的包含关系与单调性；原见证在八格中的准入充要条件，以及两条规则各自的最早排除步骤；客户端规则的本地性；未使用对照在冻结定义下不失步；决定前缀在最严格组合下被准入；八格都非空；宽松组合在两个层级上有反例；首次请求零到达的精确刻画；精确解释 S₀、S₁ 在 C 宽松时两个层级都是 NO。
2. **哪些格只排除了旧见证？** 表二中除“宽松、宽松”外的六格（三个组合 × 两个层级）。它们都是 OPEN。表三中 S₂ 的各格与 C 严格的各格也是如此。
3. **哪些额外条件超出了 RFC？** C 严格（客户端不使用恰有一个未答请求时的 408）没有条文支持，是策略。S 严格（以及 S₁、S₂）是待裁决解释，RFC 9110 §7.5 与 RFC 9112 §8 只给出弱支持。408 之后关闭是已裁定的部署策略，本阶段不用它。
4. **下一步哪一项最可能关闭一个 OPEN？** 在“S 严格、C 宽松”的格里证明“为无请求而作”的响应不再出现：按 `TRBook.enter` 的定义初步分析（未证），冻结提取里的 `Made_unasked` 只来自服务器不取用任何字节的读取，S 严格去掉了其中由 `Idled` 产生的那一部分。剩下的是缓冲为空时的拒绝与其他四类失步。这一步属于 HSD-III-B，等这一轮交叉评审之后再做。

## 八、复现

```
nix develop --command dune build theories/HSDInterp.vo
```

本地编译通过。`HSDInterp.v` 的全部定理、引理与推论逐条 `Print Assumptions`，结果都是 Closed under the global context。另外运行了 `scripts/hs-imports.py`、`scripts/hs-deps.py`、`scripts/check-readme-theorems.py` 与 `scripts/pr-check.py static`，都通过。完整检查由 GitHub 运行。

下面的标记按本分支的树计算；后合入的一方在合入前重算。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDIdle HSDInterp HSDOne HSDTwo HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3140 -->
