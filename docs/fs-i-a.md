# FS-I-A　HTTP 规范的多种解释：审查与候选清单（FS01–FS10）

**状态：等待用户逐项裁决。** 本文列出候选解释，并给出建议分类，没有替用户作出裁决。登记为 [FS-S1](research-goals.md#fs-work)。FS-I-B 在裁决之后才开始。总裁决不变。

**本阶段得到什么**

1. HTTP/1.1 规范判定表里唯一的 YES 建立在两项比条文更强的读法上。一项是在**决定**空闲的时刻判断有没有收到请求，而 [RFC 9110 §7.5](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.5) 说的是响应何时可以**发送**。另一项约束服务器**生成**的 HEAD 响应文本，而 [§9.3.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.2) 说的是**发送**内容。YES 仍然成立，但它的执行域比条文允许的窄。
2. 生成与发送的差别现在有定理。只写出响应头就关闭的服务器满足 §9.3.2 的字面要求，却不在现有 H₁ 域内（`FSHead.sent_weaker`）。冻结的 SD 2.0 与 SD 2.1 都把这次执行判为失步，尽管客户端读到的字节与服务器写出的字节完全相同（`FSHead.sent_counter`、`FSHead21.sent21`）。这推翻了 HSD-F20 中“应没有失步”的推断。
3. HTTP/2 负窗口有三种读法，不是两种。条文只提到 WINDOW_UPDATE，默认读法还允许 SETTINGS 使窗口恢复。三者严格嵌套（`FSWindow.three_nested`）。
4. 事务关联中，HTTP/1.1 的客户端义务有 MUST，HTTP/2 与 HTTP/3 只有描述性条文。三个版本都没有找到要求“由该请求的处理实例生成响应”的条文。

[待裁决事项](#rulings)共十项。

## 一、审查方法

规范原文取自 RFC 9110、9111、9112、9113、9114、9000。2026-12-31 重新取得的 [RFC Editor 勘误数据](https://www.rfc-editor.org/errata.json)中，没有任何一条改动下文引用的争议句子。邮件列表只作辅助证据，单独标注。

分类含义：

| 分类 | 含义 | 是否进入全解释量化 |
| --- | --- | --- |
| Required | 规范明确要求 | 是 |
| Admissible | 有独立规范依据的合理解释 | 是 |
| Unresolved | 依据有争议，尚未裁定 | 单独保存，检查影响 |
| Policy | 实现策略或额外安全要求 | 否 |

规范明确留给实现的自由直接保留在执行集合内，不另设分支。

每个候选写明依据的强度。**M、S、Y** 分别表示 MUST、SHOULD、MAY 一级的 BCP 14 关键词，**D** 表示描述性条文，**无** 表示没有找到条文。安全证明的结果不作为分类理由。

<a id="inventory"></a>
## 二、已有解释分歧盘点（FS01）

### 2.1 HF-Q1 至 HF-Q79

下表是本次阅读的归类，不改动各条原有的裁决。编号的原文在各 `hf-i-*`、`hf-ii-*`、`hf-iii-*` 报告中。

| 归类 | 编号 | 处理 |
| --- | --- | --- |
| 仍并存多种读法 | Q2、Q7、Q13、Q48、Q62、Q63、Q64 | 进入候选清单。Q62 见[第四节](#head)，Q63 见[第三节](#idle)，其余见[第八节](#candidates) |
| 规范留下的自由 | Q6、Q9、Q16、Q20、Q23、Q31、Q37、Q38、Q42、Q45、Q55、Q57、Q59、Q67、Q70、Q73 | 留在执行集合内，不设分支 |
| 已按条文定为单一读法 | Q1、Q3、Q4、Q8、Q10、Q11、Q12、Q14、Q15、Q18、Q19、Q24、Q25、Q27、Q28、Q29、Q30、Q32、Q34、Q36、Q40、Q44、Q46、Q47、Q51、Q53、Q56、Q58、Q60、Q61、Q65、Q66、Q68、Q69、Q71、Q74、Q75、Q76、Q77、Q78、Q79 | 沿用原裁决 |
| 建模选择或外部事实 | Q5、Q17、Q21、Q22、Q26、Q33、Q35、Q39、Q41、Q43、Q49、Q50、Q52、Q54、Q72 | 不是规范解释，保持原登记 |

### 2.2 其他登记

| 来源 | 分歧 | 去向 |
| --- | --- | --- |
| HF-F115 | HTTP/2 负窗口的严格与宽松读法 | [第五节](#window) |
| HF-F345、HSD-H3-C1、`HYDirect3.zero_cases` | HTTP/3 没读到请求就响应 | [第六节](#h3) |
| HSD-H2-G5、HSD-H3-G6、HSD-H3-13、SK-Q6-O1、SK-I-B 的 R1 与 R2 | 响应为谁生成，客户端按什么使用 | [第七节](#assoc) |
| HSD-H1-03、HSD-H1-04 | 408 后关闭；收到无主数据后关闭 | 第三节 |
| HSD-H1-10、HSD-F17、HSD-F20 | 生成的文本与发送的字节 | 第四节 |
| HSD-H3-G5 | HTTP/3 接收方在流结束前宣告消息完整 | 第八节 |
| HSD-H3-04 | 放弃一条流之后不再读它的字段块，条文没有关键词 | 第八节 |
| HF-O51d、HF-O44c | H₀、H₁、H₂；空闲 408 | 与 HF-Q62、HF-Q63 重复 |
| EID 8999 | HTTP/3 中标识符为 0 的设置 | 第八节，不影响消息边界 |
| HTTP/2 伪头部取值检查的三个级别 | 检查到哪一步算格式错误 | 第八节，尚未接入联合执行 |

HSD 审计表中标为 SCOPE、SD、PROOF 的行是模型范围或证明方法，不是规范解释，不进入清单。例如 HSD-H2-05 没有流量控制，是执行域过宽，归 FS-S4 处理。HSD-H1-07 要求客户端只写规范写法，是执行域过窄，归 FS-S2 处理。

### 2.3 重复

- HF-Q62、HF-O51d、H₀–H₂ 与 `HSRefuse.HeadKnown` 说的是同一问题的不同强度。
- HF-Q63、HF-O44c、S₀–S₂ 与 HF-Y 的零输入解释（`HYInterpret.zero_interpretation`）是同一问题。
- HSD-H3-C1、HF-F345 的第三种情况与 `HYDirect3.zero_cases` 是同一问题。`TRConn3.Asked_by`（SD2-F53）是 SD 的提取约定，不是规范解释。
- SK-Q6-O1、HSD-H2-G5、HSD-H3-G6、HSD-H3-13 与 SK-I-B 的 R1、R2 是同一组问题。

### 2.4 遗漏

以下各点此前没有作为解释单独登记：

1. S₂ 有三个可能的判断时刻：决定空闲时、生成响应时、发送响应时。前两个已有形式化，第三个没有。
2. H₁ 约束生成的文本，不是已发送的字节。HSD-F17 只把它记作证明缺口，没有记作两种读法。
3. 负窗口的字面读法比默认读法更严。
4. HTTP/3 中“流已创建但客户端没有在上面发送过任何内容”与“客户端已发送、服务器尚未收到”是两种不同情况。
5. 从零字节作答时，服务器不知道请求方法，所以第六节的选择会使第四节的 HEAD 问题在 HTTP/3 中重新出现。

<a id="idle"></a>
## 三、HTTP/1.1 空闲 408（FS02）

### 3.1 条文

| 条文 | 约束的角色与时刻 | 强度 |
| --- | --- | --- |
| [9110 §7.5](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.5)：“can be sent at any time after a request is received, even if the request is not yet complete” | 服务器，发送响应时 | D |
| [9110 §15.5.9](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.5.9)：“the server did not receive a complete request message within the time that it was prepared to wait” | 服务器，408 的含义 | D |
| [9110 §3.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-3.4)：“A server responds to a client's request by sending one or more”（响应消息） | 服务器 | D |
| [9112 §9.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.2)：“MUST associate each received response message on that connection to the first outstanding request that has not yet received a final (non-1xx) response” | 有**多个**未完成请求的客户端，收到响应时 | M |
| 9112 §9.2：“the client MUST NOT consider that data to be a valid response; the client SHOULD close the connection” | **没有**未完成请求的客户端 | M、S |
| [9112 §9.5](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.5)：“A client or server that wishes to time out SHOULD issue a graceful close on the connection” | 决定超时的一方 | S |

### 3.2 服务器：零到达时能否发 408

| 候选 | 内容 | 支持 | 反对 | 形式化 | 建议 |
| --- | --- | --- | --- | --- | --- |
| **S₀** | 任何一次等待都可以 | 408 的定义在零字节时也成立。没有条文写 MUST NOT。9112 §9.2 专门规定了客户端没有请求时收到数据的处理，说明这种情况在规范的考虑之内 | §7.5 与 §3.4 都以“有请求”为起点。§9.5 给超时者的建议是关闭，不是作答 | `HSDInterp.ZAny` | **Admissible** |
| **S₁** | 只在连接的第一个请求之前可以 | 有实现这样做，见 3.5 | 没有条文区分第一个请求与后续请求 | `HSDInterp.ZFirst` | **Policy** |
| **S₂-决定** | 决定空闲时没有收到任何字节，就不得作答 | 可以保证 408 与一个已开始到达的请求对应 | §7.5 说的是**发送**的时刻。决定之后、发送之前到达的请求也满足 §7.5，这种读法却排除它 | `HSDInterp.ZNone` | **Unresolved** |
| **S₂-生成** | 生成 408 时没有未处理的字节，就不得作答 | 比上一项更接近 §7.5 | 仍然不是发送的时刻 | `HSDLate.ZRuleAt` 取 `ZNone` | **Admissible** |
| **S₂-发送** | 写出 408 的第一个字节时没有收到过该请求的字节，就不得写出 | 最贴近 §7.5 的字面 | 与上一项的差别只在生成与写出之间。§7.5 没有关键词，把它读成禁止仍是解释 | 没有定义 | **Admissible**，待形式化 |

已证的关系：S₂-决定 ⊆ S₁ ⊆ S₀（`HSDInterp.zadmit_mono`）；S₂-决定 ⊆ S₂-生成（`HSDLate.at_weaker`），且包含是真的（`HSDLate.late_admit_at`、`HSDLate.late_not_admit`）。

S₂ 的执行域包含在 S₀ 中，所以按 S₂ 行事的服务器在 S₀ 下也合规。它们是对同一问题的两种读法，判断一个端点时只能取其中一种。建议两者并列，不选主次。

### 3.3 客户端：恰有一个未完成请求时收到 408

§9.2 的 MUST 只写了多个未完成请求和没有未完成请求两种情况。恰有一个时，条文没有明说。

| 候选 | 内容 | 依据 | 形式化 | 建议 |
| --- | --- | --- | --- | --- |
| **C-关联** | 把 408 当作该请求的响应 | §9.2 第一段“it relies on the order of response arrival to correspond exactly to the order in which requests are made”（D）。§15.5.9 允许重发，也以这种关联为前提（Y） | `Lax` | **Required**，描述性依据 |
| **C-拒绝** | 恰有一个时拒收 408 | 没有条文。客户端从连接上分不出 408 是不是在自己的请求到达之前决定的 | `HSDInterp.ClientStrict` | **Policy**，沿用 2026-12-30 的裁决 |

C-关联在形式化中只是“不加限制”。它没有写成独立的客户端谓词，这是 FS-I-B 的工作。

### 3.4 关闭

| 候选 | 依据 | 形式化 | 建议 |
| --- | --- | --- | --- |
| 408 之后必须关闭 | RFC 7231 §6.5.7 曾写 SHOULD，9110 已删除。§9.5 对超时一方仍是 SHOULD | `HFLimits.CloseOn408` | **Policy**，沿用裁决 |
| 决定超时的一方应当优雅关闭 | §9.5，S | 已含在级别 Should 的讨论中，没有单独谓词 | **Required**（SHOULD 级） |
| 没有请求时收到数据后应当关闭 | §9.2，S | `HSClose.NoDriftStep`，是否严格对应尚未核对 | **Required**（SHOULD 级），形式化待核对 |

### 3.5 辅助证据

2014 年工作组邮件列表讨论过空闲 408。[Fielding](https://lists.w3.org/Archives/Public/ietf-http-wg/2014AprJun/1052.html) 认为空闲连接上发 408 是缺陷。[Tarreau](https://lists.w3.org/Archives/Public/ietf-http-wg/2014AprJun/1053.html) 说明 HAProxy 只在等待第一个请求时发，即 S₁。[Zink](https://lists.w3.org/Archives/Public/ietf-http-wg/2014AprJun/1107.html) 认为条文允许 S₀。讨论早于 9110，也没有形成共识，因此只说明分歧真实存在。

<a id="head"></a>
## 四、HEAD 的生成与响应（FS03）

### 4.1 条文

| 条文 | 说的是什么 | 强度 |
| --- | --- | --- |
| [9110 §9.3.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.2)：“the server MUST NOT send content in the response” | 服务器**发送**的内容 | M |
| [9110 §6.4.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-6.4.1)：“never include content” | 响应本身 | D |
| [9110 §15.5](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.5)：“Except when responding to a HEAD request, the server SHOULD send a representation” | 例外按请求的事实写，没有说“服务器知道时” | S |
| [9112 §6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3)第 1 项：“is always terminated by the first empty line after the header fields” | 双方对边界的读法 | D |

没有条文说明：服务器在读到方法之前就拒绝请求时，这项 MUST 是否适用。

“send” 一词本身不足以决定下面的争议。[9110 §2.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-2.2) 说明，规范用 “generate” 表示只约束创建该元素的一方，用 “send” 则把转发者也包括在内。这组区分针对创建与转发，不是针对“写好了文本”与“真的写到连接上”。支持 H₁-发送的理由是：没有写出的内容，对端与转发者都无从得知，也就没有被发送。

### 4.2 候选

| 候选 | 内容 | 支持 | 反对 | 形式化 | 建议 |
| --- | --- | --- | --- | --- | --- |
| **已知方法** | 服务器已知方法是 HEAD，就不发送内容 | §9.3.2 | 无 | `HFDuplex.AnswersFor` 中方法已定的部分 | **Required** |
| **H₁-发送** | 实际请求是 HEAD，写出的字节就不超过响应头 | §9.3.2 说的是发送；§6.4.1 与 §15.5 的适用条件按请求的事实写 | 服务器可能在不知情时违反 | `FSHead.H1sent`（本阶段新增） | **Admissible** |
| **H₁-生成** | 实际请求是 HEAD，生成的文本就在响应头结束 | 蕴含上一项。一次写完的服务器两者没有差别 | 排除了没有违反 §9.3.2 的执行 | `HSDH1.H1wire`。HF 运行上与 `HSDH1.H1` 等价 | **Unresolved**，见 4.3 |
| **H₀** | 只约束服务器已知的方法 | 接收方无法履行它无从得知的条件 | 没有条文以知情为条件；§15.5 的例外按事实写 | `HFDuplex.AnswersFor` | **Unresolved**，沿用并行候选 |
| **H₂** | 方法未定时一律发送没有正文的响应 | 服务器只凭本地信息就能保证 H₁ | 没有条文要求。4xx 还应当带说明 | 只有可执行性说明 | **Policy** |

`HSDH1.H1sem` 单独不足以成为候选。它允许多出一个空的末块（`HSDH1.head8k_sem`、`HSDH1.head8k_not_wire`），而这违反 9112 §6.3。

用户已裁定 H₁ 是完整 RFC 域的主解释。需要补充裁决的只是：H₁ 指发送的字节，还是生成的文本。

### 4.3 生成与发送的关系

新增的 [`FSHead`](../theories/FSHead.v) 与 [`FSHead21`](../theories/FSHead21.v) 给出：

- `wire_sent`：H₁-生成蕴含 H₁-发送。
- `head8s`：客户端发出 HEAD，服务器只收到两个字节便生成带正文的 408，写出响应头后关闭写方向。它是 HF 的合法运行，在 MUST 与 SHOULD 两级都被 S₀、S₁、S₂ 和两种客户端接纳（`head8s_admitz`）。此后无论怎样继续，正文都不会写出（`head8s_for_good`）。
- `sent_weaker`：它满足 H₁-发送，不满足 H₁-生成。因此包含是真的。
- `sent_counter`：冻结的 SD 2.0 判它失步。`sent21`：无论怎样登记来源与使用，SD 2.1 也判它失步。

**这个 NO 不表示线路上有问题。** 写出的字节、到达的字节和客户端读完的响应完全一致（`head8s_wrote`）。判为失步的原因是 `TRDesync.H_reply` 取**生成文本**的终点作为服务器承诺的边界（HSD-H1-10），而客户端按响应头结束。

[HSD-III-B 第三部分](hs-domain-iii-b3-v1.md)的 HSD-F20 曾推断：这类执行满足只看已发送字节的读法，不满足 H₁-wire，并且应没有失步。前两点得到证明。第三点对冻结的定义不成立，应改为“线路上没有错位，但现有 SD 判为失步”。原有定理与 YES 都没有受影响，因为它们只量化 H₁-生成。

<a id="window"></a>
## 五、HTTP/2 负窗口（FS04）

| 条文 | 强度 |
| --- | --- |
| [9113 §6.9.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9.1)：“Frames with zero length with the END_STREAM flag set (that is, an empty DATA frame) MAY be sent if there is no available space in either flow-control window” | Y |
| [9113 §6.9.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9.2)：“MUST NOT send new flow-controlled frames until it receives WINDOW_UPDATE frames that cause the flow-control window to become positive” | M |

两条都约束 DATA 的发送方。争议在窗口曾因 SETTINGS 变负之后。

| 候选 | 内容 | 支持 | 反对 | 形式化 | 建议 |
| --- | --- | --- | --- | --- | --- |
| **W-字面** | 只有使窗口变正的 WINDOW_UPDATE 才解除禁止 | §6.9.2 的原句 | 若对端用 SETTINGS 恢复窗口，对端没有额度可退，流可能一直停着 | `FSWindow.literal`（本阶段新增） | **Admissible** |
| **W-默认** | 窗口变正即可，无论由什么引起 | §6.9.2 的目的是等到窗口为正。用户曾批准（HF-F115） | 比原句宽 | `HFH2DebtHistory.strict` | **Admissible**，默认 |
| **W-宽松** | 空的结束帧不受负窗口限制 | §6.9.1 的 MAY 没有排除负窗口，“no available space”可以包括负数 | §6.9.2 是专门针对负窗口的 MUST NOT，而空 DATA 帧仍是受流量控制的帧 | `HFH2FlowHistory.history` | **Admissible** |

`FSWindow.three_nested` 证明 W-字面 ⊂ W-默认 ⊂ W-宽松，两处包含都是真的。`FSWindow.literal_apart` 给出第一处的分离：SETTINGS 把窗口降到零以下再恢复，发送方随后发送两个字节。第二处沿用 `HFH2DebtHistory.readings_differ`。

**影响范围很小。** 三者只在流的发送时机上不同，不改变帧的归属或消息边界。现有来源执行域 `HSH2Origin.H2Normal` 不检查流量控制（HSD-H2-05），所以选择哪一项都不改变现有结论。它要等 FS-S4、FS-S5 接入流量控制后才起作用。没有检索到直接讨论这个冲突的勘误或工作组结论。

<a id="h3"></a>
## 六、HTTP/3：收到多少才能响应（FS05）

把“收到请求”拆成五个时刻：

| 时刻 | 相关条文 | 能否作为“可以响应”的起点 |
| --- | --- | --- |
| 流创建 | [9000 §2.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-2.1)、[§3.2](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.2)：创建高编号的流会同时创建同类型的低编号流 | **G-流**，见下 |
| 字节到达 | 9110 §7.5：“after a request is received, even if the request is not yet complete” | **G-字节**，见下 |
| HTTP 层读取 | 没有条文区分到达与读取。[9114 §4.1.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1.1) 的 “processed” 只用于判断能否声明未处理 | **G-读取**，见下 |
| 请求头解码 | 没有条文要求解码后才能发错误响应。[9110 §5.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.3)：“MUST NOT apply a request to the target resource until it receives the entire request header section” 约束的是对资源的应用 | **G-解码**，见下 |
| 应用处理 | [9114 §4.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1)：响应不依赖尚未收到的部分时，可以先于完整请求发送 | 不是起点，是内容约束 |

| 候选 | 支持 | 反对 | 形式化 | 建议 |
| --- | --- | --- | --- | --- |
| **G-流** 流已创建即可 | 9114 §6.1 把每条客户端双向流都用于请求与响应。QUIC 允许在该流上发送 | §7.5 的起点是收到请求。低编号流被连带创建时，客户端可能还没有在上面发送任何内容 | `HYDirect3.zero_cases` 中的 `OpenStream` | **Unresolved** |
| **G-字节** 该流上至少到达一个字节 | §7.5 明确允许请求不完整 | 几个字节是否已算“一个请求”，条文没有说 | 同一定理中的 `RequireInput`，按字节到达判断（`HFYLocal.eligible`） | **Admissible** |
| **G-读取** HTTP 层至少读到一个请求帧 | 便于从连接事件判断 | 没有条文 | `HXMade3.Heard_of`、`TRConn3.Asked_by` | **Policy**。作为 SD 的提取约定可以继续使用，但不能当作合规条件 |
| **G-解码** 解码完请求头才能作答 | 多数响应需要请求内容 | §7.5 与 9114 §4.1 都允许更早 | 没有单独定义 | **Policy** |

另外两项义务不随上面的选择变化，建议归为 **Required**：收齐请求头之前不得把请求应用到资源（9110 §5.3，M）；提前完成的响应不得依赖尚未收到的部分（9114 §4.1，条文以许可的条件写出）。

[HF-X G10](hf-x-g10.md) 的 HF-F345 裁决保持有效。本节与它一致：不完整请求得到独立响应是允许的；流已创建而零字节属于有条件的解释；客户端没有创建的流受 QUIC 状态限制，不在候选之内。

HTTP/2 没有对应问题。流由 HEADERS 打开，不存在零输入的请求流。[9113 §8.1.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.1.1) 也承认在请求完整之前可以生成响应。

<a id="assoc"></a>
## 七、HTTP/2 与 HTTP/3 的事务关联（FS06）

SK-Q6-O1 的规范部分由此移交 FS，登记为 FS-S7。它包含三个不同的问题。

### 7.1 流对应

| 条文 | 强度 |
| --- | --- |
| [9113 §8.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.1)：“A server sends an HTTP response on the same stream as the request” | D |
| [9114 §4.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1)：“on the same stream as the request” | D |
| [9114 §6.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-6.1)：“ensures that the response can be readily correlated with the request” | D |

**A-流**：流号就是请求与响应的关联方式。没有找到其他读法，建议 **Required**。依据没有关键词，但这是消息映射的定义，不是可选建议。

### 7.2 响应从哪里来

| 候选 | 内容 | 支持 | 反对 | 形式化 | 建议 |
| --- | --- | --- | --- | --- | --- |
| **R-语义**（SK-I-B 的 R1） | 流上的响应必须是对该请求正确的响应，允许合法复用 | [9110 §2.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-2.2) 把所发元素的语义纳入合规。[§15](https://www.rfc-editor.org/rfc/rfc9110.html#section-15) 说明状态码 “describes the result of the request”。§3.4 规定服务器对请求作出响应 | “正确”依赖资源语义，HTTP 只规定一部分 | 没有定义。`SKTransaction` 只有单一目录上的具体版本 | **Required**，待形式化 |
| **R-实例**（SK-I-B 的 R2） | 响应必须由该请求的处理实例生成 | “respond to” 可以读成因果关系 | [9111 §4](https://www.rfc-editor.org/rfc/rfc9111.html#section-4) 在条件满足时允许用已有响应满足新请求，还允许合并请求（“multiple incoming requests into a single forward request”）。这些条文针对缓存。处理实例不是规范中的概念 | `TRMade2.Own_source`、`HXMade3.Own_stream` | **Unresolved**，倾向 Policy |

R-实例还有一个结构上的问题。`Own_source` 正是 `TRMade2.own_fine` 与 `TRMade3.own_fine` 的前提。把它写进合规谓词，几乎等于把待证结论写进定义，违反 FS-I-B 的“没有循环假设”。这不是把它排除出规范解释的理由，但裁决时应当知道。

### 7.3 客户端怎样使用

| 候选 | 内容 | 支持 | 反对 | 形式化 | 建议 |
| --- | --- | --- | --- | --- | --- |
| **U-关联** | 客户端把流上的响应解释为该流请求的响应 | [9110 §2.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-2.4)：“A recipient MUST interpret a received protocol element according to the semantics defined for it by this specification”（M），加上 A-流 | 没有专门针对流的 MUST | `TRMade2.By_filing`、`TRMade3.By_stream` | **Required** |
| **U-应用** | 应用只能把响应内容用于该请求 | 无 | HTTP 不规定应用怎样使用内容。[9113 §8.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.1) 还允许客户端随意丢弃响应 | 没有定义 | **Policy** |

`By_filing` 与 `By_stream` 说的是“把某个字节当作哪个请求的响应的一部分”。它们只有按 U-关联理解时才有条文依据，不能延伸到应用层的用途。

### 7.4 HTTP/1.1 的对应

HTTP/1.1 用次序代替流号。客户端有多个未完成请求时，关联义务是 MUST（9112 §9.2）。服务器处理流水线请求时，[9112 §9.3.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.3.2) 要求 “MUST send the corresponding responses in the same order that the requests were received”。R-语义与 R-实例的分歧在三个版本上相同，因为 “corresponding” 也没有说明响应由哪个处理任务生成。

[SK-I-B](sk-i-b.md) 交来三个问题，建议回答如下：

1. 两个目标的表示完全相同而处理任务交换时，R-语义下不违规，R-实例下违规。是否违规取决于对 R-实例的裁决。
2. SD 的“为谁生成”若要对应 R-语义，应取最终响应的组装者，由它承担语义正确与合法复用的证明。取工作任务则对应 R-实例。
3. 同目标交换至少还要加上 Vary 所选的字段、条件请求和缓存指令，才能谈复用合法。

<a id="deps"></a>
## 八、解释之间的依赖（FS07）与候选清单（FS08）

### 8.1 依赖

| 关系 | 状态 |
| --- | --- |
| S₂-决定 ⊆ S₁ ⊆ S₀ | 已证，`HSDInterp.zadmit_mono` |
| S₂-决定 ⊂ S₂-生成 | 已证，`HSDLate.at_weaker`、`HSDLate.late_not_admit` |
| S₂-生成 ⊆ S₂-发送 | 预期成立，没有形式化 |
| H₁-生成 ⊂ H₁-发送 | 已证，`FSHead.sent_weaker` |
| H₁-生成 ⇒ H₁ 的内容部分 | 已证，`HSDWireSem.wire_sem` |
| H₀ 的执行域严格包含 H₁ 的执行域 | 已证，`HSDH1.h1_domain`、`HSDH1.head8_not_h1` |
| 408 与 HEAD 两组互不蕴含 | 已证，`FSHead.axes` |
| W-字面 ⊂ W-默认 ⊂ W-宽松 | 已证，`FSWindow.three_nested` |
| G-解码 ⇒ G-读取 ⇒ G-字节 ⇒ G-流 | 按时刻先后成立，没有形式化 |
| 服务器的 408 选择与客户端的关联选择互相独立 | 前者读服务器事件，后者只读客户端视图（`HSDInterp.client_local`）。完整的独立性归 FS-I-B |
| R-实例与 R-语义 | 互不蕴含：由自己的任务生成的响应也可能内容错误，复用的响应也可能正确。这是论证，不是定理 |
| 选 G-流或 G-字节时，服务器可能不知道方法 | HEAD 问题因此在 HTTP/3 中出现。这是推论，没有形式化 |

同一端点对同一问题只能取一种读法。这是选择上的互斥，不表示执行域不相交，例如 S₂ 的域包含在 S₀ 中。不同端点、不同问题可以自由组合。

<a id="candidates"></a>
### 8.2 正式候选清单

前七组的依据、反对意见与形式化见上文。

| 组 | Required | Admissible | Unresolved | Policy |
| --- | --- | --- | --- | --- |
| 空闲 408，服务器 | 无 | S₀、S₂-生成、S₂-发送 | S₂-决定 | S₁ |
| 408，客户端 | C-关联 | 无 | 无 | C-拒绝 |
| 关闭 | §9.2 与 §9.5 的 SHOULD | 无 | 无 | 408 后必须关闭 |
| HEAD | 已知方法时不发送内容 | H₁-发送 | H₁-生成、H₀ | H₂ |
| 负窗口 | 无 | W-字面、W-默认、W-宽松 | 无 | 无 |
| HTTP/3 作答起点 | §5.3 的应用限制；独立于未收到的部分 | G-字节 | G-流 | G-读取、G-解码 |
| 事务关联 | A-流、R-语义、U-关联 | 无 | R-实例 | U-应用 |

其余登记项不影响本轮的七组，建议先按下表保存，到所属阶段再审查。

| 项 | 分歧 | 依据 | 建议 | 归属 |
| --- | --- | --- | --- | --- |
| HF-Q13 | 代理知道某个 POST 幂等时能否自动重试 | 9110 §9.2.2 对客户端说方法，对代理说请求 | 两种读法都 **Admissible**，影响重复处理 | FS-S9 |
| HF-Q64 | “in parallel” 是否包括乱序但不重叠的处理 | 9112 §9.3.2 | **Unresolved**，现行调度规则较保守 | FS-S2 |
| HSD-H3-G5 | 流结束前能否宣告消息完整 | 9114 §4.1 以流关闭表示消息结束，又建议尽早处理部分消息 | **Unresolved** | FS-S6 |
| HSD-H3-04 | 放弃流后是否还可以读它的字段块 | 9204 §2.2.2.2，D | **Required**，描述性依据，待复核 | FS-S6 |
| HF-Q2、HF-Q7、HF-Q48 | 缓存求值级别、多行 Range、同等具体的媒体范围 | 各报告 | **Admissible**，不影响边界与归属 | 不排期 |
| 伪头部取值检查的级别 | HTTP/2 格式错误的范围 | 9113 §8.3 | **Unresolved**，接入联合执行时再审 | FS-S4 |
| EID 8999 | 设置标识符 0 | 勘误状态 Reported | **Unresolved**，不影响边界 | 不排期 |

<a id="impact"></a>
## 九、下游影响（FS09）

| 裁决 | 影响的问题与定理 | 影响 |
| --- | --- | --- |
| S₂-决定不列入量化 | `HSDVerdict.s2_h1_run`、`HSDStrict.h1_table`、`HSDSd21.s21_safe` | 定理不变，但它们的 YES 不再覆盖任何完整的可接受解释。S₂-生成配不加限制的客户端已是 NO（`HSDLateH1.at_h1_counter`），配拒绝 408 的客户端没有裁决 |
| S₀ 为 Admissible | 408 的全解释结论 | S₀ 在 H₁ 下为 NO（`HSDStrict.h1_table`），所以“对所有解释都安全”不成立。只能给出按解释区分的结论 |
| S₁ 为 Policy | 相关 NO 见证 | 见证保留，标签改为策略 |
| H₁ 指发送的字节 | 同上，以及 SD 2.0、SD 2.1 的 HTTP/1.1 提取 | 现有定义在这一域上给出 NO（`FSHead.sent_counter`）。这时必须先决定响应终点取生成文本还是写出的字节。SD 是冻结定义，改动须单独批准 |
| H₀ 为 Unresolved | `HSDHead.all_counter` | 单独保存。H₀ 下每一格都是 NO |
| 负窗口 | HS-F387、FS-S4、FS-S5 | 现有裁决不变。接入流量控制时按参数传入 |
| G-流的裁决 | HSD-H3-C1、SK-Q6 的 `BL-H3/1` | 接受则零字节作答进入合规域，成为 NO 的候选见证。现有见证的响应缺少 `:status` 的，不能直接使用 |
| R-语义而非 R-实例 | SK-Q6、`TRMade2.own_fine`、`TRMade3.own_fine` | 合规推不出 `Own_source`。合法复用会被 SD 2.1 记为来源不同，需要 SK 判断这是失步还是 SD 应当承认的转移 |
| U-关联为 Required | 同上 | `By_filing`、`By_stream` 可以由合规得到，两项前提去掉一项 |
| DELTA | 客户端、代理、源站的模型接口 | 本阶段不改。FS-I-B 之后，每个实现模型须声明它属于哪一种解释，不能默认 S₂ 或 H₁ |

SK-Q1 与 SK-Q2 的部署裁决不受影响，因为它们使用具体实现的行为，不对规范解释量化。COV-18 中 HAProxy 首请求空闲的 408 对应 S₁，它的可达性仍由 DELTA 回答。

<a id="rulings"></a>
## 十、待用户裁决（FS10）

| 编号 | 问题 | 建议 | 选另一项的后果 |
| --- | --- | --- | --- |
| **D1** | 零字节时发送 408（S₀）是否为合理解释 | 是，Admissible | 若否，408 的全解释结论只需考虑 S₂ 各时刻 |
| **D2** | “只限第一个请求”（S₁）是解释还是策略 | Policy | 若为解释，须找到区分第一个请求的条文 |
| **D3** | S₂ 应在哪个时刻判断 | 生成与发送列为 Admissible，决定时刻列为 Unresolved | 若接受决定时刻，现有 YES 保持为一种完整解释下的结论 |
| **D4** | H₁ 约束发送的字节还是生成的文本 | 发送的字节 | 若取生成的文本，现有 YES 不变，但要说明它比 §9.3.2 强 |
| **D5** | D4 取发送时，SD 的响应终点是否改为写出的字节 | 先登记为义务，在 FS-I-B 单独提出方案 | 若不改，SD 会把线路一致的执行判为失步 |
| **D6** | 方法未知时的 H₀ 是否进入量化 | 保持 Unresolved | 若接受，HTTP/1.1 的每一格都有 NO |
| **D7** | 负窗口的三种读法是否都保留，默认取哪一种 | 都保留，默认不变 | 只留一种不会改变现有裁决 |
| **D8** | HTTP/3 流已创建但零字节时能否响应 | Unresolved；至少一个字节为 Admissible | 若接受，HSD-H3-C1 得到 NO 的候选 |
| **D9** | 规范是否要求响应由该请求的处理实例生成 | 语义正确为 Required，处理实例为 Unresolved | 若要求处理实例，条件定理的来源前提直接成立，但合规谓词接近循环 |
| **D10** | 客户端按流解释响应是否为规范义务 | 是，Required，只到协议关联为止 | 若否，两个版本的使用前提都要由实现证明 |

以下沿用已有裁决，不需要重新决定：`ClientStrict` 与 `CloseOn408` 是策略；H₁ 是主解释，H₀ 并行保留，H₂ 是可执行性研究；HF-F345 对五种情况的区分。

## 十一、证据边界

**已证明**：表中写明定理名的关系。新增三个模块没有公理，也没有修改任何已有定义。

**人工审查**：分类、条文与形式化定义的对应、HF-Q 的归类。它们没有经过机器检查。

**尚未完成**：S₂-发送、R-语义、C-关联没有形式化谓词。G-流与 G-字节只有直连执行上的谓词，没有接入一般的 HTTP/3 执行。`Conforms(v,r,l,i,e)` 与 `Interpretations(v,r,l)` 是 FS-I-B 的工作。

**适用的现实对象**：本文不对任何软件作判断。它决定哪些行为可以称为“合规”，因此决定今后的见证能否说明规范本身的问题。

**可能改变结论的假设**：D3、D4、D9 的裁决直接决定现有 YES 与条件 YES 覆盖哪一部分合规执行。

复核命令：`dune build theories/FSHead.vo theories/FSHead21.vo theories/FSWindow.vo`。
