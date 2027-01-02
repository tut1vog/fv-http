# FS-I-A　HTTP 规范的多种解释：审查与候选清单（FS01–FS10）

**状态：十项裁决 D1 至 D10 已由用户作出，2026-12-31 起生效；D11 至 D14 由用户于 2027-01-01 补充。** 裁决见[第十节](#rulings)，正式清单见[第八节](#candidates)。登记为 [FS-S1](research-goals.md#fs-work)。原有定理与历史裁决记录全部保留，只改写它们在现行解释体系中的适用范围。总裁决不变。

表格的“分类”一栏中，带 D 编号的是正式裁决。没有编号的，或者沿用更早的裁决（已注明），或者仍是审查建议。

**本阶段得到什么**

1. HTTP/1.1 规范判定表里唯一的 YES 建立在两项比条文更强的读法上。一项是在**决定**空闲的时刻判断有没有收到请求，而 [RFC 9110 §7.5](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.5) 说的是响应何时可以**发送**。另一项约束服务器**生成**的 HEAD 响应文本，而 [§9.3.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.2) 说的是**发送**内容。YES 仍然成立，但它的执行域比条文允许的窄。
2. 生成与发送的差别现在有定理。只写出响应头就关闭的服务器满足 §9.3.2 的字面要求，却不在现有 H₁ 域内（`FSHead.sent_weaker`）。冻结的 SD 2.0 与 SD 2.1 都把这次执行判为失步，尽管客户端读到的字节与服务器写出的字节完全相同（`FSHead.sent_counter`、`FSHead21.sent21`）。这推翻了 HSD-F20 中“应没有失步”的推断。
3. HTTP/2 负窗口有三种读法，不是两种。条文只提到 WINDOW_UPDATE，默认读法还允许 SETTINGS 使窗口恢复。三者严格嵌套（`FSWindow.three_nested`）。
4. 事务关联中，HTTP/1.1 的客户端义务有 MUST，HTTP/2 与 HTTP/3 只有描述性条文。三个版本都没有找到要求“由该请求的处理实例生成响应”的条文。

[十项裁决](#rulings)决定以上各点进入哪一类。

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

| 候选 | 内容 | 支持 | 反对 | 形式化 | 分类 |
| --- | --- | --- | --- | --- | --- |
| **S₀** | 任何一次等待都可以 | 408 的定义在零字节时也成立。没有条文写 MUST NOT。9112 §9.2 专门规定了客户端没有请求时收到数据的处理，说明这种情况在规范的考虑之内 | §7.5 与 §3.4 都以“有请求”为起点。§9.5 给超时者的建议是关闭，不是作答 | `HSDInterp.ZAny` | **Admissible**（D1） |
| **S₁** | 只在连接的第一个请求之前可以 | 有实现这样做，见 3.5 | 没有条文区分第一个请求与后续请求 | `HSDInterp.ZFirst` | **Policy**（D2） |
| **S₂-决定** | 决定空闲时没有收到任何字节，就不得作答 | 可以保证 408 与一个已开始到达的请求对应 | §7.5 说的是**发送**的时刻。决定之后、发送之前到达的请求也满足 §7.5，这种读法却排除它 | `HSDInterp.ZNone` | **Unresolved**（D3） |
| **S₂-生成** | 生成 408 时没有未处理的字节，就不得作答 | 比上一项更接近 §7.5 | 仍然不是发送的时刻 | `HSDLate.ZRuleAt` 取 `ZNone` | **Admissible**（D3） |
| **S₂-发送** | 写出 408 的第一个字节时没有收到过该请求的字节，就不得写出 | 最贴近 §7.5 的字面 | 与上一项的差别只在生成与写出之间。§7.5 没有关键词，把它读成禁止仍是解释 | 没有定义 | **Admissible**（D3），待形式化 |

已证的关系：S₂-决定 ⊆ S₁ ⊆ S₀（`HSDInterp.zadmit_mono`）；S₂-决定 ⊆ S₂-生成（`HSDLate.at_weaker`），且包含是真的（`HSDLate.late_admit_at`、`HSDLate.late_not_admit`）。

S₂ 的执行域包含在 S₀ 中，所以按 S₂ 行事的服务器在 S₀ 下也合规。它们是对同一问题的两种读法，判断一个端点时只能取其中一种。两者并列，不选主次。

D3 的理由：发送时刻有最直接的条文依据；生成时刻是合理的读法；决定时刻是更严格的候选，依据不足以进入正式的解释量化。

### 3.3 客户端：恰有一个未完成请求时收到 408

§9.2 的 MUST 只写了多个未完成请求和没有未完成请求两种情况。恰有一个时，条文没有明说。

| 候选 | 内容 | 依据 | 形式化 | 分类 |
| --- | --- | --- | --- | --- |
| **C-关联** | 把 408 当作该请求的响应 | §9.2 第一段“it relies on the order of response arrival to correspond exactly to the order in which requests are made”（D）。§15.5.9 允许重发，也以这种关联为前提（Y） | `Lax` | **Required**，描述性依据 |
| **C-拒绝** | 恰有一个时拒收 408 | 没有条文。客户端从连接上分不出 408 是不是在自己的请求到达之前决定的 | `HSDInterp.ClientStrict` | **Policy**，沿用 2026-12-30 的裁决 |

C-关联在形式化中只是“不加限制”。它没有写成独立的客户端谓词，这是 FS-I-B 的工作。

### 3.4 关闭

| 候选 | 依据 | 形式化 | 分类 |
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

| 候选 | 内容 | 支持 | 反对 | 形式化 | 分类 |
| --- | --- | --- | --- | --- | --- |
| **已知方法** | 服务器已知方法是 HEAD，就不发送内容 | §9.3.2 | 无 | `HFDuplex.AnswersFor` 中方法已定的部分 | **Required** |
| **H₁-发送** | 实际请求是 HEAD，写出的字节就不超过响应头 | §9.3.2 说的是发送；§6.4.1 与 §15.5 的适用条件按请求的事实写 | 服务器可能在不知情时违反 | `FSHead.H1sent`（本阶段新增） | **主解释**（D4），进入量化 |
| **H₁-生成** | 实际请求是 HEAD，生成的文本就在响应头结束 | 蕴含上一项。一次写完的服务器两者没有差别 | 排除了没有违反 §9.3.2 的执行 | `HSDH1.H1wire`。HF 运行上与 `HSDH1.H1` 等价 | **Unresolved**（D4），见 4.3 |
| **H₀** | 只约束服务器已知的方法 | 接收方无法履行它无从得知的条件 | 没有条文以知情为条件；§15.5 的例外按事实写 | `HFDuplex.AnswersFor` | **Unresolved**（D6），保留为独立的执行域 |
| **H₂** | 方法未定时一律发送没有正文的响应 | 服务器只凭本地信息就能保证 H₁ | 没有条文要求。4xx 还应当带说明 | 只有可执行性说明 | **Policy** |

`HSDH1.H1sem` 单独不足以成为候选。它允许多出一个空的末块（`HSDH1.head8k_sem`、`HSDH1.head8k_not_wire`），而这违反 9112 §6.3。

用户此前已裁定 H₁ 是完整 RFC 域的主解释。D4 进一步裁定：H₁ 指**发送的字节**。`FSHead.H1sent` 是主解释的形式化依据。`HSDH1.H1wire` 保留历史名称，但它约束的是**生成的文本**，不能用它来维持原来的 YES。

### 4.3 生成与发送的关系

新增的 [`FSHead`](../theories/FSHead.v) 与 [`FSHead21`](../theories/FSHead21.v) 给出：

- `wire_sent`：H₁-生成蕴含 H₁-发送。
- `head8s`：客户端发出 HEAD，服务器只收到两个字节便生成带正文的 408，写出响应头后关闭写方向。它是 HF 的合法运行，在 MUST 与 SHOULD 两级都被 S₀、S₁、S₂ 和两种客户端接纳（`head8s_admitz`）。此后无论怎样继续，正文都不会写出（`head8s_for_good`）。
- `sent_weaker`：它满足 H₁-发送，不满足 H₁-生成。因此包含是真的。
- `sent_counter`：冻结的 SD 2.0 判它失步。`sent21`：无论怎样登记来源与使用，SD 2.1 也判它失步。

**这个 NO 不表示线路上有问题。** 写出的字节、到达的字节和客户端读完的响应完全一致（`head8s_wrote`）。判为失步的原因是 `TRDesync.H_reply` 取**生成文本**的终点作为服务器承诺的边界（HSD-H1-10），而客户端按响应头结束。

[HSD-III-B 第三部分](hs-domain-iii-b3-v1.md)的 HSD-F20 曾推断：这类执行满足只看已发送字节的读法，不满足 H₁-wire，并且应没有失步。前两点得到证明。第三点对冻结的定义不成立，应改为“线路上没有错位，但现有 SD 判为失步”。原有定理没有受影响，因为它们只量化 H₁-生成。它们的 YES 因此属于历史限定域，见[第九节](#h1-status)。

<a id="window"></a>
## 五、HTTP/2 负窗口（FS04）

| 条文 | 强度 |
| --- | --- |
| [9113 §6.9.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9.1)：“Frames with zero length with the END_STREAM flag set (that is, an empty DATA frame) MAY be sent if there is no available space in either flow-control window” | Y |
| [9113 §6.9.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9.2)：“MUST NOT send new flow-controlled frames until it receives WINDOW_UPDATE frames that cause the flow-control window to become positive” | M |

两条都约束 DATA 的发送方。争议在窗口曾因 SETTINGS 变负之后。

| 候选 | 内容 | 支持 | 反对 | 形式化 | 分类 |
| --- | --- | --- | --- | --- | --- |
| **W-字面** | 只有该窗口自己收到的、使它为正的 WINDOW_UPDATE 才解除禁止 | §6.9.2 的原句 | 若对端用 SETTINGS 恢复窗口，对端没有额度可退，流可能一直停着 | `FSWindow.literal`（本阶段新增） | **Admissible**（D7） |
| **W-默认** | 窗口变正即可，无论由什么引起 | §6.9.2 的目的是等到窗口为正。用户曾批准（HF-F115） | 比原句宽 | `HFH2DebtHistory.strict` | **Admissible**（D7），工程默认值 |
| **W-宽松** | 空的结束帧不受负窗口限制 | §6.9.1 的 MAY 没有排除负窗口，“no available space”可以包括负数 | §6.9.2 是专门针对负窗口的 MUST NOT，而空 DATA 帧仍是受流量控制的帧 | `HFH2FlowHistory.history` | **Admissible**（D7） |

`FSWindow.three_nested` 证明 W-字面 ⊂ W-默认 ⊂ W-宽松，两处包含都是真的。`FSWindow.literal_apart` 给出第一处的分离：SETTINGS 把窗口降到零以下再恢复，发送方随后发送两个字节。第二处沿用 `HFH2DebtHistory.readings_differ`。

**限制属于哪一个窗口（FS-F01）。** 本文第一版的 W-字面没有核对 WINDOW_UPDATE 的流号，其他流或连接的更新也会解除本流的限制。这是定义错误，已经修正。现在：

- 其他流的更新、连接级更新都不解除本流的限制（`FSWindow.other_update`、`FSWindow.connection_update`）。
- 受限的流在收到自己的 WINDOW_UPDATE 之前不发送任何 DATA（`FSWindow.literal_waits`）。
- SETTINGS 恢复窗口之后，流 3 的更新与连接级更新都不能让流 1 继续发送，流 1 自己的更新可以（`FSWindow.others_apart`）。W-默认在三种情形下都允许发送。

**窗口已经为正时，同流的更新是否算数。** 原句是 “receives WINDOW_UPDATE frames that cause the flow-control window to become positive”。若 SETTINGS 已使窗口为正，之后才到的同流更新并没有“使”窗口变正。

- **W-字面取的答案是算数**：发送方已经收到该窗口的 WINDOW_UPDATE，并且窗口在更新之后为正。理由是此时原句要求等待的帧与要求达到的状态都已具备。
- 另一答案要求该更新本身把窗口从不为正变为正，形式化为 `FSWindow.caused`。按这种读法，窗口在再次降到零或零以下之前，任何更新都不能解除限制。它严格窄于 W-字面（`FSWindow.caused_literal`、`FSWindow.caused_apart`）。

**`caused` 暂列为 Unresolved**（用户 2026-12-31 复验时裁决）。它的形式化结果保留；D7 的三个正式候选不变，W-默认仍是工程默认值。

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

| 候选 | 支持 | 反对 | 形式化 | 分类 |
| --- | --- | --- | --- | --- |
| **G-流** 流已创建即可 | 9114 §6.1 把每条客户端双向流都用于请求与响应。QUIC 允许在该流上发送 | §7.5 的起点是收到请求。低编号流被连带创建时，客户端可能还没有在上面发送任何内容 | `HYDirect3.zero_cases` 中的 `OpenStream` | **Unresolved**（D8） |
| **G-字节** 该流上至少到达一个字节 | §7.5 明确允许请求不完整 | 几个字节是否已算“一个请求”，条文没有说 | 同一定理中的 `RequireInput`，按字节到达判断（`HFYLocal.eligible`） | **Admissible**（D8） |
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

<a id="sources"></a>
### 7.2 响应从哪里来

| 候选 | 内容 | 支持 | 反对 | 形式化 | 分类 |
| --- | --- | --- | --- | --- | --- |
| **R-语义**（SK-I-B 的 R1） | 流上的响应必须是对该请求正确的响应，允许合法复用 | [9110 §2.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-2.2) 把所发元素的语义纳入合规。[§15](https://www.rfc-editor.org/rfc/rfc9110.html#section-15) 说明状态码 “describes the result of the request”。§3.4 规定服务器对请求作出响应 | “正确”依赖资源语义，HTTP 只规定一部分 | 没有定义。`SKTransaction` 只有单一目录上的具体版本 | **Required**（D9），只限规范实际规定的语义，待形式化 |
| **R-实例**（SK-I-B 的 R2） | 响应必须由该请求的处理实例生成 | “respond to” 可以读成因果关系 | [9111 §4](https://www.rfc-editor.org/rfc/rfc9111.html#section-4) 在条件满足时允许用已有响应满足新请求，还允许合并请求（“multiple incoming requests into a single forward request”）。这些条文针对缓存。处理实例不是规范中的概念 | `TRMade2.Own_source`、`HXMade3.Own_stream` | **Unresolved**（D9），不进入一般合规 |

**三项不同的性质（D9、FS-F03）：**

| 性质 | 内容 | 现状 |
| --- | --- | --- |
| 语义正确 | 响应符合该请求的 HTTP 语义 | **Required**，只限规范实际规定的部分。资源自身的业务含义不在内 |
| 合法的处理或复用关系 | 响应与当前事务之间有规范允许的关系，例如缓存命中或合并请求 | 由 FS-S7 继续形式化 |
| 独立生成 | 响应的全部内容都由当前请求的处理实例生成 | **Unresolved**，不进入一般合规 |

讨论复用时还要分开三件事：响应的**内容**最初由谁产生，**本次响应**由谁生成，**本次事务**由谁授权、归谁所有。缓存命中时，内容来自更早的事务，本次响应却可以由当前请求的处理过程生成。SD 2.1 的来源登记记录其中哪一项，要对照现有接口与各实现的登记方式才能确定。

R-实例还有一个结构上的问题。`Own_source` 正是 `TRMade2.own_fine` 与 `TRMade3.own_fine` 的前提。把它写进合规谓词，几乎等于把待证结论写进定义，违反 FS-I-B 的“没有循环假设”。这不是把它归为 Unresolved 的理由，理由是条文依据不足。

<a id="uses"></a>
### 7.3 客户端怎样使用

| 候选 | 内容 | 支持 | 反对 | 形式化 | 分类 |
| --- | --- | --- | --- | --- | --- |
| **U-关联** | 客户端把流上的响应解释为该流请求的响应 | [9110 §2.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-2.4)：“A recipient MUST interpret a received protocol element according to the semantics defined for it by this specification”（M），加上 A-流 | 没有专门针对流的 MUST | `TRMade2.By_filing`、`TRMade3.By_stream` 中与协议关联相应的部分，对应关系待证 | **Required**（D10），不包括应用层用途 |
| **U-应用** | 应用只能把响应内容用于该请求 | 无 | HTTP 不规定应用怎样使用内容。[9113 §8.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.1) 还允许客户端随意丢弃响应 | 没有定义 | **Policy** |

**§2.4 的例外（FS-F02）。** 上面引用的 MUST 带有例外：“unless the recipient has determined (through experience or configuration) that the sender incorrectly implements what is implied by those semantics”。这项例外针对已知实现有误的发送方。它允许接收方不按通常的语义解释该元素，但没有允许客户端任意把响应改配给另一个请求。因此 U-关联的准确内容是：没有作出这种判断的客户端，必须把流上的响应解释为该流请求的响应。使用例外的执行要单独标明，不能默认排除，也不能当作普通的合规执行。

客户端一侧要分开三件事：

| 事项 | 含义 | 规范是否约束 |
| --- | --- | --- |
| 流关联 | 把响应消息认作哪个请求的响应 | 是，U-关联，受上述例外限制 |
| 内容使用 | HTTP 层把收到的字节当作哪个响应的内容来读取、交付或丢弃 | 只在解释消息所需的范围内。允许丢弃 |
| 应用层用途 | 应用拿到内容之后用来做什么 | 否 |

`By_filing` 与 `By_stream` 说的是“把某个字节当作哪个请求的响应的一部分”。**它们有哪一部分可以由协议关联义务推出，是待证明的规范对应义务，归 FS-S7。** 在证明之前，两项前提仍然是端点前提，没有被消除。

### 7.4 HTTP/1.1 的对应

HTTP/1.1 用次序代替流号。客户端有多个未完成请求时，关联义务是 MUST（9112 §9.2）。服务器处理流水线请求时，[9112 §9.3.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.3.2) 要求 “MUST send the corresponding responses in the same order that the requests were received”。R-语义与 R-实例的分歧在三个版本上相同，因为 “corresponding” 也没有说明响应由哪个处理任务生成。

[SK-I-B](sk-i-b.md) 交来三个问题，建议回答如下：

1. 两个目标的表示完全相同而处理任务交换时，R-语义下不违规，R-实例下违规。R-实例现为 Unresolved，所以现行分类不把这种交换判为违规。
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

前七组的依据、反对意见与形式化见上文。后补的 D11 见 [FS-IV](fs-iv.md#ruling)，D12 见 [FS-VI-A](fs-vi-a.md#goaway)，D13 与 D14 见 [FS-VI-B](fs-vi-b.md)。

| 组 | Required | Admissible | Unresolved | Policy |
| --- | --- | --- | --- | --- |
| 空闲 408，服务器（D1、D2、D3） | 无 | S₀、S₂-生成、S₂-发送 | S₂-决定 | S₁ |
| 408，客户端 | C-关联 | 无 | 无 | C-拒绝 |
| 关闭 | §9.2 与 §9.5 的 SHOULD | 无 | 无 | 408 后必须关闭 |
| HEAD（D4、D6） | 已知方法时不发送内容 | H₁-发送，主解释 | H₁-生成、H₀ | H₂ |
| HTTP/1.1 提前响应（D11，后补） | 无 | 独立于未到达的内容，主解释 | 无 | 无 |
| HTTP/2 推送与 GOAWAY（D12，后补） | 收到 GOAWAY 后不得打开新的流 | `ByPromise`，主解释；`ByHeaders` | 无 | 无 |
| HTTP/3 推送流与承诺的发送顺序（D14，后补） | 无 | 无 | 须先发承诺；可以先发推送流 | 无 |
| 负窗口（D7） | 无 | W-字面、W-默认（工程默认值）、W-宽松 | `caused`：更新本身须使窗口变正，见[第五节](#window) | 无 |
| HTTP/3 作答起点（D8） | §5.3 的应用限制；独立于未收到的部分 | G-字节 | G-流 | G-读取、G-解码 |
| 事务关联（D9、D10） | A-流；R-语义，限规范实际规定的部分；U-关联，限协议关联 | 无 | R-实例 | U-应用 |

其余登记项不影响本轮的七组，先按下表保存，到所属阶段再审查。它们不在十项裁决之内，分类仍是建议。

| 项 | 分歧 | 依据 | 建议 | 归属 |
| --- | --- | --- | --- | --- |
| HF-Q13 | 代理知道某个 POST 幂等时能否自动重试 | 9110 §9.2.2 对客户端说方法，对代理说请求 | 两种读法都 **Admissible**，影响重复处理 | FS-S9 |
| HF-Q64 | “in parallel” 是否包括乱序但不重叠的处理 | 9112 §9.3.2 | **Unresolved**，现行调度规则较保守 | FS-S2 |
| HSD-H3-G5 | 流结束前能否宣告消息完整 | 9114 §4.1 以流关闭表示消息结束，又建议尽早处理部分消息 | **Required**，已裁决（2027-01-01）：宣告时写方已结束该流，并且全部内容已读到（`FSH3Done.Read_out`）。这是联合执行上的义务，读方不能单凭本地状态判断；`Prompted` 是实现策略。见 [FS-III-B](fs-iii-b.md#g5) | FS-S6 |
| HSD-H3-04 | 放弃流后是否还可以读它的字段块 | 9204 §2.2.2.2，D | **Required**，描述性依据，待复核 | FS-S6 |
| HF-Q2、HF-Q7、HF-Q48 | 缓存求值级别、多行 Range、同等具体的媒体范围 | 各报告 | **Admissible**，不影响边界与归属 | 不排期 |
| 伪头部取值检查的级别 | HTTP/2 格式错误的范围 | 9113 §8.3 | **Unresolved**，接入联合执行时再审 | FS-S4 |
| EID 8999 | 设置标识符 0 | 勘误状态 Reported | **Unresolved**，不影响边界 | 不排期 |

<a id="impact"></a>
## 九、下游影响（FS09）

| 裁决 | 影响的问题与定理 | 影响 |
| --- | --- | --- |
| S₂-决定不列入量化 | `HSDVerdict.s2_h1_run`、`HSDStrict.h1_table`、`HSDSd21.s21_safe` | 定理不变，归为“特定附加约束下的安全定理”。它们的 YES 不覆盖任何一种正式认可的服务器解释。S₂-生成配不加限制的客户端已是 NO（`HSDLateH1.at_h1_counter`），配拒绝 408 的客户端没有裁决 |
| S₀ 为 Admissible | 408 的全解释结论 | S₀ 在 H₁ 下为 NO（`HSDStrict.h1_table`），所以“对所有解释都安全”不成立。只能给出按解释区分的结论 |
| S₁ 为 Policy | 相关 NO 见证 | 见证保留，标签改为策略 |
| H₁ 指发送的字节 | 同上，以及 SD 2.0、SD 2.1 的 HTTP/1.1 提取 | 现有定义在这一域上给出 NO（`FSHead.sent_counter`）。响应终点取什么归 [FS-S10-A](research-goals.md#fs-s10-a)。SD 是冻结定义，暂不修改 |
| H₀ 为 Unresolved | `HSDHead.all_counter` | 保留为独立的执行域。H₀ 下每一格都是 NO |
| 负窗口 | HS-F387、FS-S4、FS-S5 | 现有裁决不变。接入流量控制时按参数传入 |
| G-流为 Unresolved | HSD-H3-C1、SK-Q6 的 `BL-H3/1` | 现为 Unresolved，零字节作答不进入正式量化，单独检查影响。现有见证的响应缺少 `:status` 的，不能直接使用 |
| R-语义为 Required，R-实例为 Unresolved | SK-Q6、`TRMade2.own_fine`、`TRMade3.own_fine` | 不能用一般合规作为 `Own_source` 的依据。合法复用是否会被 SD 2.1 判为来源不同，是**待验证的风险**：取决于来源登记的是内容的原始生产者，还是本次响应的生成与授权关系。在 FS-S7 证明这层关系之前，不认定合法复用必然造成误判 |
| U-关联为 Required | 同上 | `By_filing`、`By_stream` 与协议关联义务的对应是待证明的义务，归 FS-S7。两项端点前提现在都保留 |
| DELTA | 客户端、代理、源站的模型接口 | 本阶段不改。FS-I-B 之后，每个实现模型须声明它属于哪一种解释，不能默认 S₂ 或 H₁ |

<a id="h1-status"></a>
### HTTP/1.1 结论的三类（FS-F05）

| 执行域 | 当前结论 | 依据 |
| --- | --- | --- |
| S₂-决定 + H₁-生成，SD 2.0 | YES，历史限定域 | `HSDVerdict.s2_h1_run` |
| 同一执行域，SD 2.1 | 有条件 YES | `HSDSd21.s21_safe`，另需 `Made_in_turn` 与 `Used_as_filed` |
| 正式认可的 RFC 多解释执行域 | 原 YES 无法推广，需重新判定 | FS-I-B 建立执行域之后再判定 |

第三类中，S₀ 已有 NO（见上表），所以“对所有解释都安全”不成立。需要重新判定的是每一种解释自身的结论，尤其是 S₂-生成与 S₂-发送配 H₁-发送。

**单独列出的一项 NO。** 执行 `FSHead.head8s` 满足主解释 H₁-发送。冻结的 SD 2.0 与 SD 2.1 都判它失步（`FSHead.sent_counter`、`FSHead21.sent21`）。原因是冻结的 SD 用**生成文本**的终点作为服务器承诺的响应边界，而服务器在写出响应头后就关闭了，正文从未写出。写出的字节、到达的字节与客户端读完的响应完全一致。

这项 NO 说明的是现有 SD 的响应终点与主解释不相容，**不能表述为 HTTP/1.1 协议本身存在失步缺陷**。终点应当怎样取，由 FS-S10-A 审查。

SK-Q1 与 SK-Q2 的部署裁决不受影响，因为它们使用具体实现的行为，不对规范解释量化。COV-18 中 HAProxy 首请求空闲的 408 对应 S₁，它的可达性仍由 DELTA 回答。

<a id="rulings"></a>
## 十、十项裁决（FS10）

用户于 2026-12-31 完成交叉评审，以下裁决生效。

| 编号 | 问题 | 裁决 | 理由与限制 |
| --- | --- | --- | --- |
| **D1** | 零字节时发送 408（S₀） | Admissible | 见 3.2 |
| **D2** | “只限第一个请求”（S₁） | Policy | 没有条文区分第一个请求 |
| **D3** | S₂ 的判断时刻 | 生成、发送为 Admissible；决定为 Unresolved | 发送的条文依据最直接，生成是合理读法。决定时刻更严，依据不足以进入正式量化。`HSDVerdict.s2_h1_run` 继续有效，归为“特定附加约束下的安全定理” |
| **D4** | H₁ 约束什么 | H₁-发送为主解释；H₁-生成为 Unresolved | 接受 H₁-生成的执行域真包含于 H₁-发送的执行域（`FSHead.sent_weaker`）。`H1wire` 只保留历史名称 |
| **D5** | SD 的响应终点 | 登记为 P0 义务 [FS-S10-A](research-goals.md#fs-s10-a) | 裁决时：暂不修改 SD 2.1，也不启动 SD 2.2。2026-12-31 后续裁决：采纳 [FS-S10-A](fs-s10-a.md) 的三层方案，启动 SD 2.2 候选版本 [FS-S10-B](fs-s10-b.md)，SD 2.1 保持冻结 |
| **D6** | 方法未知时的 H₀ | Unresolved | 保留为独立的执行域 |
| **D7** | 负窗口的三种读法 | 三种都保留，W-默认仍是工程默认值 | 以 FS-F01 修正 W-字面的形式化为条件，已修正，见[第五节](#window)。复验时补充：更窄的 `caused` 暂列为 Unresolved，不改变这三种候选 |
| **D8** | HTTP/3 作答起点 | G-流为 Unresolved；G-字节为 Admissible | 见[第六节](#h3) |
| **D9** | 响应的来源 | R-语义为 Required；R-实例为 Unresolved | R-语义只限规范实际规定的语义。三项性质的区分见 [7.2](#sources) |
| **D10** | 客户端按流关联响应 | 协议层的关联为 Required | 不包括应用层用途，并受 9110 §2.4 的例外限制，见 [7.3](#uses) |
| <a id="d11"></a>**D11** | HTTP/1.1 服务器提前作答时，未到达的内容能否影响响应决定（2027-01-01 补充裁决） | 不应影响：Admissible，主解释 | 不是条文明文的 Required。已到达而没有读取的内容可以影响。它是对服务器全部执行的义务，较宽的 `FSInterp.Conf` 保留，两个执行域的用法见 [FS-IV](fs-iv.md#scope) |
| <a id="d12"></a>**D12** | HTTP/2 收到 GOAWAY 之后“不得打开新的流”，推送流何时算打开（2027-01-01 补充裁决） | 规则本身为 Required。`ByPromise`（发出承诺）为 Admissible，主解释；`ByHeaders`（发出首个 HEADERS）为 Admissible，备选解释 | 前者依据 RFC 9113 §8.4.1 与 GOAWAY 的目的，后者依据 §5.1 的用词。不影响安全判定，见 [FS-VI-A](fs-vi-a.md#goaway) |
| <a id="d13"></a>**D13** | SD 2.3 中，被承诺的请求须在什么时刻之前存在（2027-01-01 补充裁决） | 客户端使用响应之前（`RUse`），2027-01-02 随 [SD 2.3](sd2-3.md) 正式采用 | RFC 没有规定，属于安全定义的选择。`RTold` 保留为客户端的更强保证，`RSend` 保留为发送顺序的对照，`RMake` 不采用，`REver`（事后补上也算）拒绝。HTTP/2 的切换见 [FS-VI-C](fs-vi-c.md#h2)。见 [FS-VI-B](fs-vi-b.md#when) |
| <a id="d14"></a>**D14** | HTTP/3 服务器能否先发送推送流，再发送对应的承诺（F-H3-5，2027-01-01 补充裁决） | 必须先发承诺：Unresolved。明确可以先发推送流：Unresolved | 推送流的数据可以先于承诺到达，RFC 9114 §4.6 明确支持，这一点没有争议。`PromiseFirst` 为较严格的研究域，`AnyOrder` 为较宽的研究域。不阻塞 SD 2.3，引用规则见 [FS-VI-B](fs-vi-b.md#order) |

以下沿用已有裁决，不需要重新决定：`ClientStrict` 与 `CloseOn408` 是策略；H₁ 是主解释，H₀ 并行保留，H₂ 是可执行性研究；HF-F345 对五种情况的区分。

## 十一、证据边界

**已证明**：表中写明定理名的关系。新增三个模块没有公理，也没有修改任何已有定义。

**用户裁决**：D1 至 D14。

**人工审查**：其余分类、条文与形式化定义的对应、HF-Q 的归类。它们没有经过机器检查。

**尚未完成**：S₂-发送、R-语义、C-关联没有形式化谓词。G-流与 G-字节只有直连执行上的谓词，没有接入一般的 HTTP/3 执行。`Conforms(v,r,l,i,e)` 与 `Interpretations(v,r,l)` 是 FS-I-B 的工作。

**适用的现实对象**：本文不对任何软件作判断。它决定哪些行为可以称为“合规”，因此决定今后的见证能否说明规范本身的问题。

**可能改变结论的假设**：D3、D4、D9 的裁决决定现有 YES 与条件 YES 覆盖哪一部分合规执行。今后若找到新的条文依据而改动这三项，适用范围随之改变，定理本身不变。

复核命令：`dune build theories/FSHead.vo theories/FSHead21.vo theories/FSWindow.vo`。
