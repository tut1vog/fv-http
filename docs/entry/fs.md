<!-- entry results-main 2020 -->

- **HTTP 规范的多种解释（FS-I-A，十项裁决已生效）。** 空闲 408 以响应的生成或发送时刻判断，HEAD 的主解释约束发送的字节。 在 HEAD 请求上，“生成的响应文本没有正文”严格强于“写出的字节没有正文”（`FSHead.sent_weaker`）。两者之间有一次执行：服务器生成带正文的 408，写出响应头后关闭。它写出的字节与客户端读到的字节一致，冻结的 SD 2.0 与 SD 2.1 却都判为失步（`FSHead.sent_counter`、`FSHead21.sent21`），因为定义取生成文本的终点。这说明定义与主解释不相容，不说明 HTTP/1.1 协议本身存在失步缺陷。原有 HTTP/1.1 的 YES 属于历史限定域，正式认可的多解释执行域需要重新判定，见[三类结论](fs-i-a.md#h1-status)。HTTP/2 负窗口有三种严格嵌套的读法（`FSWindow.three_nested`）。其中字面读法只认该窗口自己的 WINDOW_UPDATE（`FSWindow.others_apart`）。见[审查、裁决与候选清单](fs-i-a.md)。

<!-- entry results-proved 2146 -->
### 生成的文本与发送的字节：`FSHead.wire_sent`、`FSHead.sent_weaker`、`FSHead.axes`

任一轨迹上，H₁-wire 推出“写出的字节不超过 HEAD 响应的响应头”（`wire_sent`），反向不成立（`sent_weaker`）。空闲 408 的 S₂ 与 HEAD 的 H₁ 互不蕴含，MUST 与 SHOULD 两级都如此（`axes`）。

<!-- entry theorems-lines 4518 -->
## 规范解释之间的关系（FS-I-A）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSHead.wire_sent` | 生成文本的约束推出发送字节的约束 | 任意轨迹 |
| `FSHead.head8s_for_good` | 见证的任何延续都不再写出正文 | HF 运行 |
| `FSHead.sent_counter` | 只约束发送字节时，SD 2.0 判出一次失步，而两端字节一致 | 两级、全部空闲 408 与客户端解释 |
| `FSHead21.sent21`、`FSHead21.sent21_some` | 同一次执行在 SD 2.1 下也是失步，与来源和使用的登记无关；这样的登记存在 | 登记投影为该执行 |
| `FSHead.axes` | S₂ 与 H₁ 互不蕴含 | 两级 |
| `FSWindow.literal_strict`、`FSWindow.literal_apart` | 只认 WINDOW_UPDATE 的读法严格窄于默认读法 | 固定活动流的一段历史 |
| `FSWindow.literal_waits`、`FSWindow.other_update` | 受限的流在收到自己的 WINDOW_UPDATE 之前不发送 DATA，其他流与连接的更新不解除限制 | 同上 |
| `FSWindow.others_apart` | SETTINGS 恢复窗口后，三种更新中只有同流的更新使字面读法放行 | 一段具体历史 |
| `FSWindow.caused_literal`、`FSWindow.caused_apart` | 要求更新本身使窗口变正的读法严格窄于字面读法 | 同上 |
| `FSWindow.three_nested` | 负窗口三种读法严格嵌套 | 同上 |

<!-- entry limitations-scope 4205 -->
- **规范解释的分类（FS-I-A）**：分类来自人工审查与用户裁决，机器只检查写明定理名的关系。以发送时刻判断的 S₂ 已在 FS-I-B 中形式化（`FSInterp.IdleStep`），响应的语义正确性还没有形式化谓词。只约束发送字节的 H₁ 与现有 SD 的响应终点不相容，冻结定义暂不修改，由 [FS-S10-A](research-goals.md#fs-s10-a) 审查。`By_filing`、`By_stream` 有哪一部分可由协议关联义务推出还没有证明，仍是端点前提。合法复用是否会被 SD 2.1 判为来源不同，是待验证的风险。见 [`fs-i-a.md`](fs-i-a.md)。

<!-- entry roadmap-done 2808 -->
| FS-I-A：规范多种解释的审查 | 盘点、七组候选的条文依据与正式分类、解释间关系的证明、十项已生效的裁决；下一步是 FS-I-B | [报告](fs-i-a.md) |

<!-- entry architecture-relations 7838 -->
| HF-X 执行 → HEAD 响应的发送约束 | 比较生成文本与已写出字节 | `theories/FSHead.v`、`theories/FSHead21.v` | 不修改 SD 定义 |

<!-- entry guide-paths 9253 -->
- 想知道哪些行为能称为“合规”、每种规范解释依据哪条原文：读 [`fs-i-a.md`](fs-i-a.md)，先看第八节的候选清单，再看第十节的裁决。
- 想知道 HTTP/1.1 现有的 YES 与 NO 各自适用于哪种执行：读 [`fs-i-a.md` 的三类结论](fs-i-a.md#h1-status)。

<!-- entry results-main 2025 -->
- **HTTP/1.1 的多解释合规语义（FS-I-B）。** 客户端、服务器、字节传递和联合的 HEAD 义务分开定义，合起来与 HF 的执行恰好相同（`FSLocal.run_ends`）。160 种解释组合都有完整的交换。带配置的执行之间包含关系已完全确定（`FSApart.conf_exact`）；只看行为时，两端等级不变，各种读法之间的次序仍然精确（`FSApart.runs_exact`）。允许全部合法登记时，每种组合下都有 SD 2.1 失步（`FSUse.never_all21`），原因是登记可以写错，不是 RFC 的缺陷。历史 24 格与 S₂-生成是其中的特例。“对实际的 HEAD 请求没有发送内容”不能只由服务器自己的事件判断（`FSApart.head_not_local`）。见[报告](fs-i-b.md)。

<!-- entry results-proved 2147 -->
### 多解释合规：`FSInterp.conf_run`、`FSApart.conf_exact`、`FSUse.all_formal`

每一端各自选择解释。S₂ 的三个时刻严格嵌套：决定 ⊂ 生成 ⊂ 发送。一个性质对全部正式解释成立，当且仅当它在 S₀ 配 H₁-发送上成立。

<!-- entry theorems-lines 4519 -->
## 多解释合规语义（FS-I-B）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSLocal.run_ends` | HF 的运行等价于两端各自的规则加字节传递 | 单条连接 |
| `FSInterp.old_cells`、`FSInterp.old_h1`、`FSInterp.old_late` | 历史定义与统一接口的执行集合相同 | 两级 |
| `FSApart.conf_exact` | 一种组合的带配置执行全部属于另一种，当且仅当各参数的次序成立 | 160 种组合 |
| `FSApart.runs_exact` | 消去配置后，各种读法之间的次序仍然精确 | 两端等级不变 |
| `FSApart.runs_server`、`FSApart.runs_client` | 消去配置后，MUST 与 SHOULD 仍严格不同 | 客户端限 S₀、S₁ |
| `FSApart.head_not_local` | 服务器自己的事件不能决定 H₁-发送 | 服务器遵守全部本地规则 |
| `FSOrder.bare_made` | 方法未定时响应一律没有正文，足以保证 H₁ | 联合执行 |
| `FSUse.all_formal`、`FSUse.all_formal21` | 全部正式解释上的命题只需在 S₀ 上证明 | D1–D7 的分类 |
| `FSUse.formal_no` | 每种正式解释下 SD 2.0 都有反例，与 HEAD 无关 | 迟到的空闲 408 |
| `FSUse.conf21_open` | 合规条件不隐含 SD 2.1 的结论 | 160 种组合 |
| `FSUse.never_all21`、`FSUse.formal_no21` | “全部合法登记都没有 SD 2.1 失步”不成立 | 全部组合；正式解释 |

<!-- entry limitations-scope 4206 -->
- **多解释合规语义（FS-I-B）**：范围是单条 HTTP/1.1 连接。参数的分类是用户裁决，条文与谓词的对应是人工审查。R-语义没有形式化，§9.5 的优雅关闭没有单独的谓词。S₂ 各时刻下，客户端的 MUST 与 SHOULD 在行为上是否有差别没有判定。允许全部合法登记时，SD 2.1 的结论是 NO；加入独立的来源与使用约束后是否安全、RFC 能否推出这些约束、新响应边界下的结论，都是开放问题。见 [`fs-i-b.md`](fs-i-b.md#九证据边界)。

<!-- entry roadmap-done 2809 -->
| FS-I-B：HTTP/1.1 多解释合规语义 | 两端独立的合规谓词、联合执行、历史对应、包含与分离、SD 2.1 接口；正式解释下的裁决交给 SK | [报告](fs-i-b.md) |

<!-- entry architecture-relations 7839 -->
| HF-X 执行 → 多解释合规 → SD 2.1 | 两端各选解释，联合执行接入 `TRMade1.RRun` | `theories/FSLocal.v`、`theories/FSInterp.v`、`theories/FSOrder.v`、`theories/FSApart.v`、`theories/FSUse.v` | 不修改 SD 定义，不预设来源正确 |

<!-- entry guide-paths 9254 -->
- 想在某种 HTTP/1.1 解释下陈述或证明安全结论，或证明某个实现合规：读 [`fs-i-b.md`](fs-i-b.md) 的参数表与第七节。
