<!-- entry results-main 2020 -->

- **HTTP 规范的多种解释（FS-I-A，候选等待用户裁决）。** 在 HEAD 请求上，“生成的响应文本没有正文”严格强于“写出的字节没有正文”（`FSHead.sent_weaker`）。两者之间有一次执行：服务器生成带正文的 408，写出响应头后关闭。它写出的字节与客户端读到的字节一致，冻结的 SD 2.0 与 SD 2.1 却都判为失步（`FSHead.sent_counter`、`FSHead21.sent21`），因为定义取生成文本的终点。HTTP/2 负窗口有三种严格嵌套的读法（`FSWindow.three_nested`）。见[审查与候选清单](fs-i-a.md)。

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
| `FSWindow.three_nested` | 负窗口三种读法严格嵌套 | 同上 |

<!-- entry limitations-scope 4205 -->
- **规范解释的候选分类（FS-I-A）**：分类来自人工审查，等待用户裁决，机器只检查写明定理名的关系。以发送时刻判断的 S₂、响应的语义正确性还没有形式化谓词。只约束发送字节的 H₁ 与现有 SD 的响应终点不相容，是否改动冻结定义没有决定。见 [`fs-i-a.md`](fs-i-a.md)。

<!-- entry roadmap-done 2808 -->
| FS-I-A：规范多种解释的审查 | 盘点、七组候选的条文依据与分类建议、解释间关系的证明、十项待裁决事项；裁决之后进入 FS-I-B | [报告](fs-i-a.md) |

<!-- entry architecture-relations 7838 -->
| HF-X 执行 → HEAD 响应的发送约束 | 比较生成文本与已写出字节 | `theories/FSHead.v`、`theories/FSHead21.v` | 不修改 SD 定义 |

<!-- entry guide-paths 9253 -->
- 想知道哪些行为能称为“合规”、每种规范解释依据哪条原文：读 [`fs-i-a.md`](fs-i-a.md)，先看第八节的候选清单，再看第十节的待裁决事项。
