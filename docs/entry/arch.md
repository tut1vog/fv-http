<!-- 语义差分架构：入口文档中属于这次架构调整的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry architecture-relations 7400 -->
| HTTP 标准语义加上差异 → 具体实现语义 | 概念 | `docs/semantic-delta.md` | $H\oplus\Delta_I$ 没有 Rocq 定义。逐项对应的已证部分见 IV 与 REF 各行；完整两跳与响应方向到 HF 执行的对应待证 |

<!-- entry guide-concepts 6020 -->
| 语义差分 | [`semantic-delta.md`](semantic-delta.md) | 把具体实现写成与标准语义的差异，分选择 R、偏离 D、扩展 E 三类；是建模思路，不是定义。偏离标准不等于不安全 |

<!-- entry guide-paths 8640 -->

### 语义差分架构

1. [`semantic-delta.md`](semantic-delta.md)：为什么不再以公共 Profile 为前提，现有定理对 Profile 的依赖，HAProxy 与 nginx 的实例，三个命题的现状。
2. [`iv-xi.md`](iv-xi.md)：检验这一架构的差分试点，任务、目标定理与裁决标准；当前暂停。
3. [`research-goals.md`](research-goals.md)：三个命题、研究线与安全问题、统一编号和验收方式。早期候选的评价规则见[历史基线](research-goals.md#历史基线)。

<!-- entry roadmap-coverage 2600 -->
| 语义差分架构 | 把 IV-X 的两跳执行对应到 HF 或 HF-X 的代理执行，只允许已写明的差异；差分试点 IV-XI 已在静止状态上证明执行覆盖、观察相等与协议安全定理的复用，单个实例没有净节省。用户裁决：技术上记为 A（限静止状态），处置按 B：保留架构，不主张证明更省。不建立一般的差分代数 | [`iv-xi.md`](iv-xi.md) |


<!-- entry roadmap-done 400 -->
| 公共实现抽象与候选比较 | [历史基线](research-goals.md#历史基线)保留原结论、比较规则与局限。现有定理仍按各自的冻结范围解释。 | [整理前的路线图](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/roadmap.md) |

<!-- entry limitations-scope 2970 -->
| 公共抽象与候选比较 | 旧候选未给出面向任意实现的统一保证。历史解释能力和代码层覆盖分别取证。 | [各阶段限制](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/limitations.md) |
