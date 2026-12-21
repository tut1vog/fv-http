<!-- 主规范、组合与跨研究线的公共内容：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-proved 300 -->
- 配对、降级（H2/H3 → H1）、WAF、存储转发链上的不走私定理；

<!-- entry results-proved 400 -->
- 各研究线编号定理的结论：

<!-- entry results-coverage 100 -->
- HTTP/2、HTTP/3（RFC 9113、7541、9114、9204）的线格式、帧层、流状态与报文层，以及 H2/H3 → H1 的降级翻译；

<!-- entry results-coverage 400 -->
- WAF（ModSecurity v2/v3、Coraza）作为检查器的不绕过定理，缓存（RFC 9111）与缓存键，PortSwigger（James Kettle）desync 工作的逐类映射；

<!-- entry results-coverage 500 -->
- 模型中的走私与 bypass 见证（`*_smuggles`、`*_bypass`、`*_witness`）：在模型上可计算，说明某个前提一旦去掉结论就不成立；

<!-- entry results-coverage 700 -->
- 独立来源的用例对照：h2spec、gRPC 官方文档与互通测试、RFC 9204 附录 B、RFC 9114 §4.2–§4.3，以及 H3 请求流经 QPACK 解码器连接的组合用例，交给抽取出的模型，不运行任何实现（`validation/xcheck/`）。

<!-- entry roadmap-done 100 -->
| 研究线 | 状态 | 总结文档 |

<!-- entry roadmap-done 200 -->
| --- | --- | --- |

<!-- entry roadmap-done 300 -->
| HTTP/1.1 主规范、H2/H3、配对与降级 | 主体完成，按 `modeling-gaps.md` 继续补缺口 | [`theorems.md`](theorems.md) 附录 A |

<!-- entry roadmap-evidence 100 -->
| 方向 | 内容 | 消去的局限 |

<!-- entry roadmap-evidence 200 -->
| --- | --- | --- |

<!-- entry roadmap-coverage 100 -->
| 方向 | 内容 | 对应义务 |

<!-- entry roadmap-coverage 200 -->
| --- | --- | --- |

<!-- entry roadmap-coverage 1600 -->
| H2 实际来源 | 定义 H2 读方内部的数据来源，与 `Assigned` 比较 | O-e |

<!-- entry limitations-trusted 100 -->
| 项 | 内容 | 详细 |

<!-- entry limitations-trusted 200 -->
| --- | --- | --- |

<!-- entry limitations-trusted 300 -->
| Rocq 内核 | 主理论在 Rocq 9.3 下检查，不含 `Admitted`、不依赖公理 | `scripts/check-assumptions.sh` |

<!-- entry limitations-obligations 100 -->
| 编号 | 内容 | 状态 |

<!-- entry limitations-obligations 200 -->
| --- | --- | --- |

<!-- entry limitations-obligations 400 -->
| O5 | 读方契约 `faithful_tr`、`MsgFaithful` 在实际读方上成立 | 未完成 |

<!-- entry limitations-obligations 600 -->
| O6 | H2/H3 前端解码符合 RFC 9113/9114 | 部分：解码唯一性已证 |

<!-- entry limitations-code 100 -->
| 实现 | 已接 | 未接 | 详细 |

<!-- entry limitations-code 200 -->
| --- | --- | --- | --- |

<!-- entry limitations-code 600 -->
| 其他实现 | Node.js、Pingora 有函数模型；Envoy、Tomcat、Apache、Go、浏览器只有 profile 模型 | 代码层证明 | [`assurance.md`](assurance.md) 第 3 节 |

<!-- entry limitations-scope 100 -->
| 研究线 | 局限 | 详细 |

<!-- entry limitations-scope 200 -->
| --- | --- | --- |

<!-- entry limitations-scope 300 -->
| 主规范 | 拒绝分支上 `Allowed` 有意过度近似（上限类状态码），与 profile 并集相等只对接受分支成立；连接生命周期不由 `req_unique` 给出 | `Ambiguity.allowed_reject_not_complete`、[`theorems.md`](theorems.md) 附录 A |

<!-- entry limitations-scope 400 -->
| 协议面 | `BodyDev` 偏差词汇、连接级 profile、时间、Expect/100-continue、隧道、读粒度、缓存与 desync 的组合等缺口 | [`modeling-gaps.md`](modeling-gaps.md) 总表 |

<!-- entry architecture-graph 100 -->
    R["RFC 文本<br/>9110/9112/9113/9114/7541/9204"] -.->|概念：人工形式化 + 规约验证| A["HTTP 协议形式化<br/>Allowed、H2/H3 线格式与状态机"]

<!-- entry architecture-graph 200 -->
    A -->|已证：spec_sound / spec_complete| B["参考语义<br/>可执行 spec、stream"]

<!-- entry architecture-graph 800 -->
    C1 -->|已证：compose、pair_*| F["精化与系统组合<br/>配对、降级、链、实现状态机"]

<!-- entry architecture-graph 900 -->
    C -->|已证：v2_lifecycle_baseline| F

<!-- entry architecture-graph 1300 -->
    F -->|已证：h2_joint_full、impl_chain_secure、es_h2_async 等| I

<!-- entry architecture-graph 1400 -->
    I -.->|概念：等级与证据分类，CI 审计| K["Assurance 与可信基"]

<!-- entry architecture-graph 1700 -->
    C1 -->|已证：ProfileAssure（接受语言）| PF

<!-- entry architecture-graph 2100 -->
    X["现实中的走私类别<br/>RFC、CWE、PortSwigger、学术文献"] -.->|概念：条件对应（C 级），专家审阅待做 O2-r| H

<!-- entry architecture-graph 2300 -->
    Y["真实实现与部署"] -.->|待证：外部义务 O5/O6/O9/O10| K

<!-- entry architecture-relations 100 -->
| 关系 | 性质 | 依据 | 说明 |

<!-- entry architecture-relations 200 -->
| --- | --- | --- | --- |

<!-- entry architecture-relations 300 -->
| RFC 文本 → 协议形式化 | 概念 | `docs/rfc-requirements.md`、`docs/rfc-coverage.md`、`docs/validation.md`（ABNF 等价、RFC 示例、按文法生成）、`validation/xcheck/` | RFC 是自然语言，形式化的忠实性只能靠核对与用例对照 |

<!-- entry architecture-relations 6700 -->
| 安全性质 → Assurance | 概念 | `docs/assurance.md`（L1–L4）、`docs/smuggling-evidence-levels.md`（E1–E4）、`docs/trusted-base.md` | 等级是分类，不是定理；CI 中的审计脚本检查清单与源码一致 |

<!-- entry architecture-frozen 100 -->
| 研究线 | 冻结清单 | 检查 |

<!-- entry architecture-frozen 200 -->
| --- | --- | --- |

<!-- entry architecture-frozen 600 -->
| 旧证明迁移 | `docs/legacy-statements.txt` | `scripts/check-legacy.sh` |

<!-- entry guide-concepts 100 -->
| 概念 | 定义位置 | 含义 |

<!-- entry guide-concepts 200 -->
| --- | --- | --- |

<!-- entry guide-concepts 300 -->
| RFC 关系 | `Spec.Allowed` | 对输入 `x`，RFC 允许的所有结果（接受时切出的请求和剩余字节，或拒绝的状态码） |

<!-- entry guide-concepts 800 -->
| 写出类与精化 | `Refine.NoSmuggle`、`Refine.compose` | 前端可能写出的字节类；后端在这个类上忠实时，组合不走私 |

<!-- entry guide-concepts 4600 -->
| 证据等级 | [`assurance.md`](assurance.md) | L1 只读源码、L2 profile 加有限实测、L3 函数模型全称精化、L4 代码层机器证明；是工程分类，多维证据只成偏序（`PFAssure.no_faithful_level`） |

<!-- entry guide-paths 100 -->
### 五分钟

<!-- entry guide-paths 200 -->

1. 仓库根目录的 `README.md`（项目摘要与核心贡献），以及 [`results.md`](results.md)（完整研究成果、已证与有条件的部分）。

<!-- entry guide-paths 300 -->
2. [`architecture.md`](architecture.md) 第 1 节的总图。

<!-- entry guide-paths 400 -->
3. [`limitations.md`](limitations.md) 第 1、2 节。

<!-- entry guide-paths 500 -->

### 走私理论

<!-- entry guide-paths 700 -->
2. [`smuggling-core-v1.md`](smuggling-core-v1.md)：冻结接口、38 条核心定理、证明义务。
