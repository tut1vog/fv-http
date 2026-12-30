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
| Rocq 内核 | 主理论在 Rocq 9.3 下检查，不含 `Admitted`、不依赖公理 | `scripts/check-axioms.py` |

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

1. 仓库根目录的 `README.md`（项目摘要与研究问题），以及 [`results.md`](results.md)（主要结论与前提）。

<!-- entry guide-paths 300 -->
2. [`architecture.md`](architecture.md) 第 1 节的总图。

<!-- entry guide-paths 400 -->
3. [`limitations.md`](limitations.md) 第 1、2 节。

<!-- entry guide-paths 500 -->

### 走私理论

<!-- entry guide-paths 700 -->
2. [`smuggling-core-v1.md`](smuggling-core-v1.md)：冻结接口、38 条核心定理、证明义务。

<!-- entry results-proved 100 -->
- 在定理指定的选项下，参考解析器的输出满足 RFC 关系。两个 RFC 读方若都接受同一输入，切出的请求边界相同（`Main.spec_sound`、`Ambiguity.req_unique`）。

<!-- entry results-conditional 300 -->
- 把模型结论用于程序时，要核对读方契约、前端解码、实现覆盖与调度假设。旧的公共抽象还要求候选覆盖真实行为。

<!-- entry limitations-obligations 700 -->
| O9 | 各实现的 profile 覆盖真实行为 | 函数模型有全称精化（L3），代码证明只到第 4 节所列部分；闭源实现只能得到候选 profile（`UpperEvidence.consistency_not_coverage`）。PS-I 把它写成条件分帧定理的显式前提 `PSH1.Covered`：分帧结论只对被覆盖的读方成立，而 PS-I 不对任何实现证明覆盖（[`ps-v1.md`](ps-v1.md) PS10） |

<!-- entry limitations-scope 500 -->
| Profile v2 | 只冻结了陈述与 51 个核心定义句，这些定义的传递依赖没有完整冻结；对任意闭源产品没有无条件保证 | [`profile-research-summary.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-research-summary.md) 第 2、10 节 |

<!-- entry architecture-graph 300 -->
    B -->|已证：profile_v1_baseline| C1["Profile v1（冻结）"]

<!-- entry architecture-graph 400 -->
    C1 -->|已证：profile_v2_baseline| C["Profile v2（冻结）<br/>v1 + 有限残差域 + 残差读取器"]

<!-- entry architecture-graph 600 -->
    P["profile 模型<br/>Envoy、Tomcat、Apache、Go、浏览器"] -.->|概念：读源码、文档与有限实测| C1

<!-- entry architecture-relations 400 -->
| 协议形式化 → 参考语义 | 已证 | `Main.spec_sound`、`Main.spec_complete`、`Ambiguity.allowed_accept_iff`、`Ambiguity.req_unique` | 可执行解析器留在 RFC 关系 `Allowed` 内；接受分支上 `Allowed` 恰好是 profile 的并。拒绝分支上 `Allowed` 有意更宽（`allowed_reject_not_complete`） |

<!-- entry architecture-relations 600 -->
| 规范允许的读方 → profile（安全归属） | 已证（相对 `Allowed`）；概念（`Allowed` 与 RFC 原文的对应） | `PSH1Conform.rfc_reader_covered`、`PSH1Conform.h1_intrinsic_framing`、`PSConform.down_transfer2` | PS-II-A：符合 `Allowed` 的读方都在某个 profile 之下，PS-I 的分帧结论因此是相对 `Allowed` 的内在分帧性质，归属于 RFC MUST 级需要额外的覆盖证明或充分性假设；nginx、HAProxy 函数模型不被覆盖（`ngx_not_covered`、`hap_not_covered`），见 [`ps-v2.md`](ps-v2.md) |

<!-- entry architecture-relations 1200 -->
| 实现函数模型 → Profile | 已证 | `NgxChunked.ngx_refines`、`ngx_headers_refines`、`hap_req_agree`、`node_req_agree`、`pg_default_agree` 等（[`theorems.md`](theorems.md) 第 3 节） | 函数模型对 profile 的全称精化（等级 L3） |

<!-- entry architecture-relations 1600 -->
| Profile → 精化与系统组合 | 已证 | `Refine.compose`、`Pair.pair_ngx_ngx`、`Pair.ngx_fwd_is_qser`、`DownOrder.ngx_h3_downgrade`、`XSpec.h2_xsecure` | 前端写出器多是读源码写的模型，配对结论大多只到 L1；nginx 默认配置作前端例外 |

<!-- entry architecture-relations 6800 -->
| 真实实现 → 模型 | 待证（外部义务 O5、O6、O9） | `docs/smuggling-core-v1.md` 第 5 节、`docs/modeling-gaps.md` | 读方契约、前端解码、profile 覆盖真实行为 |

<!-- entry architecture-frozen 300 -->
| Profile v1 | [`docs/profile-v1-freeze.txt`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-v1-freeze.txt) | [`scripts/check-profile-v1.py`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/scripts/check-profile-v1.py) |

<!-- entry architecture-frozen 400 -->
| Profile v2 | [`docs/profile-v2-freeze.txt`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-v2-freeze.txt) | [`scripts/check-profile-v2.py`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/scripts/check-profile-v2.py) |

<!-- entry guide-concepts 400 -->
| profile | `Spec.Profile`、`Spec.Req` | RFC 留给实现的决策点的一组选择；`Req p` 是 profile `p` 下的请求关系 |

<!-- entry guide-concepts 500 -->
| 参考解析器 | `Exec.spec` | 按 profile 执行的可执行解析器，已证留在 `Allowed` 内 |

<!-- entry guide-concepts 600 -->
| 函数模型 | `theories/Ngx*.v`、`Hap*.v` 等 | 读源码写出的实现解析函数；对 profile 有全称精化 |

<!-- entry theorems-lines 100 -->
## 1. HTTP/1.1 主规范与参考语义

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Main.spec_sound` | 可执行解析器的输出都在 RFC 关系 `Allowed` 内 | profile 不打开「字段名与冒号间空白」决策点 |
| `Main.spec_complete` | profile 关系 `Req` 接受的请求，可执行解析器也接受，切出的位置相同，请求在 `req_sim` 意义下相同 | — |
| `Ambiguity.allowed_accept_iff` | 接受分支上，`Allowed` 恰好是所有 RFC profile 的并 | — |
| `Ambiguity.req_unique` | 同一输入上任意两个 RFC profile 均接受时，切出的请求边界相同 | — |
| `Stream.stream_comparable` | 一条连接上任何两个 profile 切出的请求序列可比：其中一个是另一个的前缀 | — |
| `Response.resp_unique` | 响应方向同上 | — |
| `H1Ser.no_smuggling_through_proxy` | 经 RFC 代理转发后，任何后端恰好读出一个请求，方法、目标、内容一致 | 转发结果可序列化 |

<!-- entry theorems-lines 200 -->

## 2. Profile v1 与 v2（冻结）

本节保留旧基线的核对依据与证据登记使用的陈述。完整候选索引见[历史基线](research-goals.md#历史基线)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Candidates.inference_sound` | 候选 profile 推断可靠 | 观察来自模型 oracle |
| `Limits.finite_observation_insufficient` | 有限观测一般不能恢复完整实现语义 | — |
| `BestApprox.least_upper_computed` | 最小接受上界可计算 | `UpperRepresented` |
| `UpperEvidence.consistency_not_coverage` | 观测一致不推出覆盖 | — |
| `CoreResidual.extended_iff` | v1 无法表达的实现，在有限残差证据下可扩展表示 | 残差落在有限类别中 |
| `ExtLifecycle.ext_life_secure` | 扩展 profile 的生命周期安全 | 扩展契约；残差读取器良构、相容 |
| `StructOrder.minimal_not_least` | 结构化最优参考不一定唯一存在 | — |
| `StructSelect.fin_least_iff` | 有限类中最优候选可认证 | 比较证书正确（`CertOK`） |
| `BlindCompare.hap_accept_bound_false` | 某些前提在全部输入上不可满足，说明无条件保证不可得 | — |
