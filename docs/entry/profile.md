<!-- 闭源 Profile：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry readme-results 400 -->
- **闭源 Profile（Profile v2，冻结）。** 观测只能缩小候选，不能独立确立实现的语义（`UpperEvidence.consistency_not_coverage`）；契约、观测记录和比较证书给出后，上界、扩展上界、生命周期安全与最优参考的认证都有机器证明（`ProfileV2.profile_v2_baseline`）。总结见 [`docs/profile-research-summary.md`](docs/profile-research-summary.md)。

<!-- entry readme-proved 100 -->
- RFC 9112 的可执行参考解析器留在 RFC 关系内，任何两个 RFC profile 对同一输入切出相同的边界（`Main.spec_sound`、`Ambiguity.req_unique`）；

<!-- entry readme-proved 1200 -->
- Profile v1、v2 的基线命题。

<!-- entry readme-conditional 300 -->
- 读方契约、前端解码、profile 覆盖真实行为、执行模型覆盖现实调度，这些是外部义务；

<!-- entry roadmap-done 400 -->
| 闭源 Profile 研究（AA–BX） | 阶段性终点，Profile v1、v2 冻结 | [`profile-research-summary.md`](profile-research-summary.md) |

<!-- entry roadmap-coverage 1700 -->
| 协议面缺口 | 按 [`modeling-gaps.md`](modeling-gaps.md)「建议的推进顺序」：带偏差的发送器、`BodyDev`、连接级 profile 与时间、Expect、降级的正面定理 | 模型范围 |

<!-- entry roadmap-coverage 2500 -->
| Profile 开放问题 | 可变 profile 下最小参考的存在条件、比 `Compatible` 弱的组合条件、受限部署域上的 `AcceptBound` | [`profile-research-summary.md`](profile-research-summary.md) 第 10 节 |

<!-- entry limitations-obligations 700 -->
| O9 | 各实现的 profile 覆盖真实行为 | 函数模型有全称精化（L3），代码证明只到第 4 节所列部分；闭源实现只能得到候选 profile（`UpperEvidence.consistency_not_coverage`）。PS-I 把它写成条件分帧定理的显式前提 `PSH1.Covered`：分帧结论只对被覆盖的读方成立，而 PS-I 不对任何实现证明覆盖（[`ps-v1.md`](ps-v1.md) PS10） |

<!-- entry limitations-scope 500 -->
| Profile v2 | 只冻结了陈述与 51 个核心定义句，这些定义的传递依赖没有完整冻结；对任意闭源产品没有无条件保证 | [`profile-research-summary.md`](profile-research-summary.md) 第 2、10 节 |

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

<!-- entry architecture-relations 1000 -->
| 参考语义 → Profile v1 | 已证 | `ProfileV1.profile_v1_baseline` | 五个命题（辨识、代数、覆盖、抽象、限制），接口与语义按哈希冻结（`docs/profile-v1-freeze.txt`） |

<!-- entry architecture-relations 1100 -->
| Profile v1 → Profile v2 | 已证 | `ProfileV2.profile_v2_baseline` | 七个命题；扩展参考 `ext_model` 在残差类别上用残差读取器，其余输入用 v1 的 `spec`（`docs/profile-research-summary.md` 第 2 节） |

<!-- entry architecture-relations 1200 -->
| 实现函数模型 → Profile | 已证 | `NgxChunked.ngx_refines`、`ngx_headers_refines`、`hap_req_agree`、`node_req_agree`、`pg_default_agree` 等（[`theorems.md`](theorems.md) 第 3 节） | 函数模型对 profile 的全称精化（等级 L3） |

<!-- entry architecture-relations 1300 -->
| profile 模型 → Profile | 概念 | `docs/*-profile.md`、`docs/impl-evidence.md` | 没有函数模型，profile 是按源码、文档与有限实测写出的；闭源时只能得到候选 profile（`UpperEvidence.consistency_not_coverage`） |

<!-- entry architecture-relations 1600 -->
| Profile → 精化与系统组合 | 已证 | `Refine.compose`、`Pair.pair_ngx_ngx`、`Pair.ngx_fwd_is_qser`、`DownOrder.ngx_h3_downgrade`、`XSpec.h2_xsecure` | 前端写出器多是读源码写的模型，配对结论大多只到 L1；nginx 默认配置作前端例外 |

<!-- entry architecture-relations 1700 -->
| Profile v2 → 组合 | 已证（经 EA3） | `ProfileV2Life.v2_lifecycle_baseline`、`ExtLifecycle.ext_life_secure` | 扩展 profile 的生命周期安全，前提是扩展契约与残差读取器良构、相容 |

<!-- entry architecture-relations 6800 -->
| 真实实现 → 模型 | 待证（外部义务 O5、O6、O9） | `docs/smuggling-core-v1.md` 第 5 节、`docs/modeling-gaps.md` | 读方契约、前端解码、profile 覆盖真实行为 |

<!-- entry architecture-frozen 300 -->
| Profile v1 | `docs/profile-v1-freeze.txt` | `scripts/check-profile-v1.py` |

<!-- entry architecture-frozen 400 -->
| Profile v2 | `docs/profile-v2-freeze.txt` | `scripts/check-profile-v2.py` |

<!-- entry guide-concepts 400 -->
| profile | `Spec.Profile`、`Spec.Req` | RFC 留给实现的决策点的一组选择；`Req p` 是 profile `p` 下的请求关系 |

<!-- entry guide-concepts 500 -->
| 参考解析器 | `Exec.spec` | 按 profile 执行的可执行解析器，已证留在 `Allowed` 内 |

<!-- entry guide-concepts 600 -->
| 函数模型 | `theories/Ngx*.v`、`Hap*.v` 等 | 读源码写出的实现解析函数；对 profile 有全称精化 |

<!-- entry guide-concepts 700 -->
| Profile v2 | `ExtContract.ext_model` | v1 profile 加上有限残差域与残差读取器 |

<!-- entry guide-concepts 4000 -->
| 候选保证的三个条件 | `ProfileAssure.C1`、`ProfileAssure.C2`、`ProfileAssure.C3` | 候选集合非空、某个候选覆盖实现、所有候选安全；三种保证责任：排除空真、连接模型与实现、给出模型层安全。C2 ⇒ C1，迁移只需 C2 ∧ C3 |

<!-- entry guide-paths 5300 -->

### 闭源 Profile

<!-- entry guide-paths 5400 -->

1. [`profile-research-summary.md`](profile-research-summary.md)：最初的问题与答案、v2 基线、依赖图、信任假设、正反例。

<!-- entry guide-paths 5500 -->
2. 需要细节时再读 [`profile-inference.md`](profile-inference.md)、[`profile-v1.md`](profile-v1.md)、[`impl-evidence.md`](impl-evidence.md)。

<!-- entry theorems-lines 100 -->
## 1. HTTP/1.1 主规范与参考语义

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Main.spec_sound` | 可执行解析器的输出都在 RFC 关系 `Allowed` 内 | profile 不打开「字段名与冒号间空白」决策点 |
| `Main.spec_complete` | profile 关系 `Req` 接受的请求，可执行解析器也接受，切出的位置相同，请求在 `req_sim` 意义下相同 | — |
| `Ambiguity.allowed_accept_iff` | 接受分支上，`Allowed` 恰好是所有 RFC profile 的并 | — |
| `Ambiguity.req_unique` | 同一输入上任何两个 profile 切出的边界相同 | — |
| `Stream.stream_comparable` | 一条连接上任何两个 profile 切出的请求序列可比：其中一个是另一个的前缀 | — |
| `Response.resp_unique` | 响应方向同上 | — |
| `H1Ser.no_smuggling_through_proxy` | 经 RFC 代理转发后，任何后端恰好读出一个请求，方法、目标、内容一致 | 转发结果可序列化 |

<!-- entry theorems-lines 200 -->

## 2. Profile v1 与 v2（冻结）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `ProfileV1.profile_v1_baseline` | v1 的五个基线命题：辨识、代数、覆盖、抽象、限制 | 冻结，见 `profile-v1.md` |
| `ProfileV2.profile_v2_baseline` | v2 的七个基线命题：分解、抽象、可实现、契约、序、选择、限制 | 冻结，见 `profile-research-summary.md` 第 2 节 |
| `ProfileV2Life.v2_lifecycle_baseline` | 经 EA3 的 v2 生命周期命题 | 冻结 |
| `Candidates.inference_sound` | 候选 profile 推断可靠 | 观察来自模型 oracle |
| `Limits.finite_observation_insufficient` | 有限观测一般不能恢复完整实现语义 | — |
| `BestApprox.least_upper_computed` | 最小接受上界可计算 | `UpperRepresented` |
| `UpperEvidence.consistency_not_coverage` | 观测一致不推出覆盖 | — |
| `CoreResidual.extended_iff` | v1 无法表达的实现，在有限残差证据下可扩展表示 | 残差落在有限类别中 |
| `ExtLifecycle.ext_life_secure` | 扩展 profile 的生命周期安全 | 扩展契约；残差读取器良构、相容 |
| `StructOrder.minimal_not_least` | 结构化最优参考不一定唯一存在 | — |
| `StructSelect.fin_least_iff` | 有限类中最优候选可认证 | 比较证书正确（`CertOK`） |
| `BlindCompare.hap_accept_bound_false` | 某些前提在全部输入上不可满足，说明无条件保证不可得 | — |
