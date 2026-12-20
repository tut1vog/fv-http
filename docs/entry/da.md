<!-- 定义充分性 DA：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry readme-results 200 -->
- **定义充分性（DA）。** 从不引用 SD 定义的五个独立安全原则出发，在共享载体上重新推出 SD 的判定，并给出每个前提必要性的反例。独立的事件表示在 H1、H2、H3 上都与 SD 载体一致（`DAAbs.evsafe_iff`、`DAMux.msafe_iff`、`DAH3Obs.h3_obs_equal`）。对外部文献（RFC 9112、CWE-444、PortSwigger、T-Reqs 等）：SD 刻画的是现象层；`BoundaryViolation` 恰好分解为三种文献读法（`DAExternal.bv_iff_readings`），其中 ¬`HopSI` 与多数现象层定义有条件对应，¬`Exclusive` 是 SD 主动引入的身份唯一性扩展（[`docs/da-external-v2.md`](docs/da-external-v2.md)）。

<!-- entry readme-proved 600 -->
  - DA01–DA80；

<!-- entry readme-conditional 500 -->
- SD 定义刻画现实中的走私（O2）：DA 给出与部分外部定义的条件对应（C 级），读法本身需要专家审阅，可能永久保留为外部义务。DA01–DA80 已闭合并进入维护状态，但这不等于 O2 全部闭合（见 [`docs/da-external-v2.md`](docs/da-external-v2.md) 第 10 节）。

<!-- entry roadmap-done 800 -->
| 定义充分性 DA（DA01–DA80） | 已闭合，进入维护状态，不开启 DA81；剩余义务：O2.3（按来源开放）、O2.4（部分成立，关联 O11）、O2-r（外部审阅）、O-a′（主问题已在 ES v9 分层解决，余项留在 ES）、O-d 与 O-e（延后）。只有新的定义争议、外部审阅反馈或其他分支发现基本假设不成立时才重新开启 | [`da-external-v2.md`](da-external-v2.md) 第 10 节 |

<!-- entry roadmap-coverage 300 -->
| 定义的现实充分性 | DA61–DA80 已给出文献读法、条件对应与审阅规范；剩下的是按 [`da-external-v2.md`](da-external-v2.md) 第 8 节做专家审阅 | O2-r |

<!-- entry limitations-obligations 900 -->
| O-e | H2 读方内部的实际数据来源 | 未定义；H3 已由 `DAH3Obs.h3_obs_equal` 回答 |

<!-- entry limitations-scope 1200 -->
| DA | 独立性是语法上的（定义闭包不含 SD 定义）；所有候选共享载体假设 S1–S3；H1 上 DA 只证明了执行 ⇒ `H1Rep` 一个方向（反方向由 ES v9 分层解决：H_RFC ⊊ HContract = ExactRep ⊊ H1Rep，HContract 对合同实例存在量化，单个固定实例只有 ⊆ ExactRep；RFC 精确刻画等余项留在 ES）；文献读法沿用 SD 的载体表示（起点加足迹），外部充分性最高为条件对应（C 级），不能由定理担保作者原意 | [`da-independence-v1.md`](da-independence-v1.md) 第 8 节、[`da-h1-v1.md`](da-h1-v1.md) 第 7 节、[`da-external-v2.md`](da-external-v2.md) 第 4、10 节 |

<!-- entry architecture-graph 1200 -->
    J["定义充分性 DA"] -->|已证：独立原则 ⇔ SD 载体上的 NoBV| H

<!-- entry architecture-relations 5000 -->
| DA → SD v1.0 | 已证（数学层） | `DACompare.dtoken_iff`、`DAAbs.evsafe_iff`、`DAH1.nobv_k3`、`DAMux.msafe_iff`、`DAMux.evsafe_msafe` | 从不引用 SD 定义的独立原则出发，在共享载体上重新得到 SD 的判定；独立性由 `scripts/da-indep.py` 检查 |

<!-- entry guide-concepts 1300 -->
| 独立原则 | `DALogic.NoBV`、`DAEvent.EvSafe`、`DAMuxEvent.MSafe` | DA 中不用 SD 定义写出的安全原则，用来检验 SD |

<!-- entry guide-concepts 1400 -->
| 文献读法 | `DAExternal.Hidden`、`DAExternal.Overread`、`DAExternal.DupRead` | 外部文献中走私概念的三种读法：多出的请求、吞进他人字节的请求、两次不同的读出提交具有相同起点（不要求起点对应写出） |

<!-- entry guide-paths 800 -->
3. DA 八个阶段，按顺序：[`da-independence-v1.md`](da-independence-v1.md) → [`da-carrier-v1.md`](da-carrier-v1.md) → [`da-h1-v1.md`](da-h1-v1.md) → [`da-mux-v1.md`](da-mux-v1.md) → [`da-h2obs-v1.md`](da-h2obs-v1.md) → [`da-h3obs-v1.md`](da-h3obs-v1.md) → [`da-external-v1.md`](da-external-v1.md) → [`da-external-v2.md`](da-external-v2.md)。每篇最后一节是结论表；只想知道 SD 与外部文献的关系，直接读 `da-external-v2.md` 第 10 节。

<!-- entry theorems-lines 600 -->

## 6. 定义充分性 DA（DA01–DA80）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `DACompare.dtoken_iff` | 「来源真实性 + 起点令牌唯一」等价于 SD 的 NoBV | 无额外前提 |
| `DACompare.dauth_nobv`、`DACompare.dunit_iff`、`DACompare.nobv_matched` | 「授权唯一」「逐单元授权」「事件匹配」推出或等价于 NoBV | 分别需 `PairCover`、`MaxAt`、`AnchorInj`；必要性有反例 |
| `DACompare.resource_not_si` | 「资源消费」推不出 SD：漏掉跨发送的接收 | 具体反例 |
| `DAAbs.evsafe_iff` | 独立事件表示上的 `EvSafe` 经 `alpha` 等价于 SD 载体上的 NoBV | 两个域条件，各自必要 |
| `DAH1.evsafe_k3`、`DAH1.nobv_k3` | H1 上 `EvSafe`、K3、NoBV 两两等价 | `UWF`、`DWF`、`InRange` |
| `DAH1.ev_roundtrip` | 良构 H1 配置与 `H1Rep` 历史之间的往返 | 同上 |
| `DAMux.msafe_iff`、`DAMux.evsafe_msafe` | 多路复用表示 `MSafe` ⇔ NoBV(`beta`)；H1 的 `EvSafe` 是特例 | 映射定律 |
| `DAMuxH23.h2_chain_msafe`、`DAMuxH23.h3_chain_msafe` | nginx H2/H3 链的可达状态都 `MSafe` | 继承联合执行的契约前提 |
| `DAH2Obs.h2_obs_adequate` | H2 路由读方上，观察足迹与贡献足迹给出相同判定 | `Routed` |
| `DAMuxEvent.obs_agree_iff` | 两种足迹判定一致的确切条件 | — |
| `DAH3Obs.h3_obs_equal` | H3 可达执行中读方标签就是独立的字节归属 | — |
| `DAExternal.bv_iff_readings` | `BoundaryViolation` ⇔ `Hidden` ∨ `Overread` ∨ `DupRead`（不用 SD 谓词写出的文献读法；穷尽、可单独出现、不互斥） | `WellAnchored`；排中律作为前提 |
| `DAExternal.core_readings`、`DAExternal.ext_readings` | ¬`HopSI` ⇔ `Hidden` ∨ `Overread`（文献核心候选）；¬`Exclusive` ⇔ `DupRead`（身份唯一性扩展） | 同上 |
| `DAExternal.readings_overlap` | 三种读法在同一跳上可以同时出现 | 具体见证 |
