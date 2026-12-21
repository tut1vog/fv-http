<!-- Profile–执行–走私对应 PES：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-main 1150 -->
- **Profile、执行与走私定义的对应（PES）。** 研究在什么条件下可以从一个实现的 Profile 严格推出它参与的系统满足 SD 安全性质。PES-I（[`docs/pes-v1.md`](pes-v1.md)）审计了 Profile v1/v2、ES、SD、IL、IP 之间已有的对应，并在单跳 HTTP/1.1 模型中证明了第一条统一定理：后端实现满足 Profile v1 实现契约且良构、前端写出语言与 profile 上界相容（`PESH1.CompatB`）时，任意执行都满足 SD v1.0 的边界结论（`PESH1.pes09_h1`）；Profile v2 扩展契约的版本另需残差读取器在残差类上同读（`PESH1.pes09_ext`）。相容前提不能去掉（`PESH1.contract_not_compat`），结论只是安全性质（`PESH1.pes_vacuous`）。`ESE2E.E2EContracts` 的 16 项合同中只有 4 项能由 Profile 契约推出（`PESContracts.pes06_contracts`），其余 12 项属于组合、执行、环境或尚无对应，构成 Profile 3.0 的表达能力需求。

<!-- entry results-proved 1250 -->
- PES01–PES10（PES-I）：Profile 实现契约到 SD 边界安全的单跳统一定理；

<!-- entry roadmap-done 1850 -->
| Profile–执行–走私对应 PES-I（PES01–PES10） | 完成：Profile、ES、SD 接口审计；已有桥接盘点；类型与投影对应表；`E2EContracts` 16 项合同的分类（PROFILE 2、MIXED 2、COMPOSITION 5、EXECUTION 1、ENVIRONMENT 1、UNKNOWN 5）；执行历史到 SD 观察的映射及其适用域；定理状态审计；单跳 HTTP/1.1 统一定理 `pes09_h1`、`pes09_ext` 及边界；P3 所需的最小表达能力清单。没有修改任何冻结定义 | [`pes-v1.md`](pes-v1.md) |

<!-- entry roadmap-coverage 2550 -->
| Profile–执行–走私对应 PES-II 及以后 | Profile → ES 合同迁移（PES06 中的 UNKNOWN 与 COMPOSITION 项，依赖 P3）；连接池推广（PES-O1）；ES350 路径的 SD 观察投影（PES-O2）；写出方表述的相容条件（PES-O3）；相容条件的必要性（PES-O5） | [`pes-v1.md`](pes-v1.md) PES10 |

<!-- entry limitations-scope 2960 -->
| PES-I | 统一定理只在单跳 HTTP/1.1 请求方向（`CompTrace`）中成立：一个前端、一条连接、一个后端；相容条件 `CompatB` 是组合前提，不由任何 Profile 推出；`E2EContracts` 中 12 项合同不能由现有 Profile 推出；ES350 路径没有到 SD 观察的投影；模型中的实现 `I` 与真实程序的一致性是外部义务（O9） | [`pes-v1.md`](pes-v1.md) PES08、PES10 |

<!-- entry architecture-graph 2250 -->
    PES["Profile–执行–走私对应 PES<br/>接口与桥接审计、合同分类、单跳统一定理"] -->|已证：pes09_h1、pes09_ext、pes06_contracts（复用 ILSD、CompTrace、ESE2E）| H
    C -->|已证：Profile 契约是 pes09 的前提| PES

<!-- entry architecture-relations 6850 -->
| Profile 实现契约 → ES 读取器合同 → SD 边界安全（单跳 HTTP/1.1） | 已证（条件：良构、相容条件 `CompatB`）；相容条件不能去掉 | `PESH1.pes09_h1`、`PESH1.pes09_ext`、`PESH1.pes_faithful`、`PESH1.pes_stable`、`PESH1.contract_not_compat` | PES-I：Profile v1/v2 的实现契约（可靠方向，实现可以拒绝或等待）在前端写出语言与 profile 上界相容时推出 `faithful_tr` 与 `NoDiscard`，良构性推出 `accept_stable`，再经 `ILSD.sd_safe_me` 得到 SD 结论，见 [`pes-v1.md`](pes-v1.md) PES09 |
| Profile 实现契约 → ES350 合同记录 | 已证 4/16 项；其余 12 项为组合、执行、环境或 UNKNOWN | `PESContracts.pes06_contracts`、`PESH1.pes_faith`、`PESH1.pes_stab` | 后端请求读取器的四项合同由 Profile 推出，编解码、响应方向、流式翻译与验证的合同不能由现有 Profile 推出，见 [`pes-v1.md`](pes-v1.md) PES06 |

<!-- entry guide-concepts 5950 -->
| Profile 契约与写出语言相容 | `PESH1.PContract`、`PESH1.CompatB`、`PESH1.ReadSound`、`PESH1.impl_mr` | 实现的接受都按 `b` 之下某个 profile 的读法读（可靠方向）；`b` 之下的 profile 接受写出时读到的就是写出本身；`impl_mr` 把实现的解析结果投影为 ES 读取器 |

<!-- entry guide-paths 7900 -->

### Profile–执行–走私对应

<!-- entry guide-paths 7910 -->

1. [`pes-v1.md`](pes-v1.md)：PES-I 阶段报告。PES06 是 `E2EContracts` 16 项合同的分类表，PES07 是执行到 SD 观察的映射表，PES09 是统一定理的陈述与证明链，PES10 是 P3 所需的表达能力清单与待证义务。

<!-- entry guide-paths 7920 -->
2. `theories/PESH1.v`：单跳 HTTP/1.1 统一定理 `pes09_h1`、`pes09_ext`，读取器合同的推导，非空性与边界见证。

<!-- entry guide-paths 7930 -->
3. `theories/PESContracts.v`：`E2EContracts` 中由 Profile 推出的四项与 `pes06_contracts`。

<!-- entry theorems-lines 2800 -->

## 26. Profile–执行–走私对应 PES-I（PES01–PES10）

见 [`pes-v1.md`](pes-v1.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PESH1.pes_faithful`、`PESH1.pes_nodiscard` | 实现的读取器忠实于写出且不丢弃剩余字节（ES 的 `faithful_tr`） | `Contract all_inputs I b`、`CompatB b L` |
| `PESH1.pes_stable` | 实现的读取器接受稳定（ES 的 `accept_stable`） | `WellFormed I` |
| `PESH1.pes09_h1` | 单跳执行的提交是写出视图的前缀，SD 轨迹 `ProvFree P_h1`，`HopSI`、`Exclusive`、无 `BoundaryViolation`，消息记录等于消费记录 | `PContract I b`、`CompatB b L`、`ExecH1 I L` |
| `PESH1.pes09_ext` | 同上，Profile v2 扩展契约 | `PContractExt D S Mr I b`、`CompatB b L`、`ReadSoundOn (gamma D S) Mr L` |
| `PESH1.compatB_of_ilp`、`PESH1.compatB_ok` | IL 的持久语言 `ILp fam_spec`、发送方的 `qw_ok` 蕴含相容条件 | — |
| `PESH1.pes09_spec` | 非空：任意 RFC profile 与 `qw_ok` 写出是实例 | — |
| `PESH1.contract_not_compat` | 反例：`spec strict` 满足契约，对相容条件外的写出读出不同的请求 | — |
| `PESH1.pes_vacuous` | 拒绝一切的实现满足全部前提，从不提交（结论只是安全性质） | — |
| `PESH1.pes_faith`、`PESH1.pes_stab` | 流式后端合同 `Faith`、`Stab` | 同 `pes_faithful`，翻译的合法输出是 `L` 中的写出 |
| `PESContracts.pes06_contracts` | `E2EContracts` 由 Profile 前提与其余 12 项合同得到 | 同上 |
| `PESContracts.pes06_es_final` | 两条路径的每个可达状态 `EndToEndSafe`（`ESFinal.es_final`），后端读取器是实现 `I` | 同上 |
