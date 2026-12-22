<!-- 具体实现验证 IV：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-proved 1290 -->
- IV01–IV10（IV-I）：nginx 实现侧模型 `IStep` 与 HAProxy 实现侧模型 `IStepH` 的组合，在 PC 的域 `Env ∧ IGave` 上，每条运行的第二跳 PES 观察满足 `GuarE` 与 `CausalE`，并且是参考双端系统的观察（`IVNgxHap.nh_pes`，关闭 PES-O50-4）。`pes140_impl` 原有的接受条件 `KA`、`RAcc`、`SysC` 前提全部由定理消去：nginx 的转发删去 Connection，所以严格读取器对每个合法转发都保持连接（`IVHapPES.ka_fwd`）。同时证明 HAProxy 自己的解析器不能充当 PES 参考读取器：`SysC` 对它在任何界下都为假（`IVHapPES.sysc_hap_false`）。结论在实现侧模型上，不是关于 C 程序的结论。

<!-- entry roadmap-done 1990 -->
| 具体实现验证 IV-I（IV01–IV10） | 完成：版本基线与继承义务清单；P3-O44、P3-O45、PES-O50-1 至 O50-3 的类型复核；`R_hap` 的 `ViewAgree`；可复用的后端读取器证据 `BackReader`；`RAcc`、`SysC`、`KA` 的审计与消去；双实现组合的 PES 性质传递（PES-O50-4 关闭）；两请求联合见证。下一步 IV-II（nginx 源码到 `IStep`）、IV-III（HAProxy 源码到 `IStepH`） | [`iv-v1.md`](iv-v1.md) |

<!-- entry roadmap-coverage 2580 -->
| 具体实现验证 IV-II 至 IV-V | IV-II：nginx 的 N5–N7、N8h、N8i–N8k、N8o1–N8o5、N13；IV-III：HAProxy 的 H5–H7、H8g、H8h1、H8j、H12；IV-IV：C 程序层的组合与性质传递（模型层已由 IV-I 完成）；IV-V：Node.js/llhttp、Go net/http | [`iv-v1.md`](iv-v1.md) |

<!-- entry limitations-scope 3300 -->
| 具体实现验证 IV-I | 结论的对象是实现侧模型 `IStep`、`IStepH`，C 源码到这两个模型仍是人工审查或开放义务（nginx：N5–N7、N8h–N8k、N8o1–N8o5、N13；HAProxy：H5–H7、H8f、H8g、H8h1、H8h3、H8j、H12），本轮没有减少这一层；域是 nginx 的 `Env` 与 HAProxy 的 `IGave`；`GuarE`、`CausalE` 是安全性质，不保证后端提交被转发的请求（HAProxy 会拒绝某些合法转发，`IVHapPES.ka_h_not_all`）；只看第二跳请求方向的 method、target、content | [`iv-v1.md`](iv-v1.md) |

<!-- entry architecture-relations 6950 -->
| nginx `IStep` ‖ HAProxy `IStepH` → 第二跳上的 PES 可观察保证（IV-I） | 已证（单向；实现侧模型层；前提与 `PCNgxHapStage.nh_stage_profile_dis` 相同，不再需要 `KA`、`RAcc`、`SysC`） | `IVNgxHap.nh_pes`、`IVNgxHap.nh_pes_cond`、`IVNgxHap.nh_pes_witness`、`IVHapPES.chain_impl_pes`、`IVHapPES.ka_fwd`、`IVHapPES.view_hap` | 参考读取器取 `PESChainInst.B_s`；取 HAProxy 自己的解析器时 `SysC` 为假（`IVHapPES.sysc_hap_false`），见 [`iv-v1.md`](iv-v1.md) |

<!-- entry guide-paths 8200 -->

### 具体实现验证 IV

<!-- entry guide-paths 8210 -->

1. [`iv-v1.md`](iv-v1.md)：IV-I 基线报告。先读开头的三个问题，再读 IV07（三个前提的审计）与 IV08（组合定理）。代码在 `theories/IVHapPES.v` 与 `implementations/nginx/bridge/IVNgxHap.v`；前置阅读是 `theories/PESChain.v` 的文件头与 [`pc-final.md`](pc-final.md)。

<!-- entry theorems-lines 3300 -->

## 具体实现验证 IV-I（IV01–IV10）

见 [`iv-v1.md`](iv-v1.md)。不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `IVHapPES.view_hap` | `R_hap` 保持 PES 视图（method、target、content） | — |
| `IVHapPES.hap_reader`、`IVHapPES.rfc_reader` | HAProxy 模型、RFC 后端都满足链对后端读取器的三项要求 | — |
| `IVHapPES.ka_fwd` | nginx 的每个合法转发都满足接受条件 `KA_s` | `ok_of`、`part` 拼回原文 |
| `IVHapPES.pesh_ok` | 链轨迹上被转发的请求都满足 `ok_of` 与 `KA_s` | `part` 拼回原文 |
| `IVHapPES.racc_hap` | HAProxy 自己的解析器在自身接受条件 `KA_h` 上满足 `RAcc` | — |
| `IVHapPES.hap_no_contract`、`IVHapPES.sysc_hap_false` | HAProxy 的解析器不满足任何界下的 `PContract`，以它为参考读取器时 `SysC` 恒为假 | — |
| `IVHapPES.ka_h_not_all` | 有合法转发被严格读取器接受而被 HAProxy 拒绝 | 见证 |
| `IVHapPES.chain_pes`、`IVHapPES.chain_trace_pes`、`IVHapPES.chain_impl_pes` | 链、链轨迹、符合链的实现满足 `GuarE`、`CausalE`，不需要 `KA`、`RAcc`、`SysC` 前提 | 后端读取器满足 `BackReader`、`part` 拼回原文 |
| `IVNgxHap.nh_pes_cond` | 双实现组合的 `pes140_impl` 实例，保留 `KA`、`RAcc`、`SysC` | nginx 局部合同、配置、`Env`、`IGave` |
| `IVNgxHap.nh_pes` | 同上，三个前提已消去；观察属于参考双端系统 | nginx 局部合同、配置、`Env`、`IGave` |
| `IVNgxHap.nh_pes_witness` | 两请求联合运行同时满足全部前提，观察有两个输入、两个输出 | 具体配置 |
| `IVNgxHap.nh_pes_excludes` | 没有转发的提交违反 `GuarE` 与 `CausalE` | — |
