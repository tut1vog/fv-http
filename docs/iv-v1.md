# IV-I：具体实现验证的基线（IV01–IV10）

> **部分退役。** 报告中的双实现 PES 结论（`IVHapPES`、`IVNgxHap`、`IVNgx*PES`、`nh_pes*`）已移出 HEAD，由[固定提交](history.md)保存。组合到联合 Profile 的结论保留在 `IVNgxHapStage.nh_stage_i`。

IV 主线的目标是对指定的 HTTP 实现 I 证明：存在 Profile v3 中的 P_I，使 I 在登记的版本、配置、输入域与环境前提 A_I 下符合 P_I。本轮把 PC、P3、PES 三条线已有的结论接到一起，建立基线。没有修改任何冻结的定义或陈述。

**结论。** nginx 的实现侧模型 `IStep` 与 HAProxy 的实现侧模型 `IStepH` 组合后，在 `Env ∧ IGave` 上，每条有限运行的第二跳观察都满足 `GuarE`（后端提交的 method、target、content 序列是 nginx 转发序列的前缀）与 `CausalE`（任何时刻提交数不超过转发数）。这是 `IVNgxHap.nh_pes`，PES-O50-4 由此关闭。它是模型层的结论，不是关于 nginx 或 HAProxy C 程序的结论。

## 三个问题

**本轮消除了哪些未经证明的假设？** `pes140_impl` 用于这一组合时的全部剩余前提：`ViewAgree`、接受域 `KA`、`RAcc`、`SysC`。其中 `KA` 是真正的新证明：PES-F13 登记“保持连接标志没有一般证明”，现在由 `IVHapPES.ka_fwd` 对每个合法转发证明。另外三项由已有定理或选定参考读取器得到。

**本轮新增了哪些可信前提？** 没有。`nh_pes` 的前提就是 `PCNgxHapStage.nh_stage_profile_dis` 的前提：`LocalContracts`、`hostv <> []`、`part` 拼回原文、`Env`、`IGave`。

**结论距离真实程序语义还剩几层？** 两层，本轮都没有缩短：

1. C 源码语义 → 实现侧模型（`IStep`、`IStepH`）。部分被调函数有 VST 合同；调用方循环、初态、内部步、可见步与环境是人工审查或开放义务（见 IV01 的表）。
2. 真实运行的程序 → C 源码语义（编译器、操作系统、构建与部署配置）。仓库中没有证明。

本轮缩短的是另一端：模型符合 Profile 之后，到第二跳安全性质的那一段。下一轮的价值应当按第 1 层的减少来衡量。

## IV01：版本基线与继承义务

| 基线 | 提交 | 状态 |
| --- | --- | --- |
| PC-FINAL | `1bc3afe`（PR 478） | 已合并 |
| P3-FINAL | `73285fd`（PR 473） | 已冻结 |
| PES-FINAL | `db62101`（PR 481；IV-I 核对时的分支头是 `bbe13d1`） | 已冻结，IV-I 核对时尚未合并；该分支不改动 `PESChain`、`PESChainInst`、`PESNgxChain` 等 PES 理论，本轮的证明不依赖其中的新文件 |
| 实现版本 | nginx 1.31.10、HAProxy 3.5.0 | 源码审计的版本，见 [`pc-nginx-audit.md`](pc-nginx-audit.md)、[`pc-haproxy-audit.md`](pc-haproxy-audit.md) |

从 [`pc-evidence.tsv`](pc-evidence.tsv) 继承的义务（状态以该表为准，本轮没有改变任何一行）：

| 实现 | 开放 | 人工审查 | 假设 | 接手 |
| --- | --- | --- | --- | --- |
| nginx，C → `IStep` | N13、N8n | N5、N6、N7、N8h、N8o1–N8o5 | N8i、N8j、N8k | IV-II |
| HAProxy，C → `IStepH` | H12、H8g、H8h1 | H5、H6、H7、H8、H8f | H8h3、H8j | IV-III |
| 域、配置与观察选择 | — | — | N10、N11、N15、N16、N17、N18；H10、H13、H14a、H14b、H15 | 登记在 A_I 中；H13 在组合中已由 PC-F22 消去 |

## IV02：P3-O44、PES-O50-3

`PCNgxHapStageRun.nh_stage_witness` 的实际陈述：对任意 `hfull`，存在 `h`、`x`，使 `HReach … (ParInit …) (ParImpl … IStep … IStepH hfull …) h x`，并且 `Env hostv_ex (fst x)`、`IGave (snd x)`、nginx 提交 2 个请求、HAProxy 收到 2 个写并提交 2 个请求、`nsync h = 2`、`hsil h = 4`。`nh_stage_witness_dis` 对同一条运行给出 `Env ∧ IGave`、`LocalContracts`（取函数模型 `gHost`、`gHand`、`gPrh`、`gTgt`、`gClose`）与 `nsync h = 2`。

它就是 P3-O44 与 PES-O50-3 要求的非空联合执行。状态：已完成。登记以 PR 481 的 PES-F15 为准，本轮核对无出入。范围：一条具体配置上的见证，不是普遍结论。

## IV03：P3-O45、PES-O50-2

`PCFinal.pcf_p3o45` 的前提是 `LocalContracts`、`hostv <> []`、`part` 拼回原文，域是 `Env ∧ IGave`，结论是组合的有序观察（`P3PC.lsp`，按 `P3Chain.jio` 归类）包含于 `P3Chain.JProf … hap_full_mr`。HAProxy 的 `Evidence` 不再是前提，由 `PCHapImpl.hap_stage_evidence_gave` 代入。状态：已完成，与 PES-F15 的登记无出入。

两点说明：

- `JProf` 按定义就是 `lsp JInit JStepL Some jio`，所以 `pcf_p3o45` 与 `pcf_nh_p3` 展开后是同一个陈述，两者是两条证明路线，不是两条独立结论。
- 它是有序观察包含，不含 `GuarE`、`CausalE`。性质传递是 O50-4，由 IV08 完成。

## IV04：`nh_stage_profile_dis` 与 `pes140_impl` 的类型对应

| `pes140_impl` 的参数 | 实例 |
| --- | --- |
| `SI`、`EI` | `PCNgxConn.ist * PCHapImpl.ist`、`pev PCNgxConn.iev PCHapImpl.iev` |
| `InitI` | `ParInit … PCNgxConn.IInit IInitH` |
| `StepI` | `PCEvidNginx.ParImpl hostv part … IStep … (IStepH hfull) ilab` |
| `lab` | `PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab` |
| `Dom` | `fun _ x => Env hostv (fst x) /\ IGave (snd x)` |
| `lim`、`buffering` | `ImplDecide.lim`、`true` |
| `mr2`、`Rb` | `hap_full_mr`、`R_hap` |
| `B`、`Rr`、`Lw`、`prof`、`b` | `B_s`、平凡关系、`qw_ok_sp`、`fun _ => strict`、`strict` |
| `KA` | `KA_s` |

观察映射：`nh_impl_obs` 把组合事件映到链事件 `PCChain.obs`，`PESChain.pesh` 再取其中的 `OFwd q`（输入 `q`）与 `ORead2` 中新增的提交（输出是 method、target、content）。写出、送达、关闭与第一跳事件不进入 PES 观察。

对应由 `IVNgxHap.nh_pes_cond` 的证明项检查：`nh_stage_profile_dis` 直接作为 `ConformsOn` 前提传入，没有转换引理。PES-FINAL 中“形状对应只是对照，不是定理”的说明到此有了 Rocq 依据。

## IV05、IV06：后端读取器证据

`IVHapPES.view_hap` 证明 `ViewAgree R_hap`。`R_hap` 本身含 method、target、body 的相等，`vw` 只看这三项，所以证明是投影，不需要扩展 Profile。

`IVHapPES.BackReader mr Rb` 把链对后端读取器的三项要求合成一条记录：`faithful_tr`、`accept_stable`、`ViewAgree`。`hap_reader` 与 `rfc_reader` 是两个实例。以后接入新的后端，只需给出这条记录与 PC 的 `Evidence`。

## IV07：`KA`、`RAcc`、`SysC` 的审计

`pes140_impl` 里有两个读取器，容易混淆：`mr2` 是链中的后端（这里是 HAProxy 模型）；`B` 是双端参考系统 `JSys Wc B` 的读取器。`RAcc` 与 `SysC` 约束的是 `B`，不是 `mr2`。

| 前提 | `B := B_s`（严格 RFC 读取器） | `B := B_hap`（HAProxy 自己的解析器） |
| --- | --- | --- |
| `KA` | 机器证明：`KA_s` 对每个合法转发成立（`ka_fwd`），链轨迹上的转发都合法（`pesh_ok`） | `KA_h` 不能由转发合法推出：`ka_h_not_all` 给出被 HAProxy 拒绝的合法转发 |
| `RAcc` | 机器证明（已有，`PESChainInst.racc_rfc`） | 机器证明（`racc_hap`，在 `KA_h` 上） |
| `SysC` | 机器证明（已有，`PESChainInst.sysc_rfc`，需要 `part` 拼回原文） | **为假**：对任何写出方、语言与界都不成立（`sysc_hap_false`） |

`ka_fwd` 的理由：`ngx_fwd` 删去 Connection 字段并以 HTTP/1.1 写出，于是请求按 RFC 9112 §9.3 保持连接，严格读取器的关闭标志为假。

`sysc_hap_false` 的理由：`SysC` 要求参考读取器的每次接受都是某个 Profile 的接受。HAProxy 接受含双引号的 request-target，没有任何 Profile 接受它（已有定理 `HapReq.hap_dev_target`）。所以“为 HAProxy 证明 `SysC`”不是待证义务，而是不可能完成的目标。按验收要求 6，这里没有修改 `SysC`。

选 `B_s` 不削弱结论：`GuarE` 与 `CausalE` 的陈述都不提到 `B`。HAProxy 的行为经 `mr2` 进入，用到的是它在 nginx 写出的字节上的忠实性（`hap_full_tr_sp`），不是它在任意输入上的行为。

`ka_h_not_all` 的含义：转发的 target 是 absolute-form 且主机名与 Host 不一致时，HAProxy 模型拒绝。拒绝时没有提交，不违反 `GuarE`、`CausalE`。它说明这两个性质不保证后端会提交被转发的请求。

## IV08：组合定理

- `IVNgxHap.nh_pes_cond`：条件性实例。`KA`、`B`、`RAcc`、`SysC` 都保留为前提，只代入 HAProxy 读取器的三项证据。
- `IVNgxHap.nh_pes`：三个前提消去后的版本，并多给出一条：观察属于 `JSys Wc B_s` 的有序观察。
- `IVHapPES.chain_impl_pes`：一般形式。任何对链满足 PC 符合性、后端读取器有 `BackReader` 的实现都得到同样结论。

证明没有假设 `GuarE` 或 `CausalE`，两者来自 `PESChain.pes138`。

## IV09：非空性

`IVNgxHap.nh_pes_witness` 使用 IV02 的同一条运行，在一个定理里同时给出：运行可达；`Env ∧ IGave`；`LocalContracts`；PES 观察有 2 个输入、2 个输出；`nh_pes` 的三条结论。`hostv <> []` 与 `part` 拼回原文在证明中对该配置验证。见证满足 `nh_pes` 的全部前提，不使用空输入域或不可达状态。

`IVNgxHap.nh_pes_excludes` 说明结论不是对任何观察都成立：没有转发却有一次提交的观察同时违反 `GuarE` 与 `CausalE`。

见证的局限：五个局部关系取的是函数模型，不是 C 函数的执行；运行由 `vm_compute` 在模型中计算，没有运行真实服务器。

参考读取器的替换保留了什么、没有保留什么，见 [`iv-reference-reader.md`](iv-reference-reader.md)。

## IV10：义务对应与审计

| 义务 | 状态 | 依据 | 之后归属 |
| --- | --- | --- | --- |
| P3-O44、PES-O50-3 | 已完成 | `PCNgxHapStageRun.nh_stage_witness` | — |
| P3-O45、PES-O50-2 | 已完成 | `PCFinal.pcf_p3o45` | — |
| PES-O50-1 | 已完成 | `PCHapImpl.hap_stage_evidence` | — |
| PES-O50-4 | 本轮完成（模型层） | `IVNgxHap.nh_pes` | — |
| C → `IStep`、C → `IStepH` | 未完成 | IV01 的表 | IV-II、IV-III |
| C 程序层的组合 | 未完成，依赖上一行 | — | IV-IV |

`nh_pes` 的证明路线：`PCNgxHapStage.nh_stage_profile_dis`（PC）→ `IVHapPES.chain_impl_pes` → `PESChain.hreach_crun`、`PESChain.pes138`（PES），旁支是 `HapTrace.hap_full_tr_sp`、`HapTrace.hap_full_stable`、`IVHapPES.view_hap`、`IVHapPES.ka_fwd`、`PESChainInst.racc_rfc`、`PESChainInst.sysc_rfc`。它不使用 `PCFinal.pcf_p3o45`。

公理审计：`scripts/check-iv.sh` 对 `theories/IV*.v` 与 `implementations/nginx/bridge/IV*.v` 的全部结论运行 `Print Assumptions`，要求全部 `Closed under the global context`。桥接部分单独串行检查，避免与其他重审计同时占用内存。CI 中运行。

IV-II-A（IV11–IV20）之后的状态见 [`iv-v2.md`](iv-v2.md)。上面的表是 IV-I 完成时的记录。
