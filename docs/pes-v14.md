# PES-F12、PES-IV-B：跨分支联合安全验收（PES131–PES140）

PES-IV-A（[`pes-v13.md`](pes-v13.md)）给出了通用入口 `PESCorrEntry.pes130_on`：

- 前提：实现系统在终态域 `D` 上的顺序观察包含于缓冲组合 `aseq P1 P2`，并且局部义务 `WSim`、`RAcc`、`P2View` 与系统契约 `SysC` 成立。
- 结论：在 `D` 上推出 PES 的保证。

本阶段处理 PES-O44：把主线 PC 的链级模型接到这个入口上。

新增文件：

- `theories/PESChain.v`：PES133–PES135、PES137、PES138、PES140。
- `theories/PESChainInst.v`：PES136、PES139。

两个文件全部闭合，没有新增公理。冻结定义与定理没有修改，只被引用。被引用的有 `ChainTrace`、`ChainRun`、`PCChain`、`PCCore`、`ReqFwdSp`、`SpFull`、`PESCorr`、`PESCorrEntry`、`PESSys`。

**结论。**

- PC 链（`PCChain.JStepL`）的第二跳就是 PES 双端执行描述的对象：nginx 是写出方，后端是读取方。
  - nginx 的转发 `OFwd q` 是写出方取得的输入。
  - 后端的读取 `ORead2` 新增的提交是输出。
  - 转发从不被当作提交：后端只在读取时提交（`PESChain.cstep_got`）。
- 链在 PES 观察下包含于缓冲组合（`PESChain.chain_aseq`），条件如下：
  - 后端读取器满足 `ChainTrace` 原有的两个合同（`faithful_tr`、`accept_stable`）；
  - 后端的读取关系保持视图（`ViewAgree`）；
  - 终态在接受域 `DKA` 内：每个被转发的写出都满足读取器接受条件 `KA`。
- 接入 `pes130_on` 后，链的每条 PES 观察在 `DKA` 上都是 `JSys` 的观察，并满足 `GuarE` 与 `CausalE`（`PESChain.pes138`）。
- 同一结论也可以写在链的观察轨迹上（`PESChain.pes140_trace`）。对实现，只要它在自己的域上对 `JStepL` 满足 PC 符合性（`PCCore.ConformsOn`），结论就成立（`PESChain.pes140_impl`）。
- 对 RFC 后端（`spec_full_mr`、`req_sim`）和 PES 参考读取器 `of_parser (spec strict)`，除接受条件 `KA_s` 中“保持连接”这一项外，其余前提都已证明（`PESChainInst.pes139_rfc`）。
- 非空联合实例 `PESChainInst.pes139` 是主线 `ChainRun.chain_run_witness` 的运行：
  - nginx 改写 Host 后转发两个请求，RFC 后端提交了这两个请求；
  - `KA_s` 对两个转发都成立，由计算检查；
  - 这条运行的 PES 观察有两个输入、两个输出，满足 `GuarE` 与 `CausalE`。

## PES-F12：接受存在性、进展与活性

评审指出 PES-IV-A 把 `RAcc` 的接受部分称为“活性事实”，这个说法不准确。

| 性质 | 含义 | 本项目中的对应 | 状态 |
| --- | --- | --- | --- |
| Enabledness（接受存在性） | 在给定状态上存在一次可执行的接受迁移 | `PESCorr.RAcc` 的 `ra_step`：从相关的活状态出发，读取器对所消费消息的写出存在一次接受迁移，余下为空，不关闭连接 | `RAcc` 就是这一类条件 |
| Progress（进展） | 满足条件时系统可以继续执行到下一个可见事件 | `PESCorr.crel_right`：缓冲非空时，参考执行存在一段交付加读取的运行，产生下一次提交 | 由 `RAcc` 推出，是存在性陈述 |
| Liveness（活性） | 在给定执行语义与调度条件下，相应事件最终发生 | 没有对应。PES 与 P3 只讨论有限运行与安全性质；没有公平性或调度假设 | 不在模型中 |

`RAcc` 没有证明任何实际执行最终发生接受。它只保证构造对应时需要的那一步存在。

已修正的措辞：

- `docs/pes-v13.md` 与入口文档中的“活性事实”“活性义务”改为“局部接受存在性条件”；
- `theories/PESCorr.v` 文件头注释同步修改，只改注释，不改定义与证明。

PES-O43 保留。

## PES131：三方观察范围审计

| 层 | 对象 | 事件 | 观察 | 关闭 |
| --- | --- | --- | --- | --- |
| PC 链 | `PCChain.JStepL`（客户端、nginx Profile 读取器、后端 `mr2`） | `PCChain.obs`：`OWrite`、`OAbort`、`ODlv1`、`OFwd q c`、`OStop q`、`OMid1 c`、`OClose1`、`ODlv2`、`ORead2 got c`、`OClose2` | 全部可见 | 显式 |
| P3（P3-IV-B） | 链的顺序观察 | 同上，经 `jio` 分为输入（`OWrite`、`OAbort`）与输出（其余） | 全部可见，逐事件投影 | 显式 |
| PES | `PESSys.JSys W B` | 写出方取得的输入、后端提交的视图 | 只有输入与提交 | 隐藏（PES-O38） |
| 本阶段 | `PESChain.CSys` | `PCChain.obs`，按状态投影 | 输入：`OFwd q` 的 `q`；输出：`ORead2` 新增提交的视图 | 隐藏 |

链的第二跳与 `JSys` 是同一种对象，都是一条连接上的写出方和读取方：

- 第二跳：`CompTrace`，写出 `fwd_of q` 的字节 `qw_bytes_sp`，读取器 `mr2`，提交类型是 `request`。
- `JSys`：`CompTrace`，写出 `qw_bytes`，读取器 `B`，提交类型是视图 `Vw`。

两者的差别有三处：

- 字节形式：nginx 写 `name: value`。用 `sp_w` 改写写出即可，`qw_bytes (sp_w w) = qw_bytes_sp w`（`ReqFwdSp.qw_bytes_sp_w`）。
- 提交类型：用 `vw r = (method, target, body)` 投影到视图。
- 读取器：链中是 `mr2`，PES 中是参考读取器 `B`。两者只通过观察包含联系，不要求相同。

P3-IV-B 的 `P3Chain.chain_entry` 只支持逐事件投影。`ORead2 got c` 带的是整个提交列表，“新增提交”依赖前一状态。所以 `CSys` 按状态投影（`PESChain.cout`），轨迹层另有带计数器的投影 `PESChain.pesh`。

## PES132：事件分类

| 事件 | PC 链 | P3（`jio`） | PES（`CSys`） | 说明 |
| --- | --- | --- | --- | --- |
| 客户端写出、中止 | `OWrite`、`OAbort` | 输入 | 静默 | 第一跳的环境 |
| 第一跳交付 | `ODlv1` | 输出 | 静默 | 第一跳内部 |
| nginx 提交并转发 | `OFwd q c` | 输出 | 输入 `q` | 第二跳写出方的输入，不是提交 |
| nginx 提交但停止 | `OStop q` | 输出 | 静默 | 没有写到第二跳 |
| nginx 读取但不提交 | `OMid1 c` | 输出 | 静默 | — |
| nginx 关闭客户端连接 | `OClose1` | 输出 | 静默 | 关闭（PES-O38） |
| 第二跳交付 | `ODlv2` | 输出 | 静默 | 第二跳内部 |
| 后端读取 | `ORead2 got c` | 输出 | 有新增提交 `r` 时输出 `vw r`，否则静默 | 唯一的提交来源 |
| 后端关闭 | `OClose2` | 输出 | 静默 | 关闭（PES-O38） |

## PES133：联合系统观察到 PES 可观察事件的投影

`PESChain.CSys : SP (option request) (option Vw)`：

- 状态是链的联合状态，初态是 `PCChain.JInit`。
- 一步是 `JStepL` 的一步，输入为 `cin o`，输出为 `cout S o`。

## PES134：输入与提交的对应

| 定理 | 内容 |
| --- | --- |
| `PESChain.cstep_fwd` | 一步之后第二跳的写出列表追加 `fwdf q`，`q` 是这一步的输入；有输入时 `ok_of q = true` |
| `PESChain.cstep_got` | 一步要么没有输出、提交列表不变，要么没有输入、输出 `vw r`、提交列表追加 `r` |
| `PESChain.crun_counts` | 一条运行上：第二跳的写出是输入的 `fwdf` 像，次序相同；输出是新增提交的视图，次序相同 |

这些是投影本身的性质，不需要任何合同。

## PES135：参考组件的义务

| 对象 | 定义 | 义务 | 证明 |
| --- | --- | --- | --- |
| 前端 Profile `P1c` | 可转发（`ok_of`）且满足 `KA` 的请求原样作为消息 | — | 定义 |
| 后端 Profile `P2c` | 消息 `m` 的输出是 `qw_view (mu m)`，要求 `KA (fwdf m)` | — | 定义 |
| 写出映射 `mu` | `mu q = sp_w (fwd_of q)` | — | 定义 |
| PES 写出方 `Wc` | 可转发请求 `q` 的写出是 `mu q` | `WSim Wc P1c mu` | `PESChain.wsim_c` |
| 视图一致 | — | `P2View P2c mu` | `PESChain.view_c` |
| PES 读取器 `B` | 参数 | `RAcc B P2c mu`、`SysC Wc B` | 一般情形为前提；RFC 实例见 PES136 |
| 后端读取器 `mr2` | 链的参数 | `faithful_tr`、`accept_stable`、`ViewAgree` | 一般情形为前提；RFC 实例见 PES136 |
| 接受条件 `KA` | 参数 | 每个被转发的写出满足 `KA`（终态域 `DKA`） | 域条件 |

## PES136：义务的来源

| 义务 | 来源 | 一般情形 | RFC 后端实例 |
| --- | --- | --- | --- |
| `faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2` | 后端组件合同（`ChainTrace` 原有前提） | 前提 | `SpFull.spec_full_tr_sp` |
| `accept_stable mr2` | 后端组件合同（`ChainTrace` 原有前提） | 前提 | `InstH1.spec_full_stable` |
| `ViewAgree Rb` | 观察投影：后端提交与写出视图的一致 | 前提 | `PESChainInst.view_rfc`（由 `req_sim`） |
| `WSim Wc P1c mu`、`P2View` | 系统结构与观察投影 | 已证 | 已证 |
| `WSContract Wc qw_ok_sp` | 写出方（nginx 转发）合同 | 前提（`SysC` 的一部分） | `PESChainInst.sysc_rfc`（由 `ChainTrace.fwd_of_ok`） |
| `SContract B` | PES 参考读取器合同 | 前提 | `PESState.pes29`、`PESH1.pcontract_spec` |
| `CompatB strict qw_ok_sp` | 写出语言与读取器上界的相容 | 前提 | `PESChainInst.compat_sp`（由 `ReqFwdSp.qser_sp_all_profiles`） |
| `RAcc B P2c mu` | PES 参考读取器的局部接受存在性 | 前提 | `PESChainInst.racc_rfc`（由 `KA_s` 的定义） |
| `KA_s`：被转发的写出被 `spec strict` 整个接受且不关闭连接 | 参考解析器 `spec strict` 在单个写出上的性质（PES-F13 更正：不是实现证据，见 [`pes-v15.md`](pes-v15.md)） | 域条件 | 接受与余下为空由 `qser_sp_all_profiles` 推出；“不关闭”没有一般证明；在 PES139 的运行上由计算检查 |
| 链的 PC 符合性 `ConformsOn (I, JStepL, Dom)` | PC 证据与 PC 组合 | `pes140_impl` 的前提 | 由 P3-IV-B 的 `P3Chain.evid_sys_oobs` 一类定理提供（PES-O45） |

## PES137：PC 链参考模型与 PES 参考系统的条件对应

`PESChain.chain_aseq`：

\[
\mathit{faithful\_tr}(mr_2)\land\mathit{accept\_stable}(mr_2)\land\mathit{ViewAgree}(R_b)\Rightarrow \mathit{OObsLeOn}(\mathit{CSys},\ \mathit{aseq}\,P_{1c}\,P_{2c},\ \mathit{DKA})
\]

证明对运行归纳（`PESChain.csim`、`PESChain.crun_sim`）。关系 `CRelC` 规定缓冲组合的队列是“已转发而后端尚未提交”的请求。各类步的对应：

- 转发对应缓冲组合的左步。
- 后端新增提交对应右步：提交 `r` 与队首 `m` 由 `ChainTrace.chain_trace_safe` 中第二跳的 `Inv` 联系，即 `Rb r (qw_full (fwdf m))`，再由 `ViewAgree` 得到相同的视图。
- 其余步对应零步（`P3Ord.ohs_stutter`）。

`KA` 只在终态上要求。第二跳的写出列表只增不减（`PESChain.crun_fwd`），所以中间状态也满足 `KA`。

## PES138：接入 pes130_on

`PESChain.pes138`：在 PES137 的前提之外再加 `RAcc B P2c mu` 与 `SysC Wc B`，则：

- `OObsLeOn CSys (JSys Wc B) DKA`；
- `CSys` 在 `DKA` 上的每条顺序观察都满足 `GuarE Wc` 与 `CausalE`。

证明是对 `PESCorrEntry.pes130_on` 的一次实例化，加上 `PESChain.chain_aseq`、`PESChain.wsim_c`、`PESChain.view_c`。

`GuarE Wc h` 在这里的意思是：存在 `Wc` 在转发输入上的一次运行，其输出视图延伸后端提交的视图序列。换句话说，后端提交的第 `k` 个请求的视图是 nginx 第 `k` 个转发的视图。`CausalE h`：任何前缀中提交数不超过转发数。

## PES139：非空联合实例

`PESChainInst.pes139_rfc`：对任意 `lim`、`early`、`hostv`、`buffering`、`part`（`part` 拼回原内容）与任意 Profile `q` 的 RFC 后端 `spec_full_mr q`，PES138 的结论在 `DKA KA_s` 上成立。

`PESChainInst.pes139`：

- 运行取自主线 `ChainRun.run_ex`：
  - 客户端写三个请求；
  - nginx 读取并转发前两个，Host 改写为 `b`，第二个请求带 `Connection: close`，读取后 nginx 关闭客户端连接；
  - RFC 后端提交两个转发。
- 由 `jreach_hreach` 与 `hreach_crun`，它是 `CSys` 的一条运行。
- 两个转发都满足 `KA_s`，由 `ka_b` 与 `vm_compute` 检查。
- 它的 PES 观察 `h` 有两个输入、两个输出，满足 `GuarE (Wc hostv_ex true part_ex) h` 与 `CausalE h`。

这个实例没有丢弃提交事件：`outs h` 的长度是 2，等于后端实际提交数。组件是主线已有的 Profile 层模型，不是真实程序。

## PES140：汇总

### 最终联合定理

`PESChain.pes140_impl`：设实现 `I` 在域 `Dom` 上对链满足 PC 符合性（`PCCore.ConformsOn I JStepL Dom`，链完整观察），并且：

- 后端读取器合同（`faithful_tr`、`accept_stable`）、`ViewAgree`、`SysC Wc B`、`RAcc B P2c mu` 成立；

则 `I` 在 `Dom` 内的每条有限运行中，只要它转发的请求都满足 `KA`，其观察轨迹的 PES 投影 `pesh` 就满足 `GuarE Wc` 与 `CausalE`。

\[
\begin{aligned}
&\underbrace{\mathit{ConformsOn}(I,\mathit{JStepL},\mathit{Dom})}_{\text{PC 证据与组合}}
\land\underbrace{\mathit{faithful\_tr}\land\mathit{accept\_stable}\land\mathit{ViewAgree}}_{\text{后端合同与观察一致}}
\land\underbrace{\mathit{SysC}\land\mathit{RAcc}}_{\text{PES 参考合同}}\\
&\land\ \mathit{KA}(\text{被转发的写出})\Rightarrow \mathit{GuarE}(\mathit{pesh}\,t)\land\mathit{CausalE}(\mathit{pesh}\,t)
\end{aligned}
\]

`PESChain.pes140_trace` 是 `I = JStepL` 本身的情形。

### 依赖链

```mermaid
flowchart TD
    A["nginx 1.31.10 C 源码"] -.->|"人工审计与外部义务（PC）"| B["PCNgxConn.IStep"]
    B -->|"ngx_conn_evidence（PC，机器证明）"| C["CNStep"]
    C -->|"PC 符合性与组合（PC、P3-IV-B）"| D["PCChain.JStepL（nginx Profile ‖ 后端 mr2）"]
    D -->|"PESChain.chain_aseq（机器证明；后端合同、ViewAgree、KA 域）"| E["aseq P1c P2c"]
    E -->|"PESCorr.pes125（机器证明；SysC、RAcc）"| F["JSys Wc B"]
    F -->|"PESSys.jsys_safe"| G["GuarE、CausalE"]
```

### 能严格证明的系统级性质

在下面三条前提下，nginx 把客户端请求转发给后端这一跳上的 PES 顺序观察满足：

- **`GuarE`**：后端第 `k` 次提交的视图（方法、目标、内容）是 nginx 第 `k` 次转发写出的视图；
- **`CausalE`**：任何前缀中，后端提交数不超过 nginx 转发数。

这两条在第二跳上排除了请求边界的错位：后端不会多读出一个 nginx 没有转发的请求，也不会把两个转发读成别的视图。

前提：

- PC 证据成立。nginx 实现到 `IStep` 的边仍是人工审计与外部义务。
- 后端满足 `faithful_tr`、`accept_stable`。RFC 后端已证。
- 转发满足接受条件 `KA`。

### 不能推出或依赖外部假设的部分

| 内容 | 状态 |
| --- | --- |
| nginx C 源码与 `IStep` 的对应 | 人工审计与外部义务（PC，N13 等），不由本阶段改变 |
| 参考解析器在转发后不要求关闭（`KA_s` 的“不关闭”部分） | 没有一般证明；只在合成运行上计算检查（PES-O46）。真实后端是否保持连接是另一个命题，见 PES-F13 |
| 第一跳（客户端到 nginx）作为 PES 系统 | 没有处理。客户端写出到后端提交的端到端关系由主线 `ChainTrace.chain_trace_safe` 给出，不经 PES（PES-O47） |
| 关闭事件与关闭后的行为 | 不在 PES 观察中（PES-O38）。PC 的 `PCChain.model_frozen` 是链上的独立结论 |
| 内部 `SDSafeSt` 与 `Attr` | 只对与 `aseq` 运行对应的参考双端执行成立（`PESCorrEntry.pes129_state` 的形式）。对链的状态和实现的状态都不陈述 |
| 合成实例推广到真实部署 | 不推广。`pes139` 只说明前提可以同时满足、结论不空 |

### PC 评审转来的 FE、FG

| 事项 | 理论问题 | 本阶段结论 |
| --- | --- | --- |
| FE | 中间响应（`100 Continue`）能否在指定性质下隐藏 | PES 的观察只有请求方向的转发与提交，不含任何给客户端的响应。`GuarE`、`CausalE` 只读 `OFwd` 与 `ORead2`，所以在 PC 模型中把 FE 当作静默步不影响这两条结论。涉及响应的性质不在 PES 范围内 |
| FG | 时序过近似（`IStep` 允许比 C 更早读下一个请求）对迁移的影响 | 过近似的方向是 C 的行为包含于 `IStep`。`pes140_impl` 只用到符合性（轨迹包含）这一方向，`GuarE`、`CausalE` 是逐条观察的性质，沿包含迁移。依赖“不会更早发生”的性质（时序下界）不能经过近似模型迁移，记为 PES-O48 |

### 开放义务

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| PES-O44 | P3-IV-A 实例接入 PES | Profile 层已解决（`pes138`、`pes140_trace`）；实现层经 `pes140_impl` 等待 PC 符合性前提，见 PES-O45 |
| PES-O45 | 用 P3-IV-B 的组合实现定理（nginx `IStep` 与后端组合，参考系统为链）实例化 `pes140_impl` 的 `ConformsOn` 前提 | OPEN；P3-IV-B 的 `JProf` 形式与 `ConformsOn` 在 `jio` 单射下等价（`P3PC.conforms_iff_oobs`） |
| PES-O46 | 后端在 nginx 转发后保持连接（`KA_s` 的“不关闭”部分）的一般条件 | OPEN；接受与余下为空已由 `ReqFwdSp.qser_sp_all_profiles` 推出 |
| PES-O47 | 把第一跳读作 PES 系统，或把两跳合成一个 PES 系统 | OPEN |
| PES-O48 | 依赖时序下界的性质在过近似模型上的迁移 | OPEN |
| PES-O43 | `RAcc` 的弱化与必要性 | OPEN，不变；措辞按 PES-F12 修正 |
| PES-O42 | 一般参考系统的对应 | OPEN，不变 |
| PES-O38 | 关闭事件不在 P3 顺序观察中 | OPEN，不变 |
| PES-O41 | 实现系统自身状态上的内部性质 | OPEN，不变 |

## 充分、必要与等价

- 单向（充分）：
  - `PESChain.csim`、`crun_sim`、`chain_aseq`；
  - `PESChain.pes138`、`pes140_trace`、`pes140_impl`；
  - `PESChainInst.pes139_rfc`。
- 投影的事实（无前提）：`PESChain.cstep_fwd`、`cstep_got`、`crun_counts`、`hreach_crun`。
- 实例：`PESChainInst.pes139`。
- 必要性：`ViewAgree`、`KA` 是否必要没有研究。`KA` 不能省略的直观原因是：`pes125` 的构造需要读取器在每个转发后仍然活着。这只是直观理由，没有 Rocq 反例，不宣称必要。
