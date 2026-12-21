# PES-F13、PES-IV-B-FINAL：PC–P3–PES 统一入口（PES141–PES145）

PES-IV-B（[`pes-v14.md`](pes-v14.md)）的联合定理 `PESChain.pes140_impl` 把实现对 PC 链的符合性 `ConformsOn` 当作前提。P3-IV-B 与 P3-IV-B-FINAL 给出了这个前提的具名定理：

- `P3NgxChain.conn_backend_conforms`：任何有 PC 证据的后端；
- `P3NgxRfc.ngx_rfc_conforms`：RFC 参考后端；
- `P3NgxRfc.joint_witness`：一条联合执行见证。

本阶段把两边接起来。对指定的实现模型实例，`ConformsOn` 不再是假设。

新增与修改的文件：

- `implementations/nginx/bridge/PESNgxChain.v`：PES141–PES143。
- `implementations/nginx/bridge/PESNgxRfc.v`：PES144。
- `theories/PESChainInst.v`：增加 PES-F13 的 `ka_b_iff`、`ka_model`。
- `scripts/check-pes.sh`：同时检查两个 bridge 文件的闭合性。

全部闭合，没有新增公理。冻结定义与定理没有修改，只被引用。

**结论。**

- `PESNgxChain.pes143`：nginx 的连接级实现模型 `PCNgxConn.IStep` 与任何对 RFC 参考后端 `BStep (spec_full_mr q)` 有 PC `Evidence` 的后端实现组合。在以下条件下，PES 观察满足 `GuarE`（写出方是 nginx 的转发）与 `CausalE`：
  - 运行在 nginx 的环境 `PCNgxConn.Env` 与后端环境 `Env2` 内；
  - 被转发的请求满足参考解析器条件 `KA_s`。
- 前提只有：
  - nginx 调用者合同的五个局部关系 `L`（主线 `PCNgxDecide.LocalContracts`）；
  - 配置条件 `hostv <> []` 与 `part` 拼回原内容；
  - 后端的 `Evidence`。
- `PESNgxRfc.pes144`：在 P3-144 的同一条联合执行 `P3NgxRfc.joint_witness` 上：
  - nginx 终态在 `Env` 内；
  - PES 观察有两个输入（两次转发）、两个输出（两次后端提交）；
  - 两次转发都满足 `KA_s`，由计算检查；
  - 观察满足 `GuarE` 与 `CausalE`。

## PES-F13：`KA_s` 的三个命题

评审要求把以下三个命题分开陈述。

| 命题 | 对象 | 形式 | 状态 |
| --- | --- | --- | --- |
| (1) `KA_s w` | 参考解析器 `spec strict` 在单个写出 `sp_w w` 的字节上的结果 | `∃ rq, spec strict (qw_bytes (sp_w w)) = OAccept rq [] false` | 可判定（`PESChainInst.ka_b_iff`）。PES144 的两次转发由计算检查。一般的 `ok_of` 请求上没有证明（PES-O46） |
| (2) 链模型中后端的关闭行为 | 链的模型后端 `spec_full_mr strict` | 单独读取该转发时整个接受且不关闭 | 与 (1) 等价（`PESChainInst.ka_model`）。这是模型层面的等价，两边都是同一个参考解析器 |
| (3) 真实后端在执行中保持连接可用 | 真实后端程序 | — | 没有任何机器证明。(1)、(2) 都不推出 (3) |

`KA_s` 在 PES 定理中的角色是终态域条件。它规定 PES 参考读取器 `of_parser (spec strict)` 的局部接受存在性（`RAcc`）在被转发的写出上可用。它不是后端实现的证据。

已修正的位置：

- `docs/pes-v14.md` PES136 的来源表：“实现证据（后端是否保持连接）”改为“参考解析器 `spec strict` 在单个写出上的性质”；
- PES140 的外部假设表同步修改。

## PES141：接口表

| `pes140_impl` 的参数 | `conn_backend_conforms` 给出的值 | 说明 |
| --- | --- | --- |
| `lim`、`early`、`hostv`、`buffering`、`part` | `ImplDecide.lim`、`early`、`hostv`、`true`、`part` | 缓冲为 `true`，与 nginx 连接模型一致 |
| `mr2` | 任意；RFC 情形为 `spec_full_mr q` | — |
| 实现 `SI`、`EI`、`InitI`、`StepI` | `PCNgxConn.ist * SI2`、`pev PCNgxConn.iev EI2`、`ParInit IInit InitI2`、`Par …`（nginx 与后端的端口组合） | P3NgxChain 的 `ParIB` |
| 标签 `lab` | `ibobs`（PC 链的完整观察） | — |
| 域 `Dom` | `fun _ x => PCNgxConn.Env hostv (fst x) /\ Env2 (snd x)` | 原样保留，没有改变 PC 环境域 |
| `ConformsOn … JStepL … Dom` | `conn_backend_conforms`（P3） | 由 nginx 的 `ngx_conn_evidence`、后端 `Evidence` 与 PC 组合推出 |

`PESNgxChain.conn_rfc_conforms` 是 RFC 情形的实例化，与 `P3NgxRfc.ngx_rfc_conforms` 是同一结论在任意后端实现上的形式。

## PES142：复用的 RFC 结论

`pes143` 中除 `ConformsOn` 以外的前提都来自 `PESChainInst`，没有新增证明：

- `faithful_tr`：`SpFull.spec_full_tr_sp`；
- `accept_stable`：`InstH1.spec_full_stable`；
- `ViewAgree req_sim`：`PESChainInst.view_rfc`；
- `RAcc`：`PESChainInst.racc_rfc`；
- `SysC`：`PESChainInst.sysc_rfc`（写出语言 `qw_ok_sp`，读取器上界 `strict`）。

## PES143：具名可观察安全定理

\[
\begin{aligned}
&\mathit{LocalContracts}(L)\land \mathit{hostv}\neq[\,]\land \mathit{part}\ \text{拼回}\land \mathit{Evidence}(I_2,\ \mathit{BStep}(\mathit{spec\_full\_mr}\,q))\\
&\land\ \mathit{HReach}(I_{\mathrm{ngx}}\parallel I_2,\ hh,\ c)\land \mathit{Env}(\mathrm{fst}\,c)\land \mathit{Env}_2(\mathrm{snd}\,c)\land \mathit{KA\_s}(\text{被转发的请求})\\
\Rightarrow\ &\mathit{GuarE}(\mathit{Wc},\ \mathit{pesh}(\mathit{proj}\ \mathit{ibobs}\ hh))\land \mathit{CausalE}(\mathit{pesh}(\mathit{proj}\ \mathit{ibobs}\ hh))
\end{aligned}
\]

- `PESNgxChain.pes143` 是 RFC 后端的形式。
- `PESNgxChain.pes143_any` 是任意后端读取器 `mr2` 的形式，另需 `faithful_tr`、`accept_stable`、`ViewAgree` 与 PES 参考读取器的 `RAcc`、`SysC`。

## PES144：同一执行见证上的实例

`PESNgxRfc.pes144` 使用 `P3NgxRfc.joint_witness` 的运行 `prun_ex`。实例的参数：

- `early = RelayClose.never`、`hostv = ChainRun.hostv_ex`、`part = ChainRun.part_ex`；
- 函数模型合同 `PCNgxDecide.lc_graph`；
- 后端是 RFC 参考后端 `BStep (spec_full_mr strict)`，其 `Evidence` 是自反的 `P3NgxRfc.bref_evidence`。

在这条运行上：

| 内容 | 值 | 依据 |
| --- | --- | --- |
| 可达 | `HReach InitW ParW h x` | `P3NgxRfc.joint_witness` |
| nginx 环境 | `PCNgxConn.Env hostv_ex (fst x)` | 同上 |
| PES 输入数（转发） | 2 | `PESNgxRfc.pes_check_ok`（计算） |
| PES 输出数（后端新增提交） | 2 | 同上 |
| `KA_s` | 两次转发都成立 | 同上，`ka_b` |
| `GuarE`、`CausalE` | 成立 | `PESNgxChain.pes143` |

这条运行同时是 P3-144 的实现层联合见证与 PES 的实例。前端是 nginx 实现模型 `IStep`，不是 nginx Profile；后端是 RFC 参考后端。

## PES145：最终依赖矩阵

| 环节 | 内容 | 证据类别 | 依据 |
| --- | --- | --- | --- |
| nginx C 源码 → `PCNgxConn.IStep` | 连接模型对应真实代码 | 人工审计与外部义务 | 主线 PC81–PC90；N13 开放；N15–N18 为假设与范围限制 |
| 调用者局部合同 `LocalContracts` | Host、首部处理、目标、关闭的局部关系 | 机器证明（函数模型），C 函数与函数模型的一致由主线证明与审计承担 | `PCNgxDecide.lc_graph`；主线证据报告 |
| `IStep` → `CNStep` | nginx 实现模型的 PC 证据 | 机器证明 | `PCNgxConn.ngx_conn_evidence` |
| 后端实现 → `BStep mr2` | 后端的 PC 证据 | 前提（`pes143`）；RFC 实例中是自反模型事实，不是后端产品证据 | `P3NgxRfc.bref_evidence` |
| 组合 → `PCChain.JStepL` | 组合实现对链的符合性 | 机器证明 | `P3NgxChain.conn_backend_conforms` |
| 链 → `aseq P1c P2c` | 链的 PES 观察包含于缓冲组合 | 机器证明；前提为后端读取器合同、`ViewAgree`、`KA` 域 | `PESChain.chain_aseq` |
| 后端读取器合同 | `faithful_tr`、`accept_stable` | 机器证明（RFC 参考解析器） | `SpFull.spec_full_tr_sp`、`InstH1.spec_full_stable` |
| `ViewAgree` | 后端提交与写出视图一致 | 机器证明（`req_sim`） | `PESChainInst.view_rfc` |
| `aseq` → `JSys` | 由局部义务构造对应 | 机器证明 | `PESCorr.pes125` |
| `SysC`、`RAcc` | PES 参考合同 | 机器证明（参考写出方与参考读取器） | `PESChainInst.sysc_rfc`、`PESChainInst.racc_rfc` |
| `KA_s` | 参考解析器在转发后不要求关闭 | 一般情形：域条件（PES-O46）；实例：计算检查 | `PESChainInst.ka_b_iff`、`PESNgxRfc.pes_check_ok` |
| `JSys` → `GuarE`、`CausalE` | PES 外部保证 | 机器证明 | `PESSys.jsys_safe`、`PESObs.pes55` |
| 配置 | `hostv <> []`、`part` 拼回、`buffering = true` | 显式假设 | `pes143` 的前提 |
| 非空性 | 一条联合执行，两次转发、两次提交 | 机器证明（计算） | `P3NgxRfc.joint_witness`、`PESNgxRfc.pes144` |
| 真实后端保持连接 | — | 没有证据 | PES-F13 命题 (3) |

### 四级成果

| 层次 | 状态 |
| --- | --- |
| nginx 连接模型符合 P3 | 已证明（P3-IV-B） |
| 联合参考 Profile（链）满足 PES 可观察保证 | 已证明（`PESChain.pes138`、`pes140_trace`） |
| nginx 实现模型与满足证据合同的后端组合满足可观察保证 | 已证明，条件为 `LocalContracts`、配置、后端 `Evidence` 与 `KA` 域（`PESNgxChain.pes143`、`pes143_any`）；RFC 参考后端上有非空实例（`PESNgxRfc.pes144`） |
| 真实 nginx 与真实后端部署满足相同保证 | 没有证明。C 源码到 `IStep` 是人工审计，真实后端没有证据，真实后端是否保持连接没有证据 |

### 结论的范围

`GuarE` 与 `CausalE` 只说第二跳（nginx 到后端）上的两件事：

- 后端第 `k` 次提交的视图（方法、目标、内容）是 nginx 第 `k` 次转发写出的视图；
- 任何前缀中提交数不超过转发数。

它们不是完整的 SD 安全定理。下面这些都没有证明：

- 客户端到最终后端的端到端身份保持。主线 `ChainTrace.chain_trace_safe` 在 Profile 层有独立结论，不经 PES。
- 真实实现上的全部 SD 安全性质。内部 `SDSafeSt`、`Attr` 只对参考双端执行陈述。
- 拒绝、关闭与上游失败行为。关闭不在 PES 观察中（PES-O38）。
- 任意配置、任意版本的代理组合。
- HAProxy 作为后端（`P3NgxChain.conn_hap_p3` 保留接口，等待 PC-III-C 的 HAProxy 证据）。

### 开放义务

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| PES-O45 | 用 P3 的组合实现定理实例化 `pes140_impl` | 已解决（`PESNgxChain.pes143`，后端证据为前提；RFC 参考后端上 `PESNgxRfc.pes144`） |
| PES-O46 | 参考解析器在一般转发后不要求关闭（`KA_s`） | OPEN |
| PES-O49 | 真实后端在执行中保持连接（PES-F13 命题 (3)） | OPEN；实现证据 |
| PES-O50 | HAProxy 作为后端的实例 | OPEN；依赖 PC-III-C 的 HAProxy `Evidence` |
| PES-O47、PES-O48、PES-O43、PES-O42、PES-O41、PES-O38 | 见 [`pes-v14.md`](pes-v14.md) | 不变 |

## 充分、必要与等价

- 等价：`PESChainInst.ka_b_iff`、`PESChainInst.ka_model`。
- 单向（充分）：`PESNgxChain.conn_rfc_conforms`、`PESNgxChain.pes143`、`PESNgxChain.pes143_any`。
- 实例：`PESNgxRfc.pes144`。
- 必要性：没有研究。
