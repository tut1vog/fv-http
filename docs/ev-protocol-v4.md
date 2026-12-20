# EV 研究协议 v4（EV-IV：实现保证）

本协议在任何 EV-IV 结果之前单独提交，提交后按哈希冻结。它不修改 v1–v3，只增加 EV-IV 的规则，并完成 EV-F05、EV-F06。v1–v3 中没有被本协议更正的规则继续有效。

## 1. 研究问题

核心问题：对一个具有明确版本、配置和源码范围的真实 HTTP 软件，fv-http 究竟能够提供哪些机器可检查的安全保证？

| 编号 | 问题 | 任务 |
| --- | --- | --- |
| RQ23 | 评价对象、配置、源码范围、目标性质与可信基是什么？ | EV31 |
| RQ24 | nginx、HAProxy、curl 各有哪些实现证明，覆盖到哪里？ | EV32 |
| RQ25 | `ImplSecure.impl_no_smuggle` 依赖哪些底层证明，依赖是内核级的还是文档级的？ | EV33 |
| RQ26 | 原始源码、预处理结果、Clight、函数模型之间的对应有什么证据？ | EV34 |
| RQ27 | 每个被调合同是已证、假设、人工确认还是未解决？ | EV35 |
| RQ28 | 主要定理的前提是否在同一实例上联合满足？ | EV36 |
| RQ29 | 各层证明的输入输出、状态、观察关系与共享前提是否对上？ | EV37 |
| RQ30 | 按 R3a–R3d，具体保证各是什么等级？ | EV38 |
| RQ31 | 相较源码审阅、规范声明与已有测试，增加了什么可验证的知识？ | EV39 |

EV40 汇总为实现保证矩阵、未解除义务与允许公开主张的结论。本轮允许大量 `UNKNOWN`；EV 不替其他分支补齐证明义务，只评价。

## 2. 评价对象的冻结（EV31）

- 主要对象：nginx 1.31.10（GitHub 标签 `release-1.31.10`），配置为 `docs/impl-refinement.md` T9 列出的默认反向代理配置，源码范围为 `implementations/nginx/units.tsv` 登记的单元与文件。
- 工具链按 `flake.nix` 的 `.#nginx`：Rocq 9.1.1、VST 2.17、CompCert 3.18（`arm64-macosx` 配置；`ngx_http_proxy_create_request-proof` 用 `x86_64-linux` 配置）。桥接层用 Rocq 9.3（dune）。
- 目标性质：`ImplSecure.impl_no_smuggle` 的结论（后端第 i 个请求与客户端第 i 次写出按 `R_chain req_sim hostv` 对应），以及它的作用域版本 `ImplScope.impl_chain_secure_scoped`、任意字节版本 `ImplRaw.impl_raw_secure`。
- 评价基于固定的 fv-http 提交（写在结果轮次的 `basis` 中）。代码层 VST 证明的机器检查以 CI 任务 `nginx-vst` 在某个提交上的成功记录为证据，并记录该提交与评价提交之间实现目录是否有改动。

## 3. 依赖链的种类（EV33、EV37）

依赖链的每一条边标一种：

| 种类 | 含义 |
| --- | --- |
| `kernel` | Rocq 内核检查的证明项引用（`impl-deps-term.py` 或同类工具在 CI 中核对） |
| `source_scan` | 源码引用扫描（`impl-deps.py`），不是证明项级 |
| `shared_source` | 两个证明在不同工具链下编译同一份源文件，由文件哈希登记连接，不是同一个证明项 |
| `manual` | 人工核对 |
| `premise` | 作为定理前提出现，没有证明 |

从组合定理到 C 代码的路径上只要有一条边不是 `kernel`，组合结论就不能作为 `ESTABLISHED` 的实现保证。

## 4. EV-F06：R3 分为四个维度

| 维度 | 含义 |
| --- | --- |
| R3a | 实现模型满足规约 |
| R3b | 具体源码精化到实现模型 |
| R3c | 源码版本、构建选项与配置对应 |
| R3d | 外部函数合同与环境假设得到解除 |

- R3 = min(R3a, R3b, R3c, R3d)。登记的 R3 不得高于这个最小值。
- R3 至少为 `CONDITIONAL` 时必须登记四个维度。每个维度要有证据；`ESTABLISHED` 的维度要求证据状态为 Established，且没有未解除的假设。
- R3 = `ESTABLISHED` 要求四个维度全部 `ESTABLISHED`。
- 这一规则同样适用于 `remediation.json` 的新条目与 `implementation.json`。

## 5. EV-F05：外部先例的直接核查

- 对 N3 候选的最接近先例，改为直接源码核查：固定提交、提交日期、定理原文，取得方式记为 `git_source`。
- 来源条目可以 `supersedes` 旧条目，旧条目保留。
- 先例核查后重新评价语义差异；需要收窄的贡献以新版本登记（`supersedes`），旧版本与旧评价保留。N3 不升级为 N4。

## 6. 实现证明的主张

- 新增主张对象 `implementation_proof`：关于 fv-http 自身证明结构的主张。它的 `SUPPORTED` 或 `REFUTED` 可以只依据实现审计记录（`evidence.audit` 引用 `implementation.json` 的条目），不要求外部事实；其他对象仍按 v1 规则 4。
- 引用的形式名可以在 `theories/` 或 `implementations/` 下声明。

## 7. 检查规则（新增）

17. `implementation.json`：层、依赖边、合同统计、R3 维度的结构与引用完整；合同统计与 `implementations/nginx/callee-contracts.tsv`、`contract-links.tsv` 一致；路径上有非 `kernel` 边时组合层不得 `ESTABLISHED`；整文件冻结。
18. R3 分维规则（第 4 节），对 `remediation.json` 与 `implementation.json` 都适用。
19. 来源的 `supersedes` 指向已有来源。
20. `docs/ev-v4.md` 的汇总块与数据一致。

## 8. 独立性

本轮沿用四维独立性。实现证明由 fv-http 的其他分支写成，EV 的审计由同一代理完成，所以标注者与评价者都是 `no`。协议先于结果单独提交并推送；git 历史由同一方控制。
