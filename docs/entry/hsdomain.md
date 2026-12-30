<!-- HS 执行域完整性审计 HSD：入口文档中属于这次审计的片段；见 docs/entry/README.md。HS 主线的片段在 hs.md。 -->

<!-- entry results-main 1873 -->
- **HS 执行域完整性审计 HSD-I。** 不证明新的定理。按用户 2026-12-30 的裁决，HS 的最终目标改为对 HTTP/1.1、HTTP/2、HTTP/3 分别回答 $\forall e\in Exec_{\mathrm{RFC}}^{v},\ \neg Desync_{2.0}(e)$，并在三种执行域上各给一个二值结论：双端满足 MUST 级义务、双端同时遵守 SHOULD、接收方合规而对端输入不受信任；答案为 NO 时再找必要的额外条件及其规范依据。限定域上的定理只是阶段性成果。审计同时给出可接受限制的标准：RFC 义务与版本、拓扑可以作为最终前提，额外部署策略只用于条件结论，只看正常完成、排除取消与重置、只看正文完整到达、预设边界一致、预设归属正确都不允许，HF 尚未表达的标准行为登记为覆盖缺口。现状：九格全部 OPEN；HTTP/1.1 与 HTTP/2 在 SD 2.0 一侧还没有接入（HTTP/1.1 可由 `HFXRun.xstep_lift`、`QARead.run_std` 与 `TRDesync.core_is_no_desync` 接上），HTTP/3 只有四条具体执行接到冻结的等价式。HTTP/1.1 的空闲 408 竞争（`TRKindEx.idle_astray` 是经过代理的见证）是 MUST 域与 SHOULD 域的 NO 候选，尚未在 HS 的单连接域里构造；HTTP/3 的响应先于请求（`TRDesyncThree.ahead1_astray`）须先裁定是否合规。见 [`hs-domain-audit-v1.md`](hs-domain-audit-v1.md)。

<!-- entry limitations-scope 4051 -->
- **HS 的执行域（HSD-I）**：HS 现有的 HTTP/1.1、HTTP/2、HTTP/3 结论都在限定域上，不能写成 HTTP 标准本身没有 SD 2.0 失步。过窄、会阻止最终 YES 的限制有：双端模型的客户端只写规范写法的请求（`HFClientConn.KStep`，待 HF 核对）、条件定理用到的 `HSSides.ClientSeen` 与 `HFMulti.Framings`、HTTP/2 的 `HSH2Cond.Faithful` 要求两端重置一致、HTTP/3 的声明由人工选定并排在执行末尾（`HSH3Core.acts`）；`HFLimits.CloseOn408` 是部署策略。三个版本都还没有定义接收方域。需要 HF 扩展的有 HTTP/2 与 HTTP/3 的推送、CONNECT、拒绝与 GOAWAY 的语义，HTTP/3 的 0-RTT，以及两者响应的生成来源（待 HS671 裁定）。逐项清单与 RFC 条款见 [`hs-domain-audit-v1.md`](hs-domain-audit-v1.md)。

<!-- entry roadmap-done 2661 -->
| HS 执行域完整性审计 HSD-I | 最终目标与三种执行域；可接受限制的标准；H1、H2、H3 各自的执行域定义、限制与 RFC 依据、未表达的行为、额外前提、可由已有定理消除的限制、需要 HF 扩展的语义。建议先把 HTTP/1.1 接入 SD 2.0 | [`hs-domain-audit-v1.md`](hs-domain-audit-v1.md) |

<!-- entry guide-paths 9106 -->
- 想知道 HS 的某个结论覆盖了 HTTP 标准的哪一部分、离最终目标还差什么：读 [`hs-domain-audit-v1.md`](hs-domain-audit-v1.md)（HSD-I）。先读第一、二节的三种执行域与限制标准，再读第四节的总表，最后按版本读第五至七节。
