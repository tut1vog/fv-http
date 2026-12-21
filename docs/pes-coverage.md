# PES 1.0 覆盖范围（PES148）

本文件是 PES-IV-C 的覆盖审计（[`pes-v16.md`](pes-v16.md) PES148），列出 PES 的已证结论各自覆盖的语义域与层次。状态取以下值之一：

- 已证：有闭合的 Rocq 定理。
- 单向：只有一个方向。
- 受限：只在注明的域上成立。
- 假设：以前提形式出现。
- 未覆盖：没有结论。

## 一、四种迁移（ES-FINAL 一线）

| 语义域 | Profile / 组件层 | ES 合同字段 | ES-FINAL 结论 | 主要定理 | 未覆盖与限制 |
| --- | --- | --- | --- | --- | --- |
| 完整缓冲 | 翻译器 Profile 与 ES 路径只在输入消息层、抽象请求层单向对应 | 编解码同步 `c_sy_init`、`c_sy_step` 由组件推出；`c_info`、`c_ctx` 分解，`c_hv` 等价改写 | 由组件合同加 7 项原样字段恢复四项结论（`pes69_final`） | `PESCodec.pes63`、`pes64`、`PESTrans.pes66`、`PESMigrate.pes69_final` | 接受与拒绝不一致（`pes66_gap`，模型范围差异，不是安全反例）；输出序列无对应；翻译器与 ES 的字节层对应（O28）；`PlanOk`（O25、O31） |
| 流式 | P3-III-C2-A 的流式翻译器与验证器 | `c_mono`、`c_fin`、`c_iv` 全称推出；`c_prefix` 只在 `fin` 产生的合法请求上推出；`c_lim` 是策略 | `pes89_final` | `PESStream.pes83`–`pes88_prefix_strict`、`PESStreamMigrate.pes89_final` | `c_prefix` 字段仍是 ASSUMED（O32）；`iv` 投影前提（O33）；实现证据（O35） |
| 响应 | P3-III-C2-B 的响应读取器与提前响应组件 | `c_online`、`c_ef` 全称推出 | `pes99_final`（只剩 `PrefixC`、`LimC`） | `PESResp.pes95_online`、`pes96`、`PESEntry.pes99_final` | 只有安全方向，不保证响应被读出，不约束 `kp`（O37）；实现证据（O35） |
| 合法域迁移 | 以合法请求为请求类型的实例 | `c_prefix` 以合法域条件代替（F11-B 中 ASSUMED 为 0） | 原实例上四项结论成立（`pes109`），从组件合同出发也成立 | `PESEntry.pes99_legal_final`、`PESExec.zstep_sim`、`zr_sim`、`PESExec.pes109`、`PESExecEntry.pes109_components` | 依赖到合法请求实例的单向模拟；字段本身仍不能由组件推出 |

这四种迁移的结论都是 ES-FINAL 的四项结论，都在 `ESE2E` 的路径语义中，没有到 `JSys` 或 SD 观察的投影（O2）。

## 二、单连接请求方向（SD 与观察一线）

| 范围 | 层次 | 状态 | 主要定理 |
| --- | --- | --- | --- |
| 单跳、无状态读取器 | Profile 契约 → SD v1.0 边界 | 已证（条件 `CompatB`） | `PESH1.pes09_h1`、`pes09_ext` |
| 有契约的前端 | 写出契约 + 读取契约 → SD 与归属 | 已证 | `PESWriter.pes18` |
| 有状态读取器 | 可达状态上的局部契约 → SD | 已证 | `PESState.pes28` |
| 与 P3 增量语义 | 执行 ↔ 增量路径 | 单向两个方向，不含输入结束 | `PESInc.pes37`、`pes38`、`pes39` |
| 两端有状态 | 双端执行 → SD 与按实际运行的归属 | 已证 | `PESJoint.pes48` |
| 外部观察 | 系统契约 → `Guar`、`Causal` | 单向可靠性 | `PESObs.pes55` |
| P3 系统 | `JSys`；异步精化 → 观察保证 | 已证（对应合同为前提） | `PESSys.pes113`、`PESSysEntry.pes119` |
| 局部义务 | `WSim`、`RAcc`、`P2View` → `StateCorr` | 已证（`aseq` 形状） | `PESCorr.pes125` |
| PC 链第二跳 | 链 → `aseq` → `GuarE`、`CausalE` | 已证（接受域 `KA`） | `PESChain.chain_aseq`、`pes138`、`pes140_impl` |
| nginx 实现模型 ‖ 后端 | PC 符合性来自 P3 的组合实现定理 | 已证（后端证据为前提） | `PESNgxChain.pes143` |
| 非空实例 | P3 联合执行见证（两次转发、两次提交） | 已证 | `PESNgxRfc.pes144` |

## 三、未覆盖的范围

| 范围 | 状态 | 编号 |
| --- | --- | --- |
| 响应方向的 PES 系统 | 未覆盖（只有 ES-FINAL 一线的响应合同） | O2、O37 |
| 关闭事件 | 不在顺序观察中 | O38 |
| 第一跳与两跳合成 | 未覆盖 | O47 |
| 多连接、连接池 | 未覆盖 | O1 |
| 输入结束 | 未覆盖 | O16 |
| 非确定读取器 | 未覆盖 | O11 |
| HAProxy 后端 | 未覆盖 | O50 |
| 真实后端保持连接 | 未覆盖（实现证据） | O49 |
| 实现系统自身的内部状态 | 只对对应参考执行陈述 | O41 |
| 活性与进展 | 未覆盖（`RAcc` 只是局部接受存在性条件，PES-F12） | O43 |

## 四、证据层次

| 层 | 内容 | 证据性质 |
| --- | --- | --- |
| 模型定理 | 上面所有已证结论 | Rocq 闭合，无公理 |
| 实现模型 | nginx `IStep`、局部合同 | 模型层；C 源码到 `IStep` 是人工审计（PC81–PC90，N13 开放） |
| 后端证据 | RFC 参考后端的 `bref_evidence` | 自反的模型事实，不是产品证据 |
| 真实软件 | 无 | 本项目不在真实软件或环境中复现 |
