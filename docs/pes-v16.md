# PES-IV-C：PES 1.0 安全结论与依赖审计（PES146–PES155）

本阶段为 PES 1.0 冻结做准备，不开展新的大规模证明。新增的 Rocq 内容只有两个文件：

- `theories/PESRel.v`：PES149 中缺少的几条性质关系，包括两条无条件蕴含和五个机器反例。
- `implementations/nginx/bridge/PESPreFreeze.v`（PES-FINAL 中改名为 `PESFinal.v`）：统一基线入口。它加载全部 PES 理论和两个 nginx 桥接，为 84 条候选主陈述各给一个别名。

新增三个脚本：

| 脚本 | 作用 | 记录 |
| --- | --- | --- |
| `scripts/pes-freeze.py` | 候选冻结清单。用 `Check` 打印候选陈述，用 `Print` 打印核心定义及其闭包，每段文字附 SHA-256 | `pes-v1-candidate.txt`（PES-FINAL 中由 [`pes-v1-frozen.txt`](pes-v1-frozen.txt) 取代，264 段文字不变） |
| `scripts/pes-deps.py` | 用 `Print All Dependencies` 记录 `pes143`、`pes144` 的实际证明依赖 | [`pes-deps.txt`](pes-deps.txt) |
| `scripts/pes-audit.sh` | 统一审计入口：`check-pes.sh`，`PESPreFreeze` 每个别名闭合，再加上面两项 `--check` | — |

覆盖范围另见 [`pes-coverage.md`](pes-coverage.md)。

## PES146：核心定理与跨模块依赖

`PESPreFreeze.v` 按阶段列出候选主陈述，共 84 条。每条别名就是原定理的证明项，所以 `Print Assumptions` 的结果与原定理相同。

| 阶段 | 候选陈述 | 类型 |
| --- | --- | --- |
| PES-I | `PESH1.pes09_h1`、`pes09_ext`、`contract_not_compat`、`pes_vacuous`、`PESContracts.pes06_contracts` | 充分（单跳 SD）；反例（相容前提不能去）；分类 |
| PES-II-A | `PESWriter.pes18`、`pes18_rfc`、`compat_independent` | 充分；反例 |
| PES-II-B | `PESState.pes28`、`pes29_writer`、`scontract_iff`、`pes21_not_h1` | 充分；等价（合同形式）；反例 |
| PES-II-C | `PESInc.pes37`、`pes38`、`pes39`、`pesf02_gap` | 正向、反向模拟（不是等价）；反例 |
| PES-III-A、F04 | `PESJoint.pes48`、`pes41_gap`、`PESJointInstance.pesf04` | 充分；反例；合成实例 |
| PES-III-B | `PESObs.pes54`、`pes55`、`pes56_nonunique`、`pes58`、`pes59` | 投影保留信息；单向可靠性；反例 |
| PES-III-C1 | `PESCodec.pes63`、`pes64`、`pes64_domain`、`pes68_echo_lost`、`PESCross.pes65_info`、`pes67_ctx`、`PESTrans.pes66`、`pes66_gap`、`PESMigrate.pes69_final` | 充分；适用域反例；单向对应；模型差异 |
| PES-III-C1-B | `PESDomain.pes73`、`pes74`、`pes75_not_global`、`pes77`、`PESJointInv.pes78_jinv` | 受限域迁移；反例；复合条件 |
| PES-III-C2-A | `PESStream.pes83`–`pes87`、`pes88_prefix_strict`、`PESStreamMigrate.pes89_final` | 充分；严格性反例；独立性 |
| PES-III-C2-B | `PESResp.pes95_online`、`pes96`、`PESEntry.pes99_final`、`pes99_legal_final` | 充分；两个入口 |
| PES-III-D1 | `PESExec.pes109`、`PESExecEntry.pes109_components` | 原实例上的合法域结论 |
| PES-III-D2 | `PESSys.pes113`、`pes112`、`pes116_iff`、`jsys_safe`、`pes117_det`、`pes117_nondet`、`pes118`、`PESSysEntry.pes119`、`pes119_ord`、`pes119_state`、`pes119_instance` | 等价（`pes113`、`pes116_iff`）；充分；反例；合成实例 |
| PES-IV-A | `PESCorr.pes125_state`、`pes125`、`pes127_close`、`PESCorrEntry.pes129`、`pes130_on`、`pes128_instance` | 由局部义务构造对应；关闭事件的范围；无界合成实例 |
| PES-IV-B | `PESChain.chain_aseq`、`pes138`、`pes140_impl`、`PESChainInst.pes139_rfc`、`pes139` | 充分（Profile 层与实现层）；非空实例 |
| PES-IV-B-FINAL | `PESChainInst.ka_model`、`PESNgxChain.pes143`、`PESNgxRfc.pes144` | 等价（`KA_s` 与链模型后端不关闭）；具名定理；非空实例 |
| PES-IV-C | `PESRel.rel_sd_attr`、`rel_attr_guar`、`rel_sd_guar` 与五个反例 | 见 PES149 |

跨模块的证明链如下：

1. 单跳与有状态：`PESH1` → `PESWriter` → `PESState`（SD 结论，复用 `SDCarrier`、`SDTrans` 等 SD 模块） → `PESJoint`（双端执行） → `PESObs`（外部观察，`pes55`）。
2. P3 系统层：`PESSys` 把双端执行读作 P3 系统 `JSys`（`pes113`），`jsys_safe` 由 `pes55` 得到。`PESSysEntry` 由 P3 的异步系统精化推出结论。`PESCorr`、`PESCorrEntry` 改由局部义务构造对应（`pes125`、`pes130_on`）。
3. PC 链：`PESChain` 把链的第二跳投影到 `JSys` 的观察（`chain_aseq`），经 `pes130_on` 得到 `pes138`。PC 符合性形式是 `pes140_impl`。
4. nginx 实现：`PESNgxChain.pes143` 用 `P3NgxChain.conn_backend_conforms` 实例化 `pes140_impl` 的符合性前提。`PESNgxRfc.pes144` 用在 P3 的联合执行见证上。
5. ES-FINAL 一线（PES-III-C1 到 PES-III-D1）与上面的链相互独立：它接到 `ESE2E.E2EContracts`，不经 `JSys`。

## PES147：ES-FINAL 的字段矩阵与结论依赖矩阵

本阶段没有改动 PES-F11 的两张矩阵（[`pes-v12.md`](pes-v12.md)）。`scripts/check-pes-matrix.py` 重新核对后结果相同：

| 矩阵 | DERIVED | DECOMPOSED | EQUIVALENT | ASSUMED | LEGAL_DOMAIN | POLICY |
| --- | --- | --- | --- | --- | --- | --- |
| F11-A 原始字段 | 11 | 2 | 1 | 1（`c_prefix`） | — | 1（`c_lim`） |
| F11-B 结论依赖 | 11 | 2 | 1 | 0 | 1（`c_prefix` 的合法域形式） | 1（`c_lim`） |

最终核对的结论：

- `c_prefix` 字段本身仍是 ASSUMED（PES-O32）。只在结论层面由 `PESExec.pes109` 以合法域条件代替。
- `c_lim` 是执行策略，不由组件推出（`PESStream.pes87`）。
- `c_info`、`c_ctx` 是分解（DECOMPOSED），`c_hv` 是等价改写（EQUIVALENT），三者不计为假设的消除。
- nginx 一线的具名定理不引用任何 ES 模块（PES150），所以这两张矩阵只描述 ES-FINAL 一线，不能用来评价 `pes143`、`pes144`。

## PES148：覆盖范围

详见 [`pes-coverage.md`](pes-coverage.md)。总结如下：

- 完整缓冲：ES 路径与翻译器 Profile 只在请求层单向对应（`PESTrans.pes66`），接受与拒绝不一致（`pes66_gap`）。输出序列没有对应。
- 流式：`c_mono`、`c_fin`、`c_iv` 在全称范围上由组件推出。`c_prefix` 只在合法域上推出，`c_lim` 是策略。
- 响应：`c_online`、`c_ef` 由组件推出，只有安全方向（PES-O37）。
- 合法域迁移：原实例上 ES-FINAL 的四项结论在合法域前缀合同下成立（`pes109`），依赖到合法请求实例的单向模拟。
- 这四种迁移都属于 ES-FINAL 一线。nginx 一线只覆盖请求方向的第二跳，不含响应。

## PES149：性质关系矩阵

六个性质定义在三类对象上：

| 性质 | 对象 | 定义 |
| --- | --- | --- |
| `GuarE W h` | 顺序观察 `h : list (X + Vw)`，写出方模型 `W` | 写出方在观察到的输入上有一次运行，其输出视图延伸观察到的提交 |
| `CausalE h` | 顺序观察 | 每个前缀中提交数不超过输入数 |
| `AttrE W h` | 顺序观察，写出方模型 | 写出方在观察到的输入上的每一次运行都解释观察到的提交 |
| `Attr W B j` | 双端执行的末状态 | 第 `n` 个提交是实际运行第 `n` 步输出的视图 |
| `SDSafeSt s h` | 双端执行的 ES 状态与迹 | SD 边界安全的五项 |
| `ESE2E.EndToEndSafe` | ES-FINAL 的路径状态（HTTP/2 前端、编解码、多跳） | INV231 的端到端结论 |

顺序观察与双端执行之间有确定的联系：`JSys W B` 的顺序观察恰好是双端执行的 `oseq (ohist (j :: t))`（`PESSys.pes113`）。所以前五个性质可以比较。`EndToEndSafe` 所在的路径状态与 `JSys`、`JExec` 之间没有定义过投影（PES-O2）。

下表中“A ⇒ B”的状态取以下之一：

- PROVED：在注明的对象上无条件成立。
- CONDITIONAL：在附加前提下成立。
- DISPROVED：有 Rocq 反例，反例在注明的研究域内。
- OPEN：没有证明，也没有反例。
- NOT_COMPARABLE：两者之间没有定义过对象间的投影。

NOT_COMPARABLE 只说明现在无法陈述这一蕴含，不表示两者互不蕴含。

| A ⇒ B | 状态 | 依据与范围 |
| --- | --- | --- |
| `GuarE` ⇒ `CausalE` | DISPROVED | `PESRel.rel_guar_not_causal`：写出方 `wnd`，观察 `[inr v; inl tt]`。`GuarE` 只读输入与提交序列，`CausalE` 读交错顺序 |
| `CausalE` ⇒ `GuarE` | DISPROVED | `PESRel.rel_causal_not_guar`：空观察，没有初始状态的写出方 `wnone`（来自 `PESSys.pes115_writer_needed`） |
| `GuarE` ⇒ `AttrE` | CONDITIONAL / DISPROVED | 写出方确定（`WDet`）时成立（`PESSys.pes117_det`）；非确定写出方上不成立（`PESSys.pes117_nondet`） |
| `AttrE` ⇒ `GuarE` | DISPROVED | `PESRel.rel_attr_not_guar`：写出方在观察到的输入上没有运行时，`AttrE` 空真 |
| `CausalE` ⇒ `AttrE` | DISPROVED | `PESRel.rel_causal_not_attr`：与 `pes117_nondet` 同一观察 |
| `AttrE` ⇒ `CausalE` | DISPROVED | `PESRel.rel_attr_not_causal` |
| `SDSafeSt` ⇒ `Attr`（同一条双端执行） | PROVED | `PESRel.rel_sd_attr`：`SDSafeSt` 的第一项就是 `attr_of` 需要的视图前缀 |
| `Attr` ⇒ `SDSafeSt` | OPEN | `Attr` 只讲提交的来源，不讲消费记录与 SD 结构 |
| `Attr` ⇒ 该执行观察上的 `GuarE` | PROVED | `PESRel.rel_attr_guar` |
| `SDSafeSt` ⇒ 该执行观察上的 `GuarE` | PROVED | `PESRel.rel_sd_guar` |
| `Attr` 或 `SDSafeSt` ⇒ 该执行观察上的 `CausalE` | OPEN | 在 `SysC` 下 `CausalE` 单独成立（`PESObs.pes55`），但这不是从 `Attr` 推出 |
| `Attr` 或 `SDSafeSt` ⇒ 该执行观察上的 `AttrE` | OPEN | 写出方确定时可以经 `GuarE` 与 `pes117_det` 得到（CONDITIONAL，`WDet`）；一般情况没有研究 |
| `GuarE`、`CausalE`、`AttrE` ⇒ 某条对应执行的 `Attr`、`SDSafeSt` | OPEN；CONDITIONAL（`StateCorr`、`SysC`） | 观察不决定内部执行（`PESSys.pes114_hidden`），这只是构造反例的前提，不是反例本身。`PESSys.pes117_internal` 在状态对应与系统契约下给出对应参考执行的 `SDSafeSt`、`Attr`，结论来自 `SysC`，不来自观察性质（PES-O41） |
| 上述任一 ⇔ `EndToEndSafe` | NOT_COMPARABLE | 没有从 ES 路径状态到 `JSys`、`JExec` 的投影（PES-O2） |

在 `SysC` 之下，`JSys` 的每条顺序观察同时满足 `GuarE` 与 `CausalE`（`PESSys.jsys_safe`）。写出方确定时还满足 `AttrE`。每条双端执行同时满足 `SDSafeSt` 与 `Attr`（`PESObs.pes59`）。上表中的反例都不是 `SysC` 下 `JSys` 的观察，它们说明的是性质之间的逻辑关系，不说明 PES 的已证系统会违反这些性质。

## PES150：`pes143`、`pes144` 的实际证明依赖

依据是 `Print All Dependencies`。它沿证明项（包括不透明的证明）传递展开，记录在 [`pes-deps.txt`](pes-deps.txt)。

**实际证明依赖。** 下表是 `pes144` 的情况；`pes143` 的依赖是其子集，少了 `PESNgxRfc`、`P3NgxRfc`、`ChainRun`、`PCNgxConnRun`、`RelayClose` 五个模块（见证与运行检查只属于 `pes144`）。

| 层 | 证明实际用到的模块 | 关键常量 |
| --- | --- | --- |
| PES | `PESChain`、`PESChainInst`、`PESCorr`、`PESCorrEntry`、`PESH1`、`PESJoint`、`PESObs`、`PESState`、`PESSys`、`PESWriter`、`PESNgxChain`、`PESNgxRfc` | `pes140_impl`、`chain_aseq`、`pes138`、`pes130_on`、`pes125`、`jsys_safe`、`pes113`、`pes55`、`pes48`、`pes28` |
| P3 | `P3ADec`、`P3Async`、`P3Chain`、`P3Compose`、`P3Core`、`P3Embed`、`P3NgxChain`、`P3NgxRfc`、`P3Ord`、`P3PC`、`P3System` | `P3NgxChain.conn_backend_conforms`、`conn_backend_p3`、`P3Chain.evid_sys_oobs`、`P3PC.conforms_oobs`、`P3NgxRfc.joint_witness`、`bref_evidence`；`P3Async.aseq` 与 `P3ADec`、`P3Ord` 中的观察定义与引理 |
| PC 与 nginx 桥接 | 31 个模块，包括 `PCNgxConn`、`PCNgxFinal`、`PCNgxDecide`、`PCNgxCover`、`ImplConn`、`CallerHandoff` | nginx 局部合同与连接级实现模型 |
| SD | 13 个模块（`SDCarrier`、`SDTrans`、`SDCorrespondence` 等） | 经 `PESState.pes28` 进入 |
| ES、INV | 只有 `INVCore`、`INVEvent` | 迁移系统与事件投影；不引用任何 `ES*` 模块 |

**理论架构关系（证明没有使用）。** `scripts/pes-deps.py` 对每一项检查它是否出现在依赖中：

| 结果 | 关系 | 状态 |
| --- | --- | --- |
| P3 的一般系统精化：`P3ADec.async_system_refines`、`async_system_vobs`、`P3Ord.async_system_oobs`、`P3System.system_refines`、`P3Async.p3_async_baseline` | PES-III-D2 的统一定理以它们为前提 | NOT USED |
| `PESSysEntry.pes119`、`pes119_ord`、`pes119_state`；`PESCorrEntry.pes129` | 早期统一入口 | NOT USED |
| `PESSys.pes112`（到异步组合的观察包含） | 参考系统的形状 | NOT USED |
| `PESChainInst.pes139_rfc`、`pes139`、`ka_model` | 同一后端的另一个实例与 `KA_s` 的解释 | NOT USED |
| `PESH1.pes09_h1`、`PESWriter.pes18`、`PESObs.pes59`、`ILSD.sd_safe_me` | 单跳与 SD v1.0 的统一定理 | NOT USED（SD 模块经 `pes28` 进入） |
| `ESFinal.es_final`、`ESE2E.es350`、`ESE2E.EndToEndSafe` | ES-FINAL 一线 | NOT USED |

结论：当前的具名证明经 P3 桥接中的 PC 链级符合性定理（`conn_backend_conforms`，经 `P3Chain.evid_sys_oobs`、`P3PC.conforms_oobs`）进入 PES。它没有使用 P3 的一般系统精化定理，也没有使用 ES-FINAL。这些都只是理论架构上的关系，不是 `pes143`、`pes144` 必不可少的依赖。

“没有使用”只说明当前证明项不引用它们，不说明它们对这一结论不必要。也就是说，没有证明不存在需要它们的其他证明。

## PES151：前提、假设、条件与投影损失

| 类别 | 内容 | 出现位置 |
| --- | --- | --- |
| 实现前提 | nginx 局部合同 `PCNgxDecide.LocalContracts`；后端 PC `Evidence`（RFC 参考后端上是自反的模型事实 `bref_evidence`，不是产品证据）；C 源码到 `IStep` 是人工审计（PC81–PC90，N13 开放） | `pes143` 的前提 |
| 模型假设 | 一条连接、一个前端、一个后端，单向 FIFO 缓冲；有状态读取器的读取是确定函数（`Graph`）；写出方每个输入恰好一次写出；后端读不到 EOF；只有有限运行与安全性质 | `JExec`、`JSys`、`CompTrace` |
| 环境条件 | nginx 的 `Env`、后端的 `Env2` 与执行域 `DomP`；`pes144` 只在 `HReach` 且 `Env hv` 的见证上 | `pes143`、`pes144` |
| 策略条件 | 配置 `hostv`、`part` 与其条件 `Hh`、`Hp`；被转发请求满足 `KA_s`（参考解析器整个接受且不关闭，PES-F13）；ES-FINAL 一线的 `c_lim` | `pes143` 的结论域 |
| 观察投影损失 | 关闭事件不在 P3 顺序观察中（PES-O38）；观察不决定内部执行（`pes114_hidden`）；`VObs` 丢失交错顺序（`P3Ord.vobs_loses_order`），只对 `Causal` 无害（`pes116_iff`）；转发不是观察中的提交（`PESChain.cstep_got`）；ES 路径没有外部观察投影（PES-O2） | PES113–PES118、PES132 |

## PES152：PES-O1–PES-O50 的最终状态与后续归属

归属说明：

- PC：实现证据。
- MT：理论能力边界，转到数学基础线。
- 后续版本：语义扩展。
- 关闭：已解决。

编号 PES-O7 没有使用。

| 编号 | 内容（简） | 最终状态 | 归属 |
| --- | --- | --- | --- |
| O1 | 有限连接池 | OPEN | 后续版本 |
| O2 | ES-FINAL 的外部观察投影 | OPEN | 后续版本 |
| O3 | 偏差写方的相容条件 | 部分解决（`qw_ok`、`RecvL`） | 后续版本 |
| O4 | 第 8–11、15 项合同在 P3 对象上的推导 | 由 PES-III-C 系列取代，见 F11 矩阵 | 关闭 |
| O5 | 相容条件的最弱性 | OPEN | MT |
| O6 | 模型中 `I` 与真实实现的一致性 | 外部义务 | PC |
| O8 | 写出方 Profile | OPEN | 后续版本 |
| O9 | 前端读取侧 | OPEN | 后续版本 |
| O10 | 共享上界 `b` 的最弱性（写出方一侧已解决） | 部分解决 | MT |
| O11 | 非确定读取器状态 | OPEN | 后续版本 |
| O12 | `SExec` 与 P3 增量语义 | 解决 | 关闭 |
| O13 | Profile v2 逐状态契约 | OPEN | 后续版本 |
| O14 | 有状态写出方 | 解决 | 关闭 |
| O15 | 局部契约的最弱性 | OPEN | MT |
| O16 | 输入结束的对应 | OPEN | 后续版本 |
| O17 | 反向模拟的完整性 | OPEN | MT |
| O18 | `PFStable` 合同实例的刻画（主要部分已解决） | 部分解决 | MT |
| O19 | 写出方输出形状 | OPEN | 后续版本 |
| O20 | 两端有状态的实例 | 解决 | 关闭 |
| O21 | PES 结果登记到资产登记表 | OPEN | 后续版本（AR） |
| O22 | 读取器状态的可辨识条件 | OPEN | MT |
| O23 | 有状态读取器接入 ES-FINAL 合同记录 | OPEN | 后续版本 |
| O24 | 观察上的完整性方向 | OPEN | MT |
| O25 | `PlanOk` | OPEN（范围已缩小） | 后续版本 |
| O26 | 编码器选择的投影 | OPEN | 后续版本 |
| O27 | `XIntent` 的来源 | OPEN | 后续版本 |
| O28 | 翻译器 Profile 与完整缓冲路径 | OPEN | 后续版本 |
| O29 | `KBy` 下的合同保持 | OPEN | MT |
| O30 | ES350 链的受限域版本 | OPEN | 后续版本 |
| O31 | `PlanOk` 的必要性 | OPEN | MT |
| O32 | `c_prefix`（字段 ASSUMED，结论 LEGAL_DOMAIN） | 不变 | 后续版本 |
| O33 | `pes86` 的 `iv` 前提能否弱化 | OPEN | MT |
| O34 | `c_online`、`c_ef` 的组件来源 | 解决 | 关闭 |
| O35 | 实际实现满足流式、响应组件合同 | EVIDENCE_GAP | PC |
| O36 | 原实例的执行对应 | 解决 | 关闭 |
| O37 | `c_online` 的活性方向与 `kp` | OPEN | 后续版本 |
| O38 | 关闭事件不在顺序观察中 | OPEN | 后续版本 |
| O39 | 对应合同的独立构造 | `aseq` 形状解决；一般形状转为 O42 | 关闭 |
| O40 | `pes112` 的反方向 | UNKNOWN | MT |
| O41 | 实现系统自身状态上的内部性质 | OPEN | MT |
| O42 | 一般参考系统的对应 | OPEN | MT |
| O43 | `RAcc` 接受义务的弱化与实现证据 | OPEN | PC（证据）、MT（弱化） |
| O44 | P3-IV-A 实例接入 PES | 解决（经 O45） | 关闭 |
| O45 | 以 P3 组合实现定理实例化 `pes140_impl` | 解决 | 关闭 |
| O46 | 参考解析器在一般转发后不要求关闭 | OPEN | 后续版本 |
| O47 | 第一跳或两跳合成的 PES 系统 | OPEN | 后续版本 |
| O48 | 依赖时序下界的性质的迁移 | OPEN | MT |
| O49 | 真实后端保持连接 | OPEN | PC |
| O50 | HAProxy 作为后端的实例 | OPEN | PC（依赖 HAProxy `Evidence`） |

没有一项会阻塞 PES 1.0 冻结。冻结的是已证陈述及其前提；以上各项都表现为陈述中显式的前提，或者表现为范围限制。

## PES153：面向 MT 的说明

**语义对应。**

| 对应 | 形式 | 定理 |
| --- | --- | --- |
| 双端执行 ↔ P3 系统 `JSys` | 等价（顺序观察 = 去掉关闭事件的 `ohist`） | `PESSys.pes113` |
| 有状态 ES 执行 ↔ P3 增量语义 | 正向、反向模拟，不是等价 | `PESInc.pes37`、`pes38` |
| 缓冲组合 `aseq P1 P2` → `JSys` | 单向（状态对应 → 顺序观察包含） | `PESCorr.pes125_state`、`pes125` |
| PC 链第二跳 → `aseq` | 单向（接受域上的顺序观察包含） | `PESChain.chain_aseq` |
| nginx 实现 ‖ 后端 → 链 | 单向（PC 符合性） | `P3NgxChain.conn_backend_conforms` |
| ES 路径 → `JSys` | 未定义 | PES-O2 |

**观察充分性。**

- `GuarE` 只读输入与提交序列（`pes114_guar_vobs`）。
- `CausalE` 在单条观察上依赖交错顺序（`pes114_causal_order`），在整个系统上由可见观察决定（`pes116_iff`）。这依赖“一步内输入在前”的约定，换成另一种约定时没有证明。
- `AttrE` 需要写出方确定（`pes117_det`、`pes117_nondet`）。
- `Attr`、`SDSafeSt` 不在外部观察中（`pes114_hidden`）。

**已知不蕴含关系**，全部有 Rocq 反例：

- `GuarE` ⇏ `CausalE`，`CausalE` ⇏ `GuarE`：`rel_guar_not_causal`、`rel_causal_not_guar`。
- `GuarE` ⇏ `AttrE`：`pes117_nondet`。
- `AttrE` ⇏ `GuarE`，`AttrE` ⇏ `CausalE`，`CausalE` ⇏ `AttrE`：`rel_*`。
- 组件契约 ⇏ 相容：`contract_not_compat`、`compat_independent`、`pesf05_contract_not_compat`。
- 有状态合同 ⇏ 后继稳定性：`pesf02_gap`。
- 受限域合同 ⇏ 全称合同：`pes75_not_global`。
- 合法域 `c_prefix` 严格弱于全称形式：`pes88_prefix_strict`。
- 观察精化不保持往返全性：`pes68_echo_lost`。
- 外部观察不决定内部执行：`pes56_nonunique`、`pes114_hidden`。
- 写出方关系不能省：`pes115_writer_needed`。

**给 MT 的开放问题。** 包括 O5、O10、O15、O17、O18、O22、O24、O29、O31、O33、O40、O41、O42、O43（弱化部分）、O48。它们涉及条件的最弱性、反方向、完整性方向、一般参考系统，以及时序下界性质。

## PES154：入口文档中 PES 安全声明的审查

审查范围是 [`docs/entry/pes.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/entry/pes.md) 生成到 README、architecture、theorems、limitations、roadmap、theory-guide 中的全部 PES 片段，以及其他入口片段中提到 PES 的地方。所有声明按 PES149、PES150 核对。

| 位置 | 原表述 | 处理 |
| --- | --- | --- |
| results-main（PES-IV-B） | RFC 后端除“转发后保持连接”外的前提都已证明 | 改为“除接受条件 `KA_s` 外”。PES-F13 已把 `KA_s` 定为参考解析器的性质，原表述容易读成真实后端的保持连接 |
| architecture-relations（PES-IV-B 行） | RFC 后端除保持连接外的前提已证 | 同上 |
| limitations-scope | “转发后保持连接”的接受条件（后者只在合成运行上计算检查） | 改为“接受条件 `KA_s`（参考解析器的性质，只在 `ChainRun` 与 P3 联合执行见证上计算检查）” |
| architecture-graph | PES 只连到单跳结论 | 补上 nginx 第二跳的边：经 P3 的 PC 链级符合性得到 `GuarE`、`CausalE` |
| results-main、limitations | 新增 | `pes143`、`pes144` 不依赖 P3 的一般系统精化，也不依赖 ES-FINAL（PES150）；性质关系矩阵（PES149） |

其余声明核对后成立：

- 单跳结论称为 SD v1.0 边界结论，有 `pes09_h1`。
- nginx 一线只称 `GuarE`、`CausalE`，不称 SD 安全。
- 合成实例都注明是合成组件。
- 外部观察上的保证都写成单向可靠性。
- 没有发现把 `GuarE`、`CausalE` 称为 SD 安全、把模型实例推广到真实部署，或在没有反例时声称“不必要”的表述。

## PES155：统一基线入口与候选冻结清单

- 入口：`implementations/nginx/bridge/PESPreFreeze.v`，84 个别名，每个都闭合（`scripts/pes-audit.sh`）。
- 候选清单：`pes-v1-candidate.txt`（PES-FINAL 中由 [`pes-v1-frozen.txt`](pes-v1-frozen.txt) 取代，264 段文字不变）。内容是 26 个核心定义与 84 条候选陈述，以及它们在 PES 模块中的定义闭包，共 264 段文字，每段附 SHA-256。
- 核心定义：`CompatB`、`SContract`、`SDSafeSt`、`WSContract`、`JExec`、`Attr`、`SysC`、`Guar`、`Causal`、`ohist`、`JSys`、`GuarV`、`GuarE`、`CausalE`、`AttrE`、`oseq`、`ObsCorr`、`OrdCorr`、`StateCorr`、`WSim`、`RAcc`、`P2View`、`CSys`、`DKA`、`ViewAgree`、`KA_s`。
- 本阶段不冻结。`pes-freeze.py --check` 保证清单与当前定义一致，候选陈述或核心定义的任何改动都会被发现。FINAL 阶段把这份清单定为 PES 1.0 冻结清单。

## 充分、必要与等价

- **等价：** `pes113`、`pes114_guar`、`pes114_causal`、`safeg_iff`、`pes116_iff`、`scontract_iff`、`ka_model`。
- **单向（充分）：** 各阶段的统一定理，`pes143`、`pes144`，`rel_sd_attr`、`rel_attr_guar`、`rel_sd_guar`。
- **反例：** 见 PES153。
- **必要性：** `pes143` 的各项前提是否必要没有研究。PES150 的 NOT USED 只说明当前证明不用这些结果，不说明它们不必要。
