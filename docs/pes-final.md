# PES 1.0 — Profile–ES–SD Correspondence 1.0：FROZEN（PES-F14、PES156–PES160）

PES 1.0 已冻结。冻结对象是已证的跨模型对应关系及其适用条件，不是对真实软件的安全结论。

| 项 | 内容 |
| --- | --- |
| 统一入口 | `implementations/nginx/bridge/PESFinal.v`：84 条主陈述的别名，按阶段分组（PES-IV-C 中名为 `PESPreFreeze`，别名不变） |
| 冻结清单 | [`pes-v1-frozen.txt`](pes-v1-frozen.txt)：84 条陈述、26 个核心定义、154 个 PES 内部定义，以及外部依赖边界（见 PES157） |
| 实际证明依赖 | [`pes-deps.txt`](pes-deps.txt)（`scripts/pes-deps.py`） |
| 统一审计 | `scripts/pes-audit.sh`（CI 中运行）：全部 PES 结论与 84 个别名闭合，冻结清单与依赖记录不变 |
| 基线 | Profile 3.0 冻结的合并提交 `73285fd`（PR 473）之上；本 PR 的合并提交记在 PR 中 |
| 阶段报告 | [`pes-v1.md`](pes-v1.md)（PES-I）… [`pes-v16.md`](pes-v16.md)（PES-IV-C），覆盖范围见 [`pes-coverage.md`](pes-coverage.md) |

文件名说明：PES-I 的阶段报告已经占用 `docs/pes-v1.md`，所以正式版本文档取名为本文件 `pes-final.md`，与 `es-final.md` 的命名一致。

## PES-F14：PC 新证据与 PES-O50

PC 分支在 #468、#470 中给出了 HAProxy 一侧的实现模型证据。PES-O50 原来写作“依赖 HAProxy `Evidence`”，这一表述已经过时。现在把 O50 拆成四项，与 P3-O44、P3-O45 对齐（两条线的表述已经互相核对；P3-O45、P3-O44 随后由 PC 关闭，见 PES-F15）。

| 部分 | 内容 | 状态 | 归属 |
| --- | --- | --- | --- |
| O50-1 PC 已提供的实现模型证据 | `PCHapImpl.hap_stage_evidence`、`hap_stage_evidence_gave`：分阶段解析的 HAProxy 连接 `IStepH` 对 `PCHap.HBStep` 的 `Evidence`。`PCNgxHapStage.nh_stage_profile`、`nh_stage_profile_dis`：nginx `IStep` 与 HAProxy `IStepH` 的组合对 `PCChain.JStepL … hap_full_mr` 的 `ConformsOn`。另有 `HapTrace.hap_full_tr_sp`、`hap_full_stable`（读取器合同） | 已提供（模型层）。C 的阶段函数就是 `scall` 是人工审计（H8a–H8g）；`hfull` 就是 HAProxy 真实条件未证（H14b）；`IGave` 是限制，不是已消去的前提 | PC |
| O50-2 P3 的实例化 | 把 `hap_stage_evidence_gave` 代入 `P3NgxChain.conn_hap_p3` 的 `Evidence` 前提 | 已完成：`PCFinal.pcf_p3o45`（PC-FINAL，PR 478）给出 nginx `IStep` 与 HAProxy `IStepH` 的组合在 `Env ∧ IGave` 域上对 `P3Chain.JProf … hap_full_mr` 的顺序观察包含；P3-O45 关闭。这是 P3 链级观察上的结论，不是 PES 的 `GuarE`、`CausalE`（见 O50-4） | PC |
| O50-3 双实现模型的非空联合执行见证 | nginx 与 HAProxy 两个实现模型的联合运行 | 已完成（PES-F15）：`PCNgxHapStageRun.nh_stage_witness`（PC-F23）给出 `ParInit` 出发、经 `ParImpl … IStep … IStepH hfull` 可达的联合运行 `(h, x)`，终态满足 `PCNgxConn.Env` 与 `IGave`，nginx 的请求数为 2，HAProxy 的写入数与请求数都为 2，`nsync h = 2`、`hsil h = 4`；P3-O44 关闭。这是一条具体配置（`never`、`gHost` 等局部决定，`hostv_ex`、`part_ex`）上的非空见证，说明前提可以同时满足，不是普遍结论 | PC |
| O50-4 PES 的性质传递 | `PESChain.pes140_impl` 的符合性前提与 `nh_stage_profile_dis` 形状对应：同为对 `JStepL … hap_full_mr` 的 `ConformsOn`，后端读取器槽位由 `hap_full_tr_sp`、`hap_full_stable` 给出。没有在 Rocq 中实例化。剩余的 PES 义务是：`HapFull.R_hap` 的 `ViewAgree`、HAProxy 后端 profile 上的 `SysC` 与 `RAcc`，以及类似 `KA_s` 的接受域条件 | OPEN | 未来的 PES 实例集成：复用 PC 已冻结的 `nh_stage_profile_dis`、`hap_full_tr_sp`、`hap_full_stable`、`pcf_p3o45`、`nh_stage_witness`，在 PES 一侧证明上述义务并实例化 `pes140_impl` |

O50-1 至 O50-3 已完成，只有 O50-4 开放；四项都不阻塞冻结：冻结的陈述不提到 HAProxy。“形状对应”只是本文对两个陈述的对照，不是一条定理。

## PES-F15：最终跨分支一致性修正

交叉评审发现 PES-F14 漏记了 PC-FINAL 中已经完成的双实现模型联合见证。本节修正如下，不改动任何冻结定义或陈述：

- **F15.1** 核对了 `PCNgxHapStageRun.nh_stage_witness` 的完整陈述（见 O50-3 一行），P3-O44 与 PES-O50-3 改为已完成。
- **F15.2** 在 [`p3-final.md`](p3-final.md) 末尾增补冻结后的义务状态更新，原冻结历史不变。
- **F15.3** 本文中的“P3 1.0”改为“Profile 3.0”。
- **F15.4** PES-O50-4 归属统一为未来的 PES 实例集成，复用 PC 已冻结的结果。
- **F15.5** 重新运行冻结检查（798 项不变）与文档一致性检查。

| 义务 | 状态 | 依据 |
| --- | --- | --- |
| PES-O50-1 实现模型证据 | 已完成 | `PCHapImpl.hap_stage_evidence` |
| P3-O45 / PES-O50-2 组合实例化 | 已完成 | `PCFinal.pcf_p3o45` |
| P3-O44 / PES-O50-3 非空联合见证 | 已完成 | `PCNgxHapStageRun.nh_stage_witness` |
| PES-O50-4 组合性质传递 | OPEN | 尚未实例化 `pes140_impl` |

## PES156：核心定义、陈述与依赖闭包的复核

本轮重新生成并核对了冻结清单。PES-IV-C 候选清单中的 264 段文字（84 条陈述、26 个核心定义及其 PES 内部闭包）在本轮清单中全部存在，SHA-256 全部相同；这一阶段没有改动 PES 理论文件。

PES-IV-C 的候选清单只跟随 PES 内部名称。按 P3-F11 的评审意见，本轮把依赖闭包扩展到外部名称：冻结文字中出现的每个外部项目名称都被分类并记录（PES157）。这样，即使一个冻结定义的文字不变，它引用的外部定义一旦改变，检查也会失败。

## PES157：冻结清单与外部依赖边界

`scripts/pes-freeze.py` 生成 [`pes-v1-frozen.txt`](pes-v1-frozen.txt)：

| 类别 | 数量 | 处理方式 |
| --- | --- | --- |
| 主陈述 | 84 | `Check` 文字与 SHA-256 |
| 核心定义 | 26 | `Print` 文字与 SHA-256 |
| PES 内部闭包 | 154 | 同上，沿名称传递跟随 |
| 外部：由其他冻结线管理 | 210 | 只记录管理它的清单：P3（`p3-v3-frozen.txt`）、ES、INV、IL、IP、SD（`smuggling-candidates-frozen.txt`）、Profile v1/v2。一份清单只管理本线的名称：P3 清单里一层散列的外部定义（PC、ES 等）在这里仍按外部定义处理。其中 52 个名称所在的文件由 Profile v1 整个冻结（`Bytes`、`Abnf`、`Grammar`、`Spec` 等）。由对方清单自己的检查保护；名称一旦不在对方清单中，类别就会改变，本检查失败 |
| 外部：固定 | 266 | 不属于任何冻结线的定义（`CompTrace`、`ReqFwd`、`ChainTrace`、`ImplContract` 等核心理论）：文字与 SHA-256，并继续跟随其引用 |
| 外部：PC 实例 | 58 | PC 与 nginx 模型的定义（`PC*`、`Ngx*`、`Hap*`、桥接与模型目录、`ChainRun`）：只记一层文字与 SHA-256，不再跟随，不作为 PES 冻结对象。这些实例由 PC 管理，PES 不冻结具体的 nginx、HAProxy 实例；直接改动它们会被发现，需要在 PES 一侧确认后重新生成 |
| 库 | 9 个模块 | Stdlib：版本由 `flake.lock` 固定 |

检查规则（`--check`，在 CI 的 `scripts/pes-audit.sh` 中运行）：

- 任一条目被删除、新增或文字改变，检查失败，并给出条目名与类别。
- 清单中的重复条目，`PESFinal.v` 中重复的别名或重复的陈述，都会导致失败。
- 哈希变化总是导致失败，不需要额外开关。
- `--selftest` 在已提交的清单上构造重复、删除、新增、改变四种情形，确认每一种都被比较函数拒绝。CI 每次先运行它。

**版本变更规则。**

1. 冻结陈述与核心定义的改动只能作为有记录的解冻：在本文件追加变更记录，再用 `scripts/pes-freeze.py --write` 重新生成。
2. 外部固定定义或 PC 实例的改动同样会使检查失败。若改动不改变 PES 陈述的含义（例如只是 PC 一侧的重构），由改动方在 PR 中说明并重新生成；若改变含义，则视为解冻。
3. 新增的 PES 定理不影响冻结；只有加入 `PESFinal.v` 才成为冻结陈述。
4. 证明的改动不受冻结约束，但仍须通过 `pes-audit.sh` 的闭合检查与依赖记录检查。依赖记录变化须在 PR 中说明。

## PES158：统一入口、公理审计与实际依赖审计

- `PESFinal.v` 的 84 个别名都闭合（`Closed under the global context`）。全部 `theories/PES*.v` 结论与两个 nginx 桥接的结论也都闭合（`scripts/check-pes.sh`）。没有 `Admitted`，没有新公理。
- 实际证明依赖（`scripts/pes-deps.py --check`）与 PES-IV-C 的记录相同：
  - `pes143`、`pes144` 经 `P3NgxChain.conn_backend_conforms`、`P3Chain.evid_sys_oobs`、`P3PC.conforms_oobs` 进入 PES。
  - 它们不使用 P3 的一般系统精化（`P3ADec.async_system_refines` 等），不使用 `PESSysEntry.pes119`，也不使用任何 ES 模块。
- 本轮的审计在 Profile 3.0 冻结后的基线（`73285fd`）上重新执行：`scripts/pes-audit.sh` 与 P3 的 `scripts/check-p3.sh`（含 `check-p3-freeze.py`）在同一棵树上都通过。

## PES159：最终性质关系矩阵

这里是 PES-IV-C PES149 的最终形式。状态取以下之一：

- EQUIVALENT：双向成立。
- SUFFICIENT：A ⇒ B 无条件成立。
- CONDITIONAL：在注明的附加前提下 A ⇒ B。
- COUNTEREXAMPLE：有 Rocq 反例，反例在注明的研究域内。
- UNKNOWN：没有证明，也没有反例。
- NOT_COMPARABLE：两者的对象之间没有定义过投影，不表示两者互不蕴含。
- NECESSARY：B 是 A 的必要条件，即 A ⇒ B。下表按“A ⇒ B”逐格写，所以 A ⇒ B 为 SUFFICIENT 时，B 对 A 是必要的。

| A ⇒ B | 状态 | 依据 |
| --- | --- | --- |
| `GuarE` ⇒ `CausalE` | COUNTEREXAMPLE | `PESRel.rel_guar_not_causal` |
| `CausalE` ⇒ `GuarE` | COUNTEREXAMPLE | `PESRel.rel_causal_not_guar` |
| `GuarE` ⇒ `AttrE` | CONDITIONAL（`WDet`）；一般为 COUNTEREXAMPLE | `PESSys.pes117_det`；`PESSys.pes117_nondet` |
| `AttrE` ⇒ `GuarE` | COUNTEREXAMPLE | `PESRel.rel_attr_not_guar` |
| `CausalE` ⇒ `AttrE` | COUNTEREXAMPLE | `PESRel.rel_causal_not_attr` |
| `AttrE` ⇒ `CausalE` | COUNTEREXAMPLE | `PESRel.rel_attr_not_causal` |
| `SDSafeSt` ⇒ `Attr`（同一条双端执行） | SUFFICIENT | `PESRel.rel_sd_attr` |
| `Attr` ⇒ `SDSafeSt` | UNKNOWN | — |
| `Attr` ⇒ 其观察上的 `GuarE` | SUFFICIENT | `PESRel.rel_attr_guar` |
| `SDSafeSt` ⇒ 其观察上的 `GuarE` | SUFFICIENT | `PESRel.rel_sd_guar` |
| `Attr`、`SDSafeSt` ⇒ 其观察上的 `CausalE` | UNKNOWN | `SysC` 单独给出 `CausalE`（`PESObs.pes55`），不是由 `Attr` 推出 |
| `Attr`、`SDSafeSt` ⇒ 其观察上的 `AttrE` | CONDITIONAL（`WDet`，经 `GuarE` 与 `pes117_det`）；一般为 UNKNOWN | — |
| `GuarE`、`CausalE`、`AttrE` ⇒ 某条对应执行的 `Attr`、`SDSafeSt` | UNKNOWN；CONDITIONAL（`StateCorr` 与 `SysC`，结论来自 `SysC`） | `PESSys.pes114_hidden` 说明观察不决定内部执行；`PESSys.pes117_internal` |
| 上述任一 ⇔ `ESE2E.EndToEndSafe` | NOT_COMPARABLE | 没有从 ES 路径状态到 `JSys`、`JExec` 的投影（PES-O2） |
| 系统层 `SafeO CausalE P` ⇔ 可见观察计数界 `CausalV P` | EQUIVALENT | `PESSys.pes116_iff` |
| 系统层 `SafeG` ⇔ `SafeO GuarE` | EQUIVALENT | `PESSys.safeg_iff` |
| 单条观察的 `Guar`、`Causal` ⇔ `GuarE`、`CausalE` | EQUIVALENT | `PESSys.pes114_guar`、`pes114_causal` |

在 `SysC` 下，`JSys` 的每条顺序观察同时满足 `GuarE` 与 `CausalE`（`PESSys.jsys_safe`），每条双端执行同时满足 `SDSafeSt` 与 `Attr`（`PESObs.pes59`）。反例都不是 `SysC` 下 `JSys` 的观察：它们说明的是性质之间的逻辑关系，不是已证系统会违反这些性质。

## PES160：冻结后的逻辑区别

下列区别都是冻结内容的一部分。引用 PES 1.0 时必须保留它们。

| 区别 | PES 1.0 中的形式 |
| --- | --- |
| 合同成立 ≠ 模型允许执行 | 合同（`SContract`、`WSContract`、`SysC`、局部合同 `LocalContracts`）是前提；`JExec`、`JSys`、`IStep` 描述模型允许的执行。结论只对满足合同的模型执行成立，前提中不含安全性质本身 |
| 观察保持 ≠ 完整行为保持 | `OObsLe`、`VObsLe` 只保持顺序或可见观察；内部的 `Attr`、`SDSafeSt` 不由观察包含推出（`pes114_hidden`，PES-O41） |
| `GuarE`、`CausalE` ≠ SD 安全 | nginx 一线的结论只是 `GuarE`、`CausalE`；SD 边界安全 `SDSafeSt` 只对 `JExec`（`pes28`、`pes48`、`pes59`）与对应参考执行（`pes117_internal`）陈述 |
| 证明未使用 ≠ 数学上不必要 | `pes-deps.txt` 的 NOT USED 只说明当前证明项不引用；没有前提被证明为不必要，除非有反例（例如 `contract_not_compat`） |
| 单向传递 ≠ 双向等价 | 等价只有 PES159 表中的 EQUIVALENT 各项与 `pes113`、`scontract_iff`、`ka_model`；其余对应（`pes37`/`pes38`、`pes125`、`chain_aseq`、`pes140_impl`）都是单向的 |
| 实现模型符合性 ≠ 真实软件符合性 | `IStep`、`IStepH` 是实现模型；C 源码到模型是人工审计（PC81–PC90、H8a–H8g），后端证据 `bref_evidence` 是自反的模型事实 |
| 非空见证 ≠ 普遍安全结论 | `pes144`、`pes139`、`pesf04`、`pes119_instance`、`pes128_instance` 说明前提可同时满足、结论非空；普遍结论只来自带前提的定理 |

## PES-O1–PES-O50 的最终归属

除 O50 外，各项状态与 [`pes-v16.md`](pes-v16.md) PES152 相同。O50 按 PES-F14 拆分。冻结后的研究分工如下：

| 研究问题 | 负责 | 相关义务 |
| --- | --- | --- |
| Profile、ES、SD 的既有对应关系 | PES，冻结维护 | — |
| 具体 HTTP 实现是否符合 Profile；nginx 与 HAProxy 实现模型的组合 | PC | O6、O35、O43（证据）、O49；O50-1 至 O50-3 已由 PC 完成 |
| HAProxy 后端上的 PES 性质传递 | 未来的 PES 实例集成（复用 PC 已冻结成果；不重开 PES 1.0 的冻结陈述） | O50-4 |
| 表达能力、条件的最弱性、反方向与完整性方向 | MT | O5、O10、O15、O17、O18、O22、O24、O29、O31、O33、O40、O41、O42、O43（弱化）、O48 |
| 语义扩展（连接池、响应方向、关闭事件、第一跳、输入结束等） | 后续版本 | O1、O2、O3、O8、O9、O11、O13、O16、O19、O21、O23、O25–O28、O30、O32、O37、O38、O46、O47 |

PES 到此不再安排新的扩展阶段。只有 PC 或 MT 给出明确的表达能力缺口、定理错误，或者无法满足的必要接口时，才重新打开。

**状态：PES 1.0 — FROZEN。**

## 冻结后的集成状态（IV-F01）

本节在冻结之后追加，只记录 PES-O50-4 的后续状态。上文中的 OPEN 是冻结时的历史记录，保留不改；冻结清单、定义与陈述都没有变化。

| 对象 | 状态 | 依据 |
| --- | --- | --- |
| PES 冻结时的原始义务 PES-O50-4 | OPEN（历史记录） | 本文 PES-F14、PES-F15 |
| IV 实现模型实例化 | CLOSED | `IVNgxHap.nh_pes`（PR 486，[`iv-v1.md`](iv-v1.md) IV08）：nginx `IStep` 与 HAProxy `IStepH` 的组合，域为 `Env ∧ IGave`，nginx 局部合同为前提 |
| 直接采用 `B_hap` 满足 `SysC` | 已证明不成立 | `IVHapPES.sysc_hap_false`；参考读取器改用 `B_s`，边界见 [`iv-reference-reader.md`](iv-reference-reader.md) |
| 真实 C 程序层的性质传递 | OPEN | C 源码到 `IStep`、`IStepH` 的对应仍有人工审查与开放义务，归属 IV-II 至 IV-IV（[`iv-v2.md`](iv-v2.md)） |
