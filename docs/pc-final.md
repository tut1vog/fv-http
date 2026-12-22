# PC v1.0：最终声明与理论接口（PC-F27、PC-F28、PC131–PC140）

这是 Profile 符合性（PC）主线的最后一轮。它不加新实现，不改 Profile，也不提升任何证据等级。所做的工作分四类：

- 修正两处登记，即 PC-F27 与 PC-F28；
- 把已有结论收束成三份条件性声明；
- 写清 PC 与 Profile 3.0、MT 的接口；
- 宣布 PC v1.0 阶段性闭合。

本轮相关文件：

| 文件 | 内容 |
| --- | --- |
| [`pc-statements.md`](pc-statements.md) | 三份最终声明与条件汇总，PC133–PC136，自动生成 |
| [`pc-report.md`](pc-report.md) | 完整报告，自动生成 |
| [`pc-method.md`](pc-method.md) | 方法，PC111–PC130 |
| `docs/pc-evidence.tsv` | 证据表，97 行 |
| `docs/pc-premises.tsv` | 显式前提登记 |
| `docs/pc-repro.json` | 复现清单 |

## PC-F27：依赖登记按证明修正

H16g 原先写的是「由 `PCEvid.evidence_weaken` 得到」，依赖登记为 H2、H5m、H6m、H7m、H12m、G4。实际证明是：

```
Theorem hap_stage_evidence_gave : Evidence ... IGave.
Proof. split; [exact istep_init|exact (istep_internal IGave)|exact (istep_obs IGave)|exact igave_envback]. Qed.
```

它在更宽的环境上直接由局部义务重新建立 `Evidence`，没有用 `evidence_weaken`、`hap_impl_profile`（H2），也没有用 IEnv 上的 `istep_envback`（H12m）。现在的登记如下：

| 行 | 内容 | 依赖与范围 |
| --- | --- | --- |
| H16g | `hap_stage_evidence_gave` | 依赖 H5m、H6m、H7m、H12g；不再依赖 G4、H2、H12m |
| H12g（新） | `igave_envback`，即 IGave 上的 EnvBack | scope `composed`：只在组合中使用 |
| H12m | IEnv 上的 EnvBack | 改为 scope `alone`：只在 HAProxy 单独运行时需要。P4 的 `discharges` 增加 H12m，组合结论不再要求它 |

为了不再靠人工核对，新增 `scripts/pc-proof-deps.py`。它读取每个机器行（`closed` 审计）所列定理的证明文本，沿证明中引用的定理与引理名做传递闭包，然后双向核对：

- **正向：** 登记的机器依赖必须被证明用到；
- **反向：** 证明用到的、属于其他机器行的定理，必须在依赖闭包里。

核对发现并改正了以下登记：

| 行 | 改动 | 原因 |
| --- | --- | --- |
| H16g | 见上 | 不用 `evidence_weaken` |
| N8 | 拆出 N8y（`idecy_graph`），`ngx_caller_profile2` 移入 N8m | 按证明的层次排成 N8、N8l → N8y → N8m，原分组里互相引用 |
| N8l | 去掉对 N8g 的依赖 | 证明不用 VST 的请求体单元 |
| N3、H3 | 补上 N2、H2 | 证明经过 `ngx_impl_profile`、`hap_impl_profile` |
| G6、G7 | 补上 H1、H8i | |
| P2 | 补上 P1 | |
| H16w、P4w | 去掉对 H16、P4 的依赖 | 见证的证明不用被见证的定理 |

见证的规则相应改为：见证必须关于结论涉及的实现；描述文件或组合登记的见证定理，其陈述必须运行该实现模型的步关系（由 `check-pc-impl.py` 检查）。

这个检查读的是证明文本，不是 Rocq 的证明项。它有以下限制，所以依赖图仍然是「经过证明文本核对的人工登记」，不是从证明项完整抽取的依赖图：

- 短名同名的引理不加区分；
- 自动搜索引理的策略（如 `auto` 使用的提示库）不跟踪；
- VST 与 Clight 的行不读。

完整抽取需要读编译后的证明项，本项目不做。

这些修正都只改登记，没有改任何定理或证明。三条结论的状态不变。

## PC-F28：复现等级

| 等级 | 含义 | 检查入口 | 当前 |
| --- | --- | --- | --- |
| R1 | 数据、证据图、报告与最终声明可以逐字节重新生成 | `scripts/pc-repro.py --check`（`scripts/pc-accept.sh` 中） | 检查，并在两个哈希种子下重新生成 |
| R2 | 在固定证明环境（`flake.lock`）中，Rocq 定理与公理审计可以重新通过 | `scripts/pc-accept.sh --with-proofs`（CI 的构建与 `check-assumptions.sh`） | 检查；复现清单记录工具链与 Rocq 文件的哈希 |
| R3 | 固定的上游源码、抽取过程、工具链与完整证明从头复现 | 设置 `src_env` 后运行 `check-pc-source-map.py`（只核对哈希与行号） | 只登记（提交与指纹），源码树与抽取不由本方法提供 |

复现清单 `docs/pc-repro.json` 的 `levels` 一节逐条写出这三个等级，报告末尾也有这张表。三个等级不互相替代：R1 通过不说明证明可以重新检查，R2 通过不说明源码与抽取可以复现。

## PC131：研究问题、范围与非目标

**问题。** 给定 HTTP 中间件的 Profile（有限观察迹语义下的参考行为），一个真实实现在什么条件下符合它，即实现的每条有限观察迹都是 Profile 的观察迹（`PCCore.ConformsOn`）？这些条件能否逐条登记、分级、组合，并自动审计？

**范围：**

- 请求方向；
- HTTP/1.1 的前端（nginx 1.31.10）与后端（HAProxy 3.5.0）各一个连接，以及二者组合；
- 有限观察迹包含；
- 安全性质的迁移；
- 组件替换；
- 证据分级登记。

**非目标：**

- 整程序验证、内存安全、终止、活性、并发；
- 响应方向；
- 在真实软件或真实环境中复现任何走私或漏洞；
- 「任意 HTTP 实现都能用 Profile 表达」这类普遍命题（属于 MT）；
- Profile 的表达能力（属于 P3）；
- Profile 与 ES/SD 的关系（属于 PES）；
- EX-III，即单个 nginx 函数的全正确性。

## PC132：通用定理

| 主题 | 定理 | 内容 |
| --- | --- | --- |
| 定义 | `PCCore.ConformsOn`、`PCCore.FinTrace` | 有限观察迹包含，带运行域 |
| 证明规则 | `PCCore.conforms_on_sim` | 保持观察的前向模拟推出包含 |
| 充分性 | `PCEvid.evidence_sufficient`、`PCEvid.evidence_to_profile` | 四条义务推出 I ⊑ M；再有 M ⊑ P 与 Env ⇒ DM，推出 I ⊑ P |
| 非必要 | `PCEvid.evidence_not_necessary` | 这组义务充分但不必要 |
| 组合 | `PCEvid.evidence_par`、`PCCore.par_sim_l` | 证据在并行组合下组合；环境取合取 |
| 组件替换 | `PCComp.subst_both_on`、`PCComp.subst_both_on2` | 两侧各在自己的域上换成实现，组合仍然符合 |
| 函数合同 | `PCEvid.evidence_contract`、`PCCore.contract_conforms` | 用模型函数证出的证据，对包含于其图的被调关系成立 |
| 环境 | `PCEvid.evidence_weaken`、`PCEvid.conforms_on_discharge` | 加强、合取与消去环境假设 |
| 性质迁移 | `PCCore.conforms_safe_pf`、`PCCore.conforms_covers` | 符合性就是 PF 的覆盖，安全性质迁移到实现 |
| 边界 | `PCCore.conforms_hide`、`PCCore.conforms_not_live`、`PCCore.conforms_stop`、`PCCore.conforms_diverge` | 隐藏全部事件时符合性平凡；进展不迁移；停止与内部发散不被观察 |
| 接口 | `PCEvidKit.case_profile`、`PCStaged.staged_graph` | 案例接口；分段解析接口 |

核心结论：

```
Evidence(I, M, Env) ∧ M ⊑_DM P ∧ (Env ⇒ DM ∘ π)  ⟹  I ⊑_Env P               (PCEvid.evidence_to_profile)
I1 ⊑ P1 ∧ I2 ⊑ P2 ∧ 同步条件               ⟹  I1 ‖ I2 ⊑ P1 ‖ P2          (PCEvid.evidence_par, PCComp.subst_both_on)
```

## PC133–PC135：三份最终声明

全文见自动生成的 [`pc-statements.md`](pc-statements.md)。每份声明列出条件类别与对应行、组合中被消去的前提、非空见证和 Profile 3.0 读法。摘要如下：

| 声明 | 对象 | 依赖行（机器 / 审查 / 经验 / 前提 / open） | 状态 |
| --- | --- | --- | --- |
| PC133 `N12` | nginx 1.31.10 的 C 程序 → nginx 组件 Profile | 43（22 / 9 / 1 / 9 / 2） | 有条件 |
| PC134 `H11` | HAProxy 3.5.0 的 C 程序 → 后端 Profile | 33（17 / 5 / 1 / 7 / 3） | 有条件 |
| PC135 `P3` | 二者组合 → 联合 Profile `JStepL` | 77（41 / 14 / 2 / 15 / 5） | 有条件 |

每份声明都分两层：

- **机器证明部分**是关于实现侧模型的结论：nginx 的 `PCNgxConn.IStep`，HAProxy 的 `PCHapImpl.IStepH`，组合的 `IStep ‖ IStepH`。
- **关于源码的结论**只有在人工审查、经验检查与显式前提全部成立时才成立。

组合声明 P3 中，H13（写入合法）与 H12m（IEnv 上的 EnvBack）由组合消去，不再是条件。

## PC136：保留的开放义务、人工假设与观察语义限制

PC v1.0 明确保留五项开放义务：

| 行 | 内容 |
| --- | --- |
| N13 | nginx 的 C 程序停在环境 `Env` 里 |
| N8n | nginx 缓冲区上限的观察语义（414/494 并关闭，而 `c_req` 等待；交 P3 决定） |
| H12 | HAProxy 的 C 程序停在环境里 |
| H8g | HAProxy 请求体 C 函数的外层组合 |
| H8h1 | HAProxy `Content-Length` 空值的函数合同 |

组合声明 P3 另有：

| 类别 | 行数 | 行 |
| --- | --- | --- |
| 人工审查 | 14 | H5 H6 H7 H8 H8f N5 N6 N7 N8h N8o1–N8o5 |
| 经验检查 | 2 | N9 H9，只作源码可信性 |
| 显式前提 | 15 | 见下 |

15 项显式前提按类别分：

| 类别 | 行 |
| --- | --- |
| 配置 | H15 N11 |
| 输入域 | N10 N15 N18 |
| 运行条件 | H10 |
| 观察语义限制 | H14a H14b N16 N17 |
| 函数模型与调用 | H8h3 H8j N8i N8j N8k |

这些都保留在 [`pc-statements.md`](pc-statements.md) 的 PC136 汇总表和报告的可信基一节里。

## PC137：与 Profile 3.0 的接口

Profile 3.0 已由 P3-FINAL 冻结（[`p3-final.md`](p3-final.md)，`theories/P3Final.v`）。PC 没有冻结，`P3PC`、`P3Chain` 陈述的含义随 PC 的定义而定（`p3-final.md` 的冻结范围表）。

PC 用 `ConformsOn` 陈述结论，Profile 3.0 把带标签的系统读成有序观察 profile（`P3PC.lsp`），把域上的包含读成 `P3PC.OObsLeOn`。`P3PC.conforms_oobs` 把前者推到后者。

| PC 对象 | Profile 3.0 对象 | 状态 | 定理 |
| --- | --- | --- | --- |
| `ConformsOn` | `OObsLeOn`（有序观察包含） | 已证（通用） | `P3PC.conforms_oobs`；分类单射时等价：`P3PC.conforms_iff_oobs` |
| 实现证据 | 有序观察包含与安全迁移 | 已证（通用） | `P3PC.evidence_oobs`、`P3PC.evidence_safe` |
| 联合 Profile `JStepL` 与两组件拆分 `ParChain` | P3 的联合 profile `JProf` | 已证，双向 | `P3Chain.parchain_jprof`、`P3Chain.jprof_parchain` |
| 隐藏后端后的联合 Profile | nginx 组件 profile | 已证 | `P3Chain.front_conforms`、`P3Chain.jprof_front` |
| 组件证据加组合合同 | 系统级有序观察包含 | 已证 | `P3Chain.evid_sys_oobs` |
| nginx 实现侧模型 `IStep`（N14） | nginx 组件 profile 上的 `OObsLeOn`（域 `Env`） | 本轮已证 | `PCFinal.pcf_ngx_p3`（N14p3） |
| HAProxy 实现侧模型 `IStepH` | 后端 profile 上的 `OObsLeOn`（域 `IEnv`） | 已证（MT） | `MTHttpHap.hap_p3` |
| 组合 `IStep ‖ IStepH`（P4） | 联合 profile 上的 `OObsLeOn`（域 Env ∧ IGave） | 本轮已证 | `PCFinal.pcf_nh_p3`（对 `JStepL`）、`PCFinal.pcf_p3o45`（对 `JProf`，P4p3） |
| C 程序（N12、H11、P3） | 同上 | 候选：与对应的 PC 声明同样有条件 | 无单独定理 |
| 反向包含（profile 的观察都是实现的观察） | `OObsLe` 反向 | 未证 | — |
| 缓冲区上限、四种拒绝、提交点的观察选择（N8n、N16、N17、H14a、H14b） | P3 的观察域 | 候选，由 P3 决定 | — |

`PCFinal.pcf_p3o45` 关闭了 `p3-final.md` 登记的 P3-O45：P3 的实例 `P3NgxChain.conn_hap_p3` 以 HAProxy 的 `Evidence` 为前提，这里用 `PCHapImpl.hap_stage_evidence_gave` 代入，`h_gave = false` 由 `IGave` 直接给出。P3-O44（双实现模型的非空联合执行）已由 PC-F23 的 `PCNgxHapStageRun.nh_stage_witness` 给出：`IStep ‖ IStepH` 有一条留在 Env ∧ IGave 中、两个请求转发并提交的可达运行。PES-O50（`pes140_impl` 在双实现组合上的实例）仍属 PES。

`PCFinal.v` 三条定理都 Closed under the global context，只用 PC 定理已有的前提，在证据表里是 P3、N12 的辅助证据。它们只是读法：单向，不增加 PC 结论的强度。

## PC138：与 MT 的接口

MT 关心的命题比 PC 强。下面逐条说明 PC 能提供什么、不能提供什么。不为了满足 MT 而加强 PC 的结论。

**PC 可以直接提供的前提**

| MT 需要 | PC 提供 | 定理 |
| --- | --- | --- |
| 组件被 profile 模拟（`MTHttp.SimTo`） | 实现证据加模型模拟推出 `SimTo` | `MTHttp.evidence_then_sim`、`MTHttpHap.hap_simto` |
| 过近似（`CompOver`，`Overapprox`） | 模拟在两种上下文中给出过近似；MT-II-C 起只要端口轨迹包含即可提升到每个上下文 | `MTHttp.simto_over`、`MTHttpCompose.over_ctx`；前端上下文用 `PCComp.subst_both_on` |
| 组合下的包含 | 右组件端口轨迹包含提升到任意左组件的组合 | `MTPortTrace.par_trace_mono`；PC 一侧是 `PCEvid.evidence_par` |
| 内部步不可见 | 停止与内部发散不被观察；只有静默自循环无条件不可见，改变状态的静默步可以改变以后的观察 | `PCCore.conforms_diverge`、`MTHttp.stutter_ice`、`MTHttp.silent_move_visible` |

**只能提供单向推论**

| 推论 | 定理 |
| --- | --- |
| 实现的每个观察都是 profile 的观察 | `MTHttpHap.hap_over`、`PCFinal.pcf_ngx_p3`、`PCFinal.pcf_nh_p3` |
| profile 的安全性质迁移到实现 | `PCCore.conforms_safe_pf`、`MTHttpHap.hap_safe` |

单向包含推不出双向的安全观察等价 I ≈_sec P：在 H1 中安全等价恰好是端口轨迹相等（`MTHttpCompose.seceq_iff_traceeqp`），两个方向都要。隐藏全部事件时任何实现都符合（`PCCore.conforms_hide`），这说明包含本身不排除丢失观察；进展也不迁移（`PCCore.conforms_not_live`）。

**需要额外证明**

| 需要 | 已有 | 还缺 |
| --- | --- | --- |
| 精确性（`CompUnder`、`Exact`、`ExactOn`） | MT 已证：端口轨迹的反向包含推出每个上下文中的反向包含（`MTHttpCompose.rev_ctx`、`MTHttpCompose.rev_under`），相等推出每个上下文观察相等（`MTHttpCompose.traceeqp_ctx`）；前端上下文的反向义务由此闭合，不再需要模拟关系；独立的精确实例是缓冲式后端（`MTHttpBuf.buf_traceeq`、`MTHttpBuf.buf_ctx`） | 对 PC 的实现侧模型证明反向包含。HAProxy 的 `IStepH` 还缺 stage 完备性与 `IEnv` 中的可达性（MT38）；nginx 的 `IStep` 没有对应工作；PC 不提供 |
| 环境相对的精确性 | `MTHttpCompose.exacton_front`：前端保证环境时提升到前端上下文 | PC 的环境（`Env`、`IEnv`、`IGave`）限制实现自己的迁移，profile 一侧没有对应限制（两侧环境不同）；要写成端口轨迹上的环境 |
| 观察充分性 | — | PC 的投影只登记，不证明（PC128）；需要 P3/PES 的论证 |

**仍属于 MT 的开放研究问题**

| 问题 | 已知 |
| --- | --- |
| 整个研究域上的可表达性 | 完整 H1 不可表达（`MTHttp.h1_not_expressive`），可表示子域 `MTHttpCompose.H1X` 上精确可表达（`MTHttpCompose.h1x_expressive`）；PC 的实现侧模型是否在 `H1X` 中，取决于上面的反向包含 |
| 有效表示与可判定性 | 完整 H1 没有有效原始表示（`MTHttpEff.h1_no_rawrep`）；有效子域 `MTHttpEff.H1E` 上安全问题的可判定性、`EffectiveCQFor` 仍开放 |
| 两个可变组件与多端口组件的组合 | `MTPortTrace.par_trace_eq` 只换一个组件；对称版本与多端口划分开放 |
| 从 H1 观察到 SD 载体的映射；SD 的普遍充分性与必要性 | 开放 |

PC 的三份声明可以作为 MT 的具体实例：一个前端、一个后端、一个组合，加一个合成组件。它们不是这些普遍命题的证明。

## PC139：复现、成本与接入

**复现。** 按 PC-F28 的三个等级：

- 只做数据层检查（R1，约 30 秒，Python 标准库）：`scripts/pc-accept.sh`；
- 连同证明一起检查（R2，需要 nix 环境与完整构建）：`scripts/pc-accept.sh --with-proofs`；
- 核对源码（R3 中的哈希与行号部分）：把 `NGINX_SRC`、`HAPROXY_SRC` 指向固定提交的源码树，再运行 `scripts/check-pc-source-map.py --impl nginx` 与 `--impl haproxy`。

**成本比较。** 数字取自报告的成本表：

| 组件 | Rocq 文件 | 行数 | 定理 | 任务 | 源码对应行 | 机器 / 审查 / 经验 / 前提 / open |
| --- | --- | --- | --- | --- | --- | --- |
| nginx 1.31.10 | 5 | 2210 | 81 | 50 | 40 | 22 / 9 / 1 / 9 / 2 |
| HAProxy 3.5.0 | 4 | 1237 | 61 | 20 | 38 | 17 / 5 / 1 / 7 / 3 |
| 合成中继（PC125） | 1 | 116 | 4 | 1 | 4 | 3 / 5 / 0 / 2 / 0 |

HAProxy 的 Rocq 规模约为 nginx 的一半，任务数是 nginx 的五分之二。它们的复杂度与已有证明基础不同，所以这个差距不能只归因于方法复用。人工源码审查（40 行对 38 行）几乎没有下降。合成组件说明，一个新组件只需要四条定理就能走完方法，检查器不用改。

**接入指南。** 步骤见 [`pc-method.md`](pc-method.md) 的 PC120 一节与 PC-IV-B 的补充：

1. 写描述文件，包括 `version_series`、`observation`、`required_tags`、`premise_names`，有 VST 一类审计时还要写 `audits`；
2. 写实现侧模型与 `Evidence`，打包成 `Case`；
3. 写源码对应三张表；
4. 在 `pc-premises.tsv` 登记前提；
5. 写见证；
6. 运行 `pc-proof-deps.py` 与 `pc-accept.sh`。

`examples/pc-synthetic` 是一份最小的完整样例。

## PC140：最终审计与 PC v1.0 闭合声明

**审计结果：**

| 检查 | 结果 |
| --- | --- |
| `scripts/pc-accept.sh`（全部数据检查、生成文件、回归测试，含合成组件） | 通过 |
| 证据表 | 97 行；三条结论都有条件 |
| `pc-proof-deps.py` | 45 个机器行的依赖与证明双向一致 |
| 前提登记 | 与定理陈述和 Section 双向一致 |
| `PCFinal.v` 三条新定理 | Closed under the global context |

审计中没有发现影响已有定理成立的问题。PC-F27 改正的是依赖登记，不是定理。

**文档索引：**

| 文档 | 内容 |
| --- | --- |
| [`pc.md`](pc.md) | 总览，PC01–PC140 |
| [`pc-method.md`](pc-method.md) | 方法 |
| [`pc-final.md`](pc-final.md) | 本文 |
| [`pc-statements.md`](pc-statements.md) | 最终声明 |
| [`pc-report.md`](pc-report.md) | 报告 |
| [`pc-nginx-audit.md`](pc-nginx-audit.md)、[`pc-haproxy-audit.md`](pc-haproxy-audit.md) | 源码审计 |
| `docs/pc-evidence.tsv`、`docs/pc-premises.tsv`、`docs/pc-evidence-graph.json`、`docs/pc-repro.json` | 机器可读数据 |

**闭合声明。** PC v1.0 阶段性闭合，交付以下内容：

- 通用符合性理论（PC132）；
- 三份条件性声明，前提、人工假设、开放义务与观察语义限制逐行登记（PC133–PC136）；
- 一套跨实现复用、证据分级、支持组合并可自动审计的方法；
- 与 Profile 3.0、MT 的接口（PC137、PC138），并关闭 P3 登记的 P3-O45。

闭合不表示开放义务已经解决：N13、N8n、H12、H8g、H8h1 仍然开放；C 程序到实现侧模型仍只有人工审查。以后若有工作推进这些义务，按本方法登记即可，不需要改方法。后续的理论重心转到 MT。
