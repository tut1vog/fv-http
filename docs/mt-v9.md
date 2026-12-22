# MT-III-D：性质相对的抽象与证据迁移（MT-F23–MT-F26、MT81–MT90）

前几阶段的结论都写在单条执行上。项目关心的是系统级安全保证：一个系统有多条允许执行。本阶段回答：抽象系统与具体系统的轨迹集合不同时，什么条件能支持系统级保证的迁移。

本阶段不再组织历史案例评价。评价由 EVAL 按 [`eval-protocol.md`](eval-protocol.md) 负责，这里只给出 EVAL 结论能支持的数学主张（MT88）。

新增文件：`theories/MTSystem.v`（基础文件，不含 HTTP、SD、DA 名称；复用 `PFTrace`、`PFTransfer`、`MTSufficiency`）。`theories/MTSemAdequacy.v` 与 `theories/MTPropExpr.v` 追加复审更正所需定理。

**不修改任何冻结定义，不修改 README。** 没有 `Admitted`，没有新的全局公理。五种结论状态与证据来源的约定见 [`mt-v7.md`](mt-v7.md) 第 3 节。

## 0. 结论

1. **系统级性质有两类。** 一个系统性质能写成「每条执行都满足 Q」，当且仅当它成立等价于它在每个单执行子系统上成立（`MTSystem.safe_form`）。「系统至少有一条执行」不是这类性质（`MTSystem.nonempty_not_safe`）。
2. **轨迹相等是最强要求。** 轨迹相等推出任意性质族上的系统等价（`MTSystem.traces_syseq`）。对全部性质的系统等价恰好是轨迹相等（`MTSystem.all_props_iff_traces`，构造性）。指定的较小性质族可能允许严格弱化（`MTSystem.syseq_not_traces`，性质非恒真）；并非每个较小的族都如此：能区分一切系统恰好等于每个系统对闭包 `cl` 封闭（`MTSystem.separates_iff_closed`，`MTSystem.proper_family_separates` 是能区分系统的非全部谓词族）。给定性质族，系统等价有轨迹层的充要条件（`MTSystem.syseq_iff_closure`）。
3. **逐执行充分性与系统级充分性不同。** 前者推出后者（`MTSystem.obs_syssuff`）。当合法系统类包含每个单执行系统时，二者等价（`MTSystem.syssuff_obs`）。合法系统类更小时，系统级充分推不出逐执行充分（`MTSystem.syssuff_not_obs`）。
4. **单向包含恰好支持抽象层安全性质的迁移。** 「抽象系统上每个安全性质都迁移到具体系统」当且仅当具体执行的像落在抽象系统内（`MTSystem.transfer_all_iff`）。要双向迁移每个性质，当且仅当像恰好相等（`MTSystem.exact_all_iff`）。单个给定性质可以在没有包含的情况下被保持（`MTSystem.preserve_without_inclusion`）。
5. **逐模型的系统级充分性没有内容。** 每个模型只有一个系统时，逐模型结论恒成立（`MTSystem.single_trivial`）。跨模型统一结论有内容：它恰好要求像相同的合法系统判决相同（`MTSystem.uniform_sys_iff`）。
6. **性质等价不对上下文封闭。** `MTSystem.syseq_not_ctx` 给出反例。充分条件是性质族对上下文的最弱前置条件封闭（`MTSystem.syseq_ctx`）；轨迹相等则对一切这类上下文保持（`MTSystem.traces_ctx`）。
7. **有限证据的推广需要独立定理。** 要么覆盖全部执行（`MTSystem.cover_safe`），要么覆盖全部抽象像且另有观察充分性定理（`MTSystem.repr_safe`）。缺少后者时覆盖像不够（`MTSystem.repr_needs_suff`）。

## 1. 复审更正（MT-F23–MT-F26）

| 编号 | 问题 | 处理 | 定理 |
| --- | --- | --- | --- |
| MT-F23 | 「对任意有限样本都成立」漏掉前提：研究域中要有一点不在样本内；且标准是按样本构造的 | 补全覆盖充分性与样本一致性；`sample_not_faithful` 只反驳一般推理规则，不能据此否定某个事先固定的外部标准 | `MTSemAdequacy.sample_cover_faithful`、`MTSemAdequacy.faithful_sample` |
| MT-F24 | 「对更强标准只能主张完备」超出 `between` | 区分蕴含、严格蕴含、等价；严格性要给研究域中的见证 | `MTSemAdequacy.strictly_stronger`、`MTSemAdequacy.strictly_weaker`、`MTSemAdequacy.equiv_faithful` |
| MT-F25 | `EffectiveUniform` 的强度表述不清 | 编码有左逆时它与 `BoolUniform` 等价，定位为编码层的布尔统一表示；两者都在 `Prop` 中，不能提取出计算数据；有效算法留给 MT-IV | `MTPropExpr.bool_eff_iff` |
| MT-F26 | 由 `DToken` 与 SD 等价推出「缺少独立性」是跳步 | 数学等价、共享载体、规范来源、能否作独立证据分开登记 | [`mt-v8.md`](mt-v8.md) 第 3 节 |

## 2. 定义

系统是它的轨迹集合 `M : T -> Prop`。系统级读法 `MTSystem.SafeS M Q` 是「每条执行满足 Q」，与 `PFTrace.Safe` 一致（`MTSystem.safe_pf`）。

| 概念 | 定义 |
| --- | --- |
| 性质族相对系统等价 `MTSystem.SysEq` | 两个系统对族中每个性质的系统级判决相同 |
| 系统级充分 `MTSystem.SysSuff` | 在合法系统类 `L` 上，系统级判决是抽象像的外延函数 |
| 跨模型统一 `MTSystem.UniformSys` | 一个抽象像谓词适用于全部模型的全部合法系统 |
| 上下文 `MTSystem.ctx` | 按执行间关系 `R` 取像；覆盖重命名、限制到子域、投影和静默化 |

## 3. MT81–MT83：系统层

| 定理 | 结论 | 状态 |
| --- | --- | --- |
| `MTSystem.safe_form` | 安全型系统性质的刻画 | PROVED |
| `MTSystem.nonempty_not_safe` | 非空性不是安全型 | DISPROVED |
| `MTSystem.safe_anti` | 系统安全对子系统保持 | PROVED |
| `MTSystem.syseq_iff_closure` | 系统等价 ⇔ 每个系统的执行落在另一个的保证闭包内 | PROVED |
| `MTSystem.all_props_iff_traces` | 全部性质上的系统等价 ⇔ 轨迹相等 | PROVED |
| `MTSystem.syseq_not_traces` | 性质族上的系统等价推不出轨迹相等（存在这样的族） | DISPROVED |
| `MTSystem.separates_iff_closed` | 族区分一切系统 ⇔ 每个系统对 `cl` 封闭 | PROVED |
| `MTSystem.cl_extensive`、`MTSystem.cl_monotone`、`MTSystem.cl_idempotent` | `cl` 是闭包算子 | PROVED |
| `MTSystem.proper_family_separates` | 不含恒假谓词的真子族仍区分系统 | PROVED |
| `MTSystem.obs_syssuff`、`MTSystem.syssuff_obs` | 逐执行与系统级充分性的关系 | PROVED / CONDITIONAL |
| `MTSystem.syssuff_not_obs` | 系统级充分推不出逐执行充分 | DISPROVED |

## 4. MT84：单向保证迁移

单向迁移定理本身已经在 PF35 证明：覆盖加保持推出安全迁移，两个前提都不能去掉（`PFTransfer.safe_transfer`、`PFTransfer.safe_transfer_needs_covers`、`PFTransfer.safe_transfer_needs_preserves`）。`MTSystem.transfer_one_way` 是直接复用。本阶段补充对全部性质的充要条件。

| 前提 | 能得到 | 不能得到 |
| --- | --- | --- |
| 抽象包含 + 判决可靠 | 抽象安全 ⇒ 具体安全 | 反方向：抽象系统可以有多余执行（`MTSystem.no_converse_spurious`） |
| 抽象精确 + 判决可靠 | 抽象安全 ⇒ 具体安全 | 反方向：判决可能过严（`MTSystem.no_converse_verdict`） |
| 抽象精确 + 判决双向 | 双向（`PFTransfer.exact_transfer_iff`） | — |
| 指定性质保持 | 该性质的迁移 | 抽象包含；其他性质的迁移 |

## 5. MT85：统一保证

| 定理 | 结论 | 状态 |
| --- | --- | --- |
| `MTSystem.single_trivial` | 单系统上的系统级充分恒成立 | PROVED |
| `MTSystem.uniform_per_sys` | 统一推出逐模型 | PROVED |
| `MTSystem.uniform_sys_iff` | 统一 ⇔ 像相同的合法系统判决相同 | PROVED（构造性） |
| `MTSystem.uniform_from_traces` | 统一的逐执行谓词给出统一的系统级谓词 | PROVED |
| `MTSystem.per_not_uniform` | 逐模型推不出统一 | DISPROVED |

量词要写清楚：`∀M ∃F_M` 在单系统时不提供任何信息；`∃F ∀M` 才是对抽象的要求。

## 6. MT86：上下文

| 关系 | 上下文封闭性 | 依据 |
| --- | --- | --- |
| 轨迹相等 | 对一切关系像上下文保持 | `MTSystem.traces_ctx` |
| 性质族系统等价 | 一般不保持 | `MTSystem.syseq_not_ctx` |
| 性质族系统等价，族对最弱前置条件封闭 | 保持 | `MTSystem.syseq_ctx` |

限定研究域是一种上下文（`R t u` 为 `t = u ∧ D t`），所以全域上的性质等价同样不自动传到子域；单个系统的安全保证则对子域保持（`MTSystem.safe_anti`）。

MT-II 的 `ICE`、`SecEq` 是行为层等价，比性质等价强。它们在本层作为充分条件的用法是：若它们给出组合系统的轨迹相等，则 `MTSystem.traces_syseq` 给出任意性质族上的系统等价。这一衔接是人工审查（REVIEW），本阶段没有为具体的 MT-II 实例写机器证明。`MTSystem.ctx` 是单参数上下文，两个组件的并行组合（轨迹乘积）不在其中。

## 7. MT87：有限证据与推广

| 证据 | 能支持 | 附加证明义务 |
| --- | --- | --- |
| 有限样本一致 | 样本内的一致 | — |
| 研究域完全覆盖 | 全域结论（`MTSemAdequacy.sample_cover_faithful`、`MTSystem.cover_safe`） | 证明覆盖 |
| 抽象像覆盖 + 独立的充分性定理 | 系统级结论（`MTSystem.repr_safe`） | 证明充分性与像覆盖 |
| 统计或经验支持 | 不在本文的逻辑中表达 | EXTERNAL |

## 8. MT88：EVAL 主张接口

EVAL 的等级定义与评分规则以 [`eval-protocol.md`](eval-protocol.md) 为准。下表只解释各等级能支持的数学主张，不建立新等级，不重新评分。证据来源为 REVIEW。

| EVAL 等级 | MT 可以接受的理论解释 | 不能自动推出 |
| --- | --- | --- |
| L1 Taxonomic | 存在概念分类对应 | 形式语义正确 |
| L2 Descriptive | 现象已有形式化描述 | 独立推导成立 |
| L3 Representable | 参与组件在模型中有表示 | 一般表达充分性（需 `ObsSufficient` 类定理） |
| L4 Derivable | 指定范围内有满足评价规则的推导 | 普遍适用性（`MTSemAdequacy.sample_not_faithful`） |
| L5 Generalizable | 有条件明确的全称定理与非空性证据 | 所有现实 HTTP 实现成立（模型与实现的包含是另一项义务，见 `MTSystem.transfer_all_iff`） |

## 9. MT89：假设、外部依据与非空性

| 假设 | 出现位置 | 能否由机器证明得到 | 非空性证据 |
| --- | --- | --- | --- |
| 具体执行的像包含在抽象系统内 | `MTSystem.transfer_all_iff`、PC 一致性 | 按对应层次，见下表 | 缓冲式后端等模型实例 |
| 合法系统类包含单执行系统 | `MTSystem.syssuff_obs` | 取决于研究域定义 | 可任意组合执行的系统类 |
| 性质族对最弱前置条件封闭 | `MTSystem.syseq_ctx` | 可以，逐上下文证明 | 全部性质的族显然封闭 |
| 观察充分性 | `MTSystem.repr_safe` | 可以（`MTHttpCrit.buf_commit_sufficient`） | 缓冲式后端 |
| 标准本身符合规范意图 | 一切对外主张 | 不能（EXTERNAL） | — |

实现与模型的对应分层登记（MT-F29）：

| 对应层次 | 可能的证据 |
| --- | --- |
| 数学模型到数学模型 | ROCQ |
| 实现状态机到 Profile | ROCQ |
| 部分源码语义到函数模型 | ROCQ / MIXED（如部分 C 函数的 VST 证明） |
| 构建、配置与部署符合性 | AUDIT / REVIEW / EXTERNAL |
| 外部规范与经验解释 | REVIEW / EXTERNAL |

对照实例：IV-I（PR #486，撰写本文时尚未合并）的 nginx 与 HAProxy 联合结论在实现模型与规定环境前提下给出观察保证，尚未提升到完整 C 程序。EVAL-I 冻结的基准有 54 个现象（评价分母 46，另有 4 个对照、4 个范围外），本轮只做登记与冻结，尚未评分，本文不据此推断任何解释率或覆盖率。

## 10. MT90：回答

1. **逐执行性质与系统级性质有何区别？** 安全型系统性质就是逐执行性质的全称化；存在性一类的系统性质不是。
2. **哪些系统级保证由单向包含支持？** 恰好是抽象层安全性质沿抽象映射的迁移，再加上逐执行的判决可靠性。
3. **哪些性质需要更强的对应？** 固定性质的充分条件与性质族的必要条件要分开（MT-F27）：

| 结论 | 已有的充分条件 | 依据 |
| --- | --- | --- |
| 抽象安全 ⇒ 具体安全 | `Covers` + `Preserves` | `PFTransfer.safe_transfer` |
| 具体安全 ⇒ 抽象安全 | `Reflects` + `ReflectsP` | `PFTransfer.safe_reflect` |
| 抽象违反 ⇒ 具体违反 | `Reflects` + `ReflectsP` | `PFTransfer.violation_transfer` |
| 安全与违反的双向迁移 | `Exact` + `Preserves` + `ReflectsP` | `PFTransfer.exact_transfer_iff` |
| 一切抽象谓词的双向迁移 | 抽象像精确相等（充要） | `MTSystem.exact_all_iff` |

精确轨迹对应不是某个给定性质反向迁移的必要条件（`MTSystem.reverse_without_exact`）。
4. **轨迹相等何时可以换成较弱的性质保持？** 当只关心一个固定性质族，且使用的上下文使该族保持封闭时。
5. **单模型与跨模型如何区分？** 系统级的单模型结论在单系统时恒成立；跨模型统一结论要求像相同的系统判决相同。
6. **EVAL 结果支持哪些理论主张？** 见第 8 节。有限材料上的结论不外推。
7. **哪些外部假设机器证明给不出？** 构建与部署符合性（源码层对应部分可由机器证明，见第 9 节）、标准与规范意图的一致、评价者的独立性与评价依据的忠实性。评价者一致的程度本身可以做数学或统计上的形式化，本文没有做。

### 八维报告

| 维度 | 结论 | 状态（证据） |
| --- | --- | --- |
| Expressiveness | 系统级与逐执行充分性的关系已刻画 | PROVED / CONDITIONAL（ROCQ） |
| Adequacy | 本阶段不改变 SD 的评价 | 见 [`mt-v8.md`](mt-v8.md) |
| Soundness | 单向迁移的充要条件 | PROVED（ROCQ） |
| Completeness | 给定性质的反向迁移只需反射覆盖与性质反射；全部谓词的双向迁移等价于像相等 | PROVED（ROCQ） |
| Effectiveness | `EffectiveUniform` 是编码层表示 | PROVED（ROCQ）；算法有效性 OPEN |
| Decidability | 未研究 | OPEN |
| External Validity | 模型到实现的包含是外部义务 | OPEN（EXTERNAL） |
| Limitations | 见下节 | — |

## 11. 局限

- 全部定理在一般抽象层，本阶段没有新的 HTTP 实例。当前 Profile v3 与 SD 1.0 在目标 HTTP 研究域上是否充分，仍未建立。
- 系统只用轨迹集合表示，不涉及分支时间性质、公平性和活性。
- 上下文是单参数的关系像。
- 与 MT-II 上下文等价的衔接、EVAL 接口表是人工审查，不是机器证明。

按评审意见，MT90 验收后阶段性闭合 MT-III，下一阶段是 MT-IV（可判定性）。
