# MT-III-B2：性质相对的表达能力（MT-F16–MT-F18、MT61–MT70）

MT-III-B（[`mt-v6.md`](mt-v6.md)）得到两个结论：
- SD 边界安全只推出提交计数完整性，与请求语义完整性互不蕴含；
- 同一观察对一项性质充分，对另一项可以不充分。

因此本阶段调整 MT 的核心问题：不再问一个抽象是否表达了软件的全部行为，而问它是否表达了指定的安全性质。

新增：
- `theories/MTPropExpr.v`：MT61–MT67、MT-F16、MT-F18。基础文件，只依赖 `PSRealize` 与 `MTSufficiency`，不含 HTTP。
- `theories/MTBaseline.v` 追加 `MTBaseline.sem_hap_incomparable`（MT-F17）。

修改：
- `docs/mt-v6.md`：按 MT-F16–MT-F18 更正。
- 入口片段、`scripts/check-mt.sh`、`scripts/mt-indep.py`。

**不修改 Profile v2、Profile v3、SD、ES、INV、EV 的任何定义，不修改 README。** 没有 `Admitted`，没有新的全局公理。

## 0. 结论

1. **性质充分性就是一个包含关系（MT63）。** 在研究域 `W` 上，观察 `alpha` 对性质 `Q` 充分，当且仅当观察等价包含于性质等价（`MTPropExpr.suff_iff_incl`）。这是新研究目标的核心谓词。完整行为表达是它的一个更强特例。
2. **三层等价，每层的包含都要单独证明（MT62–MT64）。**
   - 实现关系 `I` 包含于观察等价，当且仅当 `I` 保持观察（`MTPropExpr.incl_ia`）。
   - 观察等价包含于性质等价，恰好是观察充分性。
   - 两项都成立时，`I` 包含于性质等价（`MTPropExpr.chain_incl`）。第二项包含从不作为前提加入。
   - 两个反方向都可能失败（`MTPropExpr.strict_ia`、`MTPropExpr.strict_aq`），正方向本身也可能失败（`MTPropExpr.fail_ia`、`MTPropExpr.fail_aq`）。这些见证都是 `bool` 与 `unit` 上的有限模型。
3. **观察精化（MT65）。** 关系形式是 `MTPropExpr.refine_rel`，复用 `MTSufficiency.refine_sufficient`，没有重证。
   - 只要两个观察在 `W` 上有相同的核，充分性就相同（`MTPropExpr.kernel_suff`）。
   - 只比较 `W` 上的点，不要求可达域之外的任何性质。
4. **性质族（MT66）。** 一个观察对性质族充分，有三种说法，它们恰好等价：
   - 观察等价包含于联合性质等价（`FamilySufficient`）；
   - 每个成员各自充分（`EachSufficient`，`MTPropExpr.family_iff_each`）；
   - 存在一个从性质索引到观察谓词的统一映射（`UniformSufficient`，`MTPropExpr.uniform_iff_family`）。

   统一映射是逐个索引取可能性像 `PSRealize.DiaW` 得到的，不用任何选择原则（`MTPropExpr.uniform_canonical`）。

   有效版本严格更强。布尔值的统一映射 `BoolUniform` 推出每个成员逐点可判定（`MTPropExpr.bool_uniform_dec`）。若要它对 `unit` 上每个单成员族都成立，就要求排中律（`MTPropExpr.bool_uniform_lem`）。

   联合充分性推出合取的充分性（`MTPropExpr.conj_of_family`），反方向不成立：合取可以充分，而每个成员都不充分（`MTPropExpr.conj_not_family`）。
5. **旗舰结论：什么时候必须表达完整行为（MT67）。** 设 `b` 是完整行为，`Qf` 是性质族。
   - **固定一个抽象。**
     - 若性质族区分不同的完整行为（`Separates`），则对性质族充分推出保持完整行为（`MTPropExpr.fam_full`）。
     - 若每个成员都是完整行为的函数（`ThroughBehaviour`），则保持完整行为推出对性质族充分（`MTPropExpr.full_fam`）。
     - 两个条件都成立时，两者等价（`MTPropExpr.fam_iff_full`）。
   - **对一切抽象同时陈述（在 `W` 上的核上）。**
     - 联合性质等价是最粗的充分核（`MTPropExpr.fameq_coarsest`）。
     - 「每个充分的核都保持完整行为」，恰好等价于性质族区分完整行为（`MTPropExpr.all_kernels_iff`）。
   - **不区分时严格更弱。** 性质族不区分完整行为时，它可以由一个丢失完整行为的抽象表达（`MTPropExpr.prop_weaker`）。

   这回答了本阶段的问题：**安全性质所需的表达能力严格弱于完整行为表达能力，当且仅当性质族不能区分目标行为。** 「当且仅当」的精确形式是 `MTPropExpr.all_kernels_iff`，它是关于一切核的陈述。对一个固定的抽象，只有 `MTPropExpr.fam_iff_full` 在两个前提下成立。全部证明是构造性的。
6. **复审更正。**
   - **MT-F16：载体可恢复与性质可表达。**
     - 载体分解推出载体上每个性质都观察充分（`MTPropExpr.carrier_to_property`）；
     - 反方向不成立（`MTPropExpr.property_not_carrier`）；
     - 读取器合同登记为已证的充分条件，合同外只证明了无条件推广不成立，合同的必要性未证。
   - **MT-F17：参数化关系与固定关系。**
     - `MTSDCarrier.faithful_commit` 是 `Contract_R ⇒ CommitOK_R`；
     - 固定的语义完整性只是 `R = req_sim` 的实例（`MTBaseline.spec_sem_all`）；
     - `Rq_sem` 与 `Rq_hap` 互不蕴含（`MTBaseline.sem_hap_incomparable`），二者都推出 `Rq_view`。
   - **MT-F18：单模型与模型族。**
     - 区分 `PerModel`（每个模型各有一个观察谓词）与 `UniformModels`（一个谓词适用于全部模型）；
     - 统一推出逐个（`MTPropExpr.uniform_per_model`），反之不然（`MTPropExpr.per_model_not_uniform`）；
     - 统一充分恰好是模型不交并上的充分（`MTPropExpr.uniform_iff_union`）；
     - `MTSDCarrier.no_obs_decider`、`MTBaseline.view_not_on_carrier` 都是并集上的否定结论。

## 1. MT61：术语与量词

| 术语 | 定义 | 量词范围 | Rocq |
| --- | --- | --- | --- |
| 观察充分 | 存在观察谓词，在 `W` 上与性质一致 | 一个研究域、一个观察、一个性质 | `MTSufficiency.ObsSufficient` |
| 观察等价、性质等价 | 观察相同；性质真值相同 | `W` 中的点对 | `MTPropExpr.EqA`、`MTPropExpr.EqQ` |
| 族充分 | 观察等价包含于联合性质等价 | 一个观察、全部成员 | `MTPropExpr.FamilySufficient` |
| 统一充分 | 一个从索引到观察谓词的映射 | 同上，映射在量词外 | `MTPropExpr.UniformSufficient` |
| 布尔统一充分 | 统一映射取值为 `bool` | 同上 | `MTPropExpr.BoolUniform` |
| 单模型充分 | 每个模型各有一个观察谓词 | `∀ m ∃ F` | `MTPropExpr.PerModel` |
| 模型族统一充分 | 一个观察谓词适用于全部模型 | `∃ F ∀ m` | `MTPropExpr.UniformModels` |
| 区分完整行为 | 联合性质等价包含于完整行为等价 | `W` 中的点对 | `MTPropExpr.Separates` |
| 保持完整行为 | 观察等价包含于完整行为等价 | 一个观察 | `MTPropExpr.KeepsBehaviour` |
| 核充分 | 一个关系包含于联合性质等价 | 关系，不要求来自函数 | `MTPropExpr.KSufficient` |
| 完整行为表达（旧） | 上下文精确的行为对应 | 一切合法上下文 | `MTExpressiveness.Expressive` |
| 语义忠实（第二层） | 给定的候选谓词与独立标准一致 | 一个候选 | `MTSufficiency.SDCorrect`、`MTAdequacy.Adequate` |

三个层次：
- 第一层：是否存在正确的抽象谓词，即 `ObsSufficient` 与 `FamilySufficient`。
- 第二层：我们实际提出的谓词是否正确，即 `SDCorrect` 与 `Adequate`。
- 第三层：是否有有效判定，即 `BoolUniform` 与 `MTEffective.EffectiveCQ`。

数学存在性、逻辑可判定性、有效可判定性三者分开登记。

## 2. MT62–MT67 定理表

| 定理 | 结论 | 状态 |
| --- | --- | --- |
| `MTPropExpr.suff_iff_incl` | 观察充分 ⇔ 观察等价 ⊆ 性质等价 | PROVED |
| `MTPropExpr.chain_incl` | `I` ⊆ 观察等价，且观察充分，推出 `I` ⊆ 性质等价 | PROVED |
| `MTPropExpr.strict_ia`、`MTPropExpr.strict_aq` | 两个包含都不可逆 | DISPROVED（反方向） |
| `MTPropExpr.fail_ia`、`MTPropExpr.fail_aq` | 两个包含都可能不成立 | DISPROVED（无条件成立） |
| `MTPropExpr.kernel_suff`、`MTPropExpr.refine_rel` | 充分性只依赖核；精化保持充分性 | PROVED |
| `MTPropExpr.family_iff_each`、`MTPropExpr.uniform_iff_family` | 族充分 ⇔ 逐个充分 ⇔ 统一充分 | PROVED（构造性，无选择） |
| `MTPropExpr.bool_uniform_lem` | 布尔统一充分对一切单成员族成立推出排中律 | PROVED |
| `MTPropExpr.conj_not_family` | 合取充分推不出族充分 | DISPROVED |
| `MTPropExpr.fam_iff_full` | 区分且经由完整行为时，族充分 ⇔ 保持完整行为 | CONDITIONAL |
| `MTPropExpr.all_kernels_iff` | 每个充分核保持完整行为 ⇔ 性质族区分完整行为 | PROVED |
| `MTPropExpr.prop_weaker` | 不区分时性质族由丢失完整行为的抽象表达 | PROVED |
| `MTPropExpr.carrier_to_property`、`MTPropExpr.property_not_carrier` | 载体分解 ⇒ 性质充分，反之不然 | PROVED / DISPROVED |
| `MTPropExpr.uniform_iff_union`、`MTPropExpr.per_model_not_uniform` | 统一充分 = 并集上充分；严格强于逐个充分 | PROVED / DISPROVED |
| `MTBaseline.sem_hap_incomparable` | `Rq_sem`、`Rq_hap` 互不蕴含 | DISPROVED（两个方向） |

## 3. MT68：四种独立性

`scripts/mt-indep.py` 通过只证明源码独立。其他三种不能由它推出。

| 标准 | 源码独立 | 数学独立 | 规范独立 | 经验独立 |
| --- | --- | --- | --- | --- |
| `MTHttpCrit.CommitOK`（模板） | PROVED（闭包审计） | CONDITIONAL：`Rq` 的选择决定是否循环 | NOT COMPARABLE：模板本身没有规范内容 | NOT COMPARABLE |
| `MTBaseline.CountIntegrity` | PROVED | PROVED：定义只比较长度，不含 SD 结论 | OPEN：「不提交多于收到的请求」是通常的完整性要求，没有引用具体条文 | OPEN |
| `MTBaseline.CommitCorrespondence` | PROVED | PROVED：视图取自 `ReqFwd.faithful`，与 SD 的载体无关 | CONDITIONAL：依赖前端转发视图（方法、目标、内容）被接受为规范 | OPEN |
| `MTBaseline.SemanticIntegrity` | PROVED | PROVED：`req_sim` 来自 RFC 字段值规范化（`SpRun`） | CONDITIONAL：RFC 9110/9112 中字段值的 SP 等价是人工解读 | OPEN |
| `MTBaseline.Rq_hap` | PROVED | PROVED | NOT COMPARABLE：这是一个实现的行为，不是规范 | OPEN |
| `DADefs.DAuth`、`DADefs.DToken`、`MTBridge.NoReading` | PROVED（DA 与 SD v1.0 互不引用） | CONDITIONAL：见 [`da-independence-v1.md`](da-independence-v1.md) | OPEN | OPEN |
| SD v1.0（`MTBridge.sd_v10`，作为候选） | 不适用（候选，不是标准） | — | — | — |

经验独立需要说明评价材料（历史漏洞、公开文献）与定义制定过程的关系。这是 MT-III-D 的内容，本阶段所有经验独立都登记为 OPEN。

## 4. MT69：MT01–MT60 的继承矩阵

列：定理、原目标、新目标中的用途、适用域、显式前提、状态、计算内容、外部适用性限制。

| 定理 | 原目标 | 新用途 | 适用域 | 显式前提 | 状态 | 计算内容 | 外部限制 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `MTCentral.central_decompose` | 终极命题的分解 | 第二层（语义忠实）的形式框架 | 任意研究域 | — | PROVED | 无 | 抽象 |
| `MTSemanticStrength.central_all_iff_lem` | 语义命题的强度 | 说明第一层的存在性没有计算内容 | 任意研究域 | — | PROVED | 无 | 抽象 |
| `MTEffective.effective_iff_raw` | 有效终极命题 | 第三层的目标 | 原始表示 | 有效表示 | PROVED | 有（Σ 类型判定器） | 研究域需有原始表示 |
| `MTContext.secrel_substitution` | Over/Exact 层的安全迁移 | 完整行为对应作为充分保证 | 合法组合 | `SecRel` | PROVED | 无 | 抽象 |
| `MTEquivalence.ice_lift` | 上下文等价类 | 给定观察下的行为分类，相当于实现层的核 | 合法组合 | — | PROVED | 无 | 抽象 |
| `MTCharacterization.pointwise_not_global` | 可表达性 | 逐点与统一的区分（MT-F18 的前身） | 抽象 | — | DISPROVED | 无 | 抽象 |
| `MTRepresentation.representation` | 表示定理 | 完整行为表达的刻画 | 代表集合 | 代表与每类相交 | PROVED | 无 | 抽象 |
| `MTHttp.simto_over` | HTTP 过近似 | 一个方向的安全迁移 | H1 | 模拟关系 | PROVED | 无 | 研究域比真实后端宽 |
| `MTHttp.h1_not_expressive` | 完整 H1 不可表达 | 完整行为表达过强的证据 | H1 | — | DISPROVED | 无 | 研究域比真实后端宽 |
| `MTHttpCompose.ice_iff_traceeq` | 上下文精确性 | 实现层等价 = 端口轨迹相等 | H1 定义域 | — | PROVED | 无 | 单可变槽 |
| `MTHttpCompose.h1x_maximal` | 最大可表达子域 | 完整行为表达的边界 | H1，固定上下文 | — | PROVED | 无 | 单可变槽 |
| `MTHttpBuf.buf_ctx` | 第一个精确实例 | 完整行为对应的正例 | 缓冲式后端 | — | PROVED | 无 | 与 profile 共享读取器 |
| `MTHttpEff.h1_no_rawrep` | 有效表示边界 | 第三层的否定结论 | 完整 H1 | — | DISPROVED | 无 | 抽象对角化 |
| `MTHttpEff.h1e_expressive` | 有效子研究域 | 第三层的候选研究域 | H1E | — | PROVED | 有（闭合族可运行） | 族是给定的 |
| `MTSufficiency.obs_sufficient_iff` | 观察充分性 | 新目标的核心谓词 | 可达执行 | — | PROVED | 无 | 抽象 |
| `MTSufficiency.sd_correct_iff` | 三阶段分解 | 第二层的分解 | 可达执行 | — | PROVED | 无 | 抽象 |
| `MTSufficiency.refine_sufficient` | 观察精化 | MT65 的基础 | 可达执行 | 核包含 | PROVED | 无 | 抽象 |
| `MTHttpCrit.buf_commit_sufficient` | 第一个 HTTP 基准 | 性质相对充分性的 HTTP 正例 | 缓冲式后端 | 任意读取器、任意 `Rq` | PROVED | 无 | 一个后端模型 |
| `MTBaseline.classification` | 五个性质的分类 | 不同性质需要不同观察的 HTTP 证据 | 缓冲式后端 | — | PROVED / DISPROVED | 无 | 一个后端模型 |
| `MTBaseline.sdsafe_count` | SD 与基准的关系 | 第二层：SD 的单向保证 | 缓冲式后端 | — | PROVED | 无 | 一个后端模型 |
| `MTSDCarrier.carrier_factor` | 观察到载体 | 载体可恢复（强于性质充分） | 缓冲式后端 | 读取器合同 | CONDITIONAL | 无 | 合同只在一个真实运行上验证 |
| `MTSDCarrier.no_obs_decider` | 读方边界不可观察 | 模型族统一充分的否定 | 两个模型的并集 | — | DISPROVED | 无 | 不涉及单模型 |
| `MTBaseline.h1_instance` | 受限正面实例 | 适用域非空 | 一个运行 | — | PROVED | 有（`vm_compute`） | 一个运行 |
| `MTBridge.sd_v10_dtoken_adequate` | SD 与 DA 的对应 | 第二层，在 SD 载体上 | SD 载体 | 观察携带载体 | CONDITIONAL | 无 | 研究域观察到载体的映射见 MT-III-B |

AR 资产与入口文档继续是定理的权威索引。本矩阵只登记用途的变化，不另建定理数据库。

## 5. MT70：范围冻结与八维报告

### 研究目标调整的数学原因

`MTPropExpr.all_kernels_iff` 与 `MTPropExpr.prop_weaker` 说明：只要安全性质族不区分完整行为，表达它所需的抽象就可以严格粗于完整行为。`MTHttp.h1_not_expressive` 与 `MTHttpEff.h1_no_rawrep` 说明完整行为表达在 HTTP 研究域上代价很高。`MTBaseline.classification` 说明 HTTP 上确实存在需要不同信息的不同性质。所以 MT 不再把更多实现的完整 `Exact` 对应作为默认目标。P3、PC、PES 仍可独立推进各自的行为对应。

### 八维报告（本阶段）

| 维度 | 本阶段结论 | 状态 |
| --- | --- | --- |
| Expressiveness | 性质族充分的三种说法等价；完整行为表达只在性质族区分行为时必要 | PROVED |
| Adequacy | SD 相对固定 HTTP 基准：只推出计数；与语义互不蕴含 | PROVED / DISPROVED（MT-III-B） |
| Soundness | SDsafe ⇒ 计数；合同_R ⇒ `CommitOK_R` ∧ SDsafe | PROVED / CONDITIONAL |
| Completeness | 计数 ⇒ SDsafe 未研究；语义完整性 ⇒ SDsafe 不成立 | OPEN / DISPROVED |
| Effectiveness | 布尔统一映射要求逐点可判定，一般要求排中律 | PROVED |
| Decidability | 本阶段未研究 HTTP 上的判定过程 | OPEN |
| External Validity | 规范独立部分为条件性，经验独立全部未建立 | OPEN |
| Limitations | 见下节 | — |

### 范围与排除项

本阶段包括：
- 一般抽象层的性质充分性理论；
- 已有 HTTP 结果的重新分类；
- 量词更正。

明确排除：
- 修改任何冻结或候选定义（Profile v2、v3、SD、ES、INV、EV）；
- 修改 README；
- 构造新的实现对应；
- 真实软件上的实验；
- 漏洞或 PoC。

MT70 验收后再单独审查首页核心命题是否需要调整。

### 局限

- `MTPropExpr` 的定理都是一般抽象层的，HTTP 上只有 MT-III-B 的实例。
- 核层的「对一切抽象」陈述用关系表示。若要把它限定为函数核，需要商或命题外延，本文不引入。
- 规范独立与经验独立没有机器证据，只是登记。

### 后续

| 阶段 | 主题 | 验收目标 |
| --- | --- | --- |
| MT-III-C | SD 语义有效性 | SD 1.0 独立语义评价报告 |
| MT-III-D | 外部有效性 | 公开、已修复的历史材料上的解释一致性评价 |
| MT-IV | 可判定性边界 | 有效表示、构造性与判定性条件 |
| MT-V | 统一元理论 | 三个基础问题的严格答案 |
