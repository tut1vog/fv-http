# MT-II 收尾与 MT-III-A：独立标准与观察充分性（MT-F11、MT-F12、MT41–MT50）

MT-II-C（[`mt-v4.md`](mt-v4.md)）给出了 HTTP 研究域上的表达能力刻画。本阶段先补两处，使 MT-II 可以阶段性闭合：

- MT-F11：H1X 的最大性。
- MT-F12：可索引、原始可表示、有效呈现三者的区分。

然后启动 MT-III（可靠性与完备性）的第一部分 MT-III-A。这一部分要回答：在讨论 SD 是否正确之前，现有观察是否保留了足够的信息，使一个独立于 SD 的安全标准可以在观察上陈述。

新增文件：
- `theories/MTSufficiency.v`：MT41–MT45，基础文件，只依赖 PF、PS。
- `theories/MTHttpCrit.v`：MT47、MT49、MT50，H1 的执行层与一个独立 HTTP 基准。

修改：
- `theories/MTHttpCompose.v`：MT-F11。
- `theories/MTHttpEff.v`：MT-F12。
- `scripts/check-mt.sh`、`scripts/mt-indep.py`。

**不修改任何冻结定义**，H1 的语义不变；没有 `Admitted`、没有新的全局公理。

## 结论

1. **H1X 是最大的精确可表达子域（MT-F11）。** 固定 H1 的上下文、环境、观察与 `P3B` 的语义，只限制实现成员资格 `W`。`MTHttpCompose.h1w_expressive_iff` 证明：`H1|_W` 精确可表达，当且仅当 `W` 中每个定义域组件都可表示。`MTHttpCompose.h1w_sub_h1x` 推出，每个可表达的限制都包含在 H1X 中；`MTHttpCompose.h1x_maximal` 是两句合起来的形式。最大性只针对固定的上下文与候选语义；改变观察、上下文或 Profile 空间不在结论内。
2. **四个层次分开（MT-F12）。**
   - 可索引推不出原始可表示：`MTHttpEff.H1I` 可索引（`MTHttpEff.h1i_indexed`），但没有 `RawRep`，仍由上下文上的对角化得到（`MTHttpEff.indexed_not_raw`）。
   - 原始可表示（每个实现都在某个合法组合中时）推出可索引：`MTHttpEff.rawrep_indexed`。
   - `MTHttpEff.h1e_rawrep` 对任意族 `rf`、`ff` 成立，强度是「给定族就有代码」，族本身可以是任意数学函数。
   - `MTHttpEff.h1c_rawrep` 是闭合族 `MTHttpEff.crf`、`MTHttpEff.cff` 上的实例。它闭合、无公理，解码可以运行（`MTHttpEff.h1c_decodes`）。这就是本文所说的有效呈现。
   - H1E 的候选空间 `MTHttpEff.P3BE` 上精确可表达（`MTHttpEff.h1e_expressive`），对应关系是函数 `bufC (rf n) ↦ rf n`。
3. **观察充分性有精确判据（MT41–MT43）。** 标准写在执行上。`MTSufficiency.ObsSufficient` 的意思是：存在观察上的谓词，在每个可达执行上与标准一致。判据直接复用 `PSRealize.expressible_iff`：充分当且仅当标准在可达执行的观察等价类上为常值（`MTSufficiency.obs_sufficient_iff`）。新的内容有三条：
   - 可能性像总是见证（`MTSufficiency.canonical_witness`）；
   - 见证在可达观察上唯一，在可达观察之外不受约束（`MTSufficiency.witness_unique`）；
   - 可达性的限制不能去掉（`MTSufficiency.reach_matters`）。
4. **观察精化保持充分性，粗化可以破坏它（MT44）。** 见 `MTSufficiency.refine_sufficient`、`MTSufficiency.factor_sufficient`、`MTSufficiency.coarsen_breaks`。
5. **三个义务分开（MT45）。** 执行 →β→ 公共观察 →α→ SD 载体。三个义务是：
   1. β 保留信息（`ObsSufficient`）；
   2. α 在可达像上保留信息（`MTSufficiency.AlphaKeeps`）；
   3. SD 谓词在可达像上正确（`MTSufficiency.SDMatches`）。

   相关定理：
   - SD 正确，恰好等于存在满足 3 的 1 的见证（`MTSufficiency.sd_correct_iff`）；3 推出 2（`MTSufficiency.matches_keeps`）。
   - 1 失败时，任何 α、任何 SD 谓词都不正确（`MTSufficiency.stage1_blocks`）。
   - α 合并了标准区分的两个可达执行时，这个 α 上任何 SD 谓词都不正确（`MTSufficiency.stage2_blocks`）。
   - 三个例子各在一个阶段失败（`MTSufficiency.three_failures`）。

   所以一次失败可以定位到具体阶段，而不是一个黑盒命题。
6. **H1 下面有了独立的执行层（MT47）。** H1 中执行即观察，信息保留是平凡的。`MTHttpCrit.HRun` 是组件的运行，含状态与内部事件；`MTHttpCrit.hbeta` 是它的端口投影。可达运行的投影恰好是端口轨迹（`MTHttpCrit.hbeta_img`），加上 `PR` 恰好是 H1 的单独观察（`MTHttpCrit.hobs_img`）。H1 本身没有改。
7. **一个独立的 HTTP 安全基准，观察充分（MT49）。** `MTHttpCrit.CommitOK` 要求后端提交的每个请求，按顺序在关系 `Rq` 下对应于它收到的写的一个前缀。也就是说，不提交没写过的请求，也不打乱顺序。它读执行：终态的已提交列表和历史中收到的写。它不引用 SD、DA、PES、P3 的任何定义，这一点由 `scripts/mt-indep.py` 审计。
   - 对缓冲式后端与任意读取器，它在端口观察上充分（`MTHttpCrit.buf_commit_sufficient`），在 H1 观察上也充分（`MTHttpCrit.buf_commit_hobs`）。
   - 两种判决都可达（`MTHttpCrit.commit_nonvacuous`）。这是族级非平凡性：正例是空运行，反例用另一个读取器 `mr0`；单个固定模型上的非平凡性见 [`mt-v6.md`](mt-v6.md) MT-F14。
   - 隐藏状态上的标准一般不充分（`MTHttpCrit.hidden_insufficient`）。
8. **剩下的只在观察上（MT50）。** 对端口观察上的任意 α 与 SD 谓词，相对 `CommitOK` 的正确性恰好是 `SDMatches CommitObs`（`MTHttpCrit.buf_sd_reduces`）。第一阶段已经一次性解决，剩下的是只关于观察的命题。

## MT-F11：H1X 的最大性

| 定理 | 内容 |
| --- | --- |
| `MTHttpCompose.alone_eq_traceeqp` | 单独上下文中观察相等推出端口轨迹相等 |
| `MTHttpCompose.h1w_expressive_iff` | `Expressive (H1W Q W) (P3BW Q W)` ⇔ `∀ c, HDom c → W c → Representable c` |
| `MTHttpCompose.h1w_sub_h1x` | 可表达的限制包含于 H1X |
| `MTHttpCompose.h1x_maximal` | H1X 可表达，且是最大的 |

`MTHttpCompose.H1W` 与 `MTHttpCompose.P3BW` 只改实现的成员资格；上下文、环境、观察、`ptrace` 不变。

## MT-F12：表示的四个层次

| 层次 | 含义 | Rocq | 完整 H1 | `H1I`（族内组件，全部前端） | `H1E`（族内组件，族内前端） |
| --- | --- | --- | --- | --- | --- |
| Indexed | 某个函数从代码触到每个域内实现 | `MTHttpEff.IndexedL` | 否（`MTHttpEff.h1_no_class_code` 更强） | 是 | 是 |
| RawRepresentable | 存在 `RawRep` | `MTEffective.RawRep` | 否 | 否（`MTHttpEff.indexed_not_raw`） | 是（`MTHttpEff.h1e_rawrep`，对任意族） |
| EffectivelyPresented | `RawRep` 是闭合、无公理的项，解码可运行 | `MTHttpEff.h1c_rawrep`、`MTHttpEff.h1c_decodes` | 否 | 否 | 闭合族 `crf`、`cff` 上是 |
| Decidable | 表示上存在统一判定算法 | `MTEffective.EffectiveCQ` | — | — | 未研究（MT-IV） |

「有效呈现」是元层面的性质，和 MT08 的判定过程一样：它说的是这个项是怎么写出来的（`scripts/check-mt.sh` 对 `MTHttpEff.h1c_rawrep` 做 `Print Assumptions`），不是 Rocq 内部的谓词。

`h1e_rawrep` 的实际强度：对**任意**族 `rf : nat -> rdr`、`ff : nat -> FrontPar`，代码 `[k; m; n]` 解码为「上下文 k/m、组件 `bufC (rf n)`」。族可以是没有算法的数学函数，所以它只说明了在族之上可以编码。闭合族的具体内容：

- `MTHttpEff.crf n` 在手里有 `n` 个字节时拒绝，之前等待；
- `MTHttpEff.cff m` 是 nginx 参考前端，限制为 `m`，不提前拒绝，没有 host，不缓冲，单分片。

H1E 的候选空间 `MTHttpEff.P3BE` 是族中的读取器。`MTHttpEff.h1e_expressive` 用函数关系 `MTHttpEff.RE` 证明精确可表达；它比 `MTHttpEff.h1e_exact` 的逐组件结论更强，是 `Expressive` 本身。

## MT41–MT43：执行层的独立标准与可达观察分解

设置：执行类型 `T`、可达执行 `XReach`、观察投影 `beta : T -> O`、执行上的标准 `QT : T -> Prop`。

| 定理 | 内容 | 复用 |
| --- | --- | --- |
| `MTSufficiency.obs_sufficient_expressible` | `ObsSufficient` 就是 `rsys XReach` 上的 `Expressible` | `PFExpress.Expressible` |
| `MTSufficiency.obs_sufficient_iff` | 充分 ⇔ 可达执行上同观察同判决 | `PSRealize.expressible_iff` |
| `MTSufficiency.obs_insufficient` | 可达执行中同观察、判决不同 ⇒ 不充分（构造性） | `PSRealize.unrepw_not_expressible` |
| `MTSufficiency.canonical_witness` | 充分时可能性像 `DiaW` 是见证 | — |
| `MTSufficiency.witness_unique` | 任意两个见证在可达观察上一致 | — |
| `MTSufficiency.reach_matters` | 可达执行上充分，不推出全部执行上充分 | — |

一般因子分解定理没有重新证明。新内容是这三点：标准放在执行层；见证在像上唯一，像外自由；可达性的限制必要。`witness_unique` 的意思是：观察层标准 `Q_O` 由 `Q_T` 唯一决定的部分只在可达观察上，像外的取值是任意选择，不是一个证明出来的结论。

## MT44：观察精化

| 定理 | 内容 |
| --- | --- |
| `MTSufficiency.refine_sufficient` | 可达执行上 β1 区分得不少于 β2，β2 充分 ⇒ β1 充分 |
| `MTSufficiency.factor_sufficient` | β2 经 β1 分解时同上 |
| `MTSufficiency.coarsen_breaks` | 恒等观察充分，常值观察不充分 |

与 `MTMinimal.coarsen_secrel` 的方向相反：表达性（Profile 与实现之间）在观测粗化下保持；观察充分性（标准与观察之间）在观测精化下保持。观测越细，越容易陈述标准，也越难被 Profile 精确表达。这正是 `MTRepresentation.refinement_tradeoff` 所说的权衡在 MT-III 一侧的另一面。

## MT45：三个阶段

| 阶段 | 义务 | 定义 | 失败时 |
| --- | --- | --- | --- |
| 1 | 执行到公共观察保留标准所需的信息 | `MTSufficiency.ObsSufficient` | 任何 α、任何 SD 谓词都不正确（`MTSufficiency.stage1_blocks`） |
| 2 | 公共观察到 SD 载体保留信息（可达像上） | `MTSufficiency.AlphaKeeps` | 该 α 上任何 SD 谓词都不正确（`MTSufficiency.stage2_blocks`） |
| 3 | SD 谓词本身正确（可达像上） | `MTSufficiency.SDMatches` | 换 SD 谓词可能修复 |

`MTSufficiency.SDCorrect` 是「每个可达执行上标准等于 SD 判决」。`MTSufficiency.sd_correct_iff` 与 `MTSufficiency.correct_stages` 把它拆成三个阶段；`MTSufficiency.three_failures` 给出三个例子，每个恰好在一个阶段失败。

## MT46：独立安全标准清单

只陈述各候选所在的层次与它和 SD 的关系，不新增定理。

| 候选 | 所在层次 | 能否独立于 SD 陈述 | 观察需求 | 与 SD 的已知关系 |
| --- | --- | --- | --- | --- |
| DA `DAuth`（`theories/DADefs.v`） | 跳（hop）的读写边界 | 能：只用源认证与唯一性，不引用 SD 谓词 | SD 载体级的跳；从 H1 观察到跳的映射未定义 | SD v1.0 相对它充分，需 `PairCover`（`MTBridge.sd_v10_dauth_adequate`） |
| DA `DToken` | 同上 | 能 | 同上 | 无条件充分（`MTBridge.sd_v10_dtoken_adequate`） |
| `DAExternal` 文献读法 | 跳上的消息区间 | 能，但读法是人工选择 | 区间与重复读取 | 完备方向需要排中律（`MTBridge.sd_v10_readings_complete`） |
| INV（`theories/INVCore.v` 等） | 迁移系统的不变式 | 是一般框架，不是安全标准；具体不变式（如 `CompTrace.Inv`）可作执行完整性要求 | 状态 | 由实例决定 |
| PES `Attr` | 内部执行语义（联合状态） | 写在 PES 状态上，与 SD 状态共享对象 | 内部 | PES-IV-C：`SDSafeSt ⇒ Attr ⇒ GuarE`，只能正向使用 |
| PES `GuarE` | 外部观察（输入输出序列） | 能 | 外部写入与输出 | 不推出 `Attr`，也不推出完整 SD 安全（`PESRel.rel_guar_not_causal` 等） |
| PES `CausalE` | 外部因果计数 | 能 | 输入输出长度 | 与 `GuarE`、`Attr` 互不蕴含（`PESRel.rel_causal_not_guar`、`PESRel.rel_causal_not_attr`） |
| SD `RequestIntegrity`（`theories/SDAudit.v`） | SD 载体 | 不作独立基准：它是候选的一部分 | — | 作为更强性质比较 |
| **`MTHttpCrit.CommitOK`**（本阶段） | 执行（运行历史与终态） | 能：审计确认不含 SD、DA、PES、P3 定义 | 收到的写与提交列表 | 尚未与 SD v1.0 对应（MT-III-B） |

注意事项：
- PES-IV-C 的关系不能逆用：`GuarE` 不推出 `Attr`，外部保证也不等于完整 SD 安全。
- `CommitOK` 与 `CompTrace.Inv` 中的前缀条件是同一类要求（请求边界完整），但两者分别写成，本阶段不证它们的关系。

## MT47：H1 的执行层

| 定义或定理 | 内容 |
| --- | --- |
| `MTHttpCrit.HRun`、`MTHttpCrit.HReachR` | 运行：步的历史（状态、内部与可见事件）与终态；可达运行从初始状态经 `hstepE` |
| `MTHttpCrit.hbeta` | 端口投影：按标签投影事件，丢掉状态与内部事件 |
| `MTHttpCrit.hobs_of` | H1 的单独观察：`map PR` |
| `MTHttpCrit.hbeta_img` | 可达运行的投影像 = 端口轨迹 `AloneTr` |
| `MTHttpCrit.hobs_img` | 可达运行的 H1 观察像 = `ctrace c CAlone` |

`MTHttp.H1` 的定义不变，MT-II 的证明不受影响。

## MT48：独立性

`scripts/mt-indep.py` 新增一条审计：`MTHttpCrit.CommitOK` 与 `MTHttpCrit.CommitObs` 的定义闭包不含 `SD*`、`DA*`、`PES*`、`P3*` 模块的定义，也不含安全定义接口 `MTObservation`、`MTAdequacy`。闭包中有 `PCComp.bev`（端口事件）、`Spec.request`、写的类型。区分如下：

| 关系 | 是否允许 | 例子 |
| --- | --- | --- |
| 共享数学对象 | 允许 | 端口事件类型、请求记录、写 |
| 共享安全定义 | 不允许 | SD 谓词、DA 判据、PES 安全性质 |
| 观察字段中含待证结论 | 不允许 | `BRead` 携带的是提交列表，不是判决 |
| 人工规范选择 | 单独登记 | `Rq`（请求与写的对应关系）是参数，选择哪个 `Rq` 是规范问题 |

源码依赖独立只说明定义不引用 SD，不说明 `CommitOK` 是现实 HTTP 规范的正确表述。

## MT49：独立 HTTP 基准的实例

| 项 | 内容 |
| --- | --- |
| 基准 | `MTHttpCrit.CommitOK Rq mr`：提交列表在 `Rq` 下逐个对应于收到的写的前缀 |
| 模型 | 缓冲式后端 `MTHttpBuf.bufC mr`，任意读取器 |
| 观察充分性 | `MTHttpCrit.buf_commit_sufficient`（端口观察）、`MTHttpCrit.buf_commit_hobs`（H1 观察） |
| 观察层形式 | `MTHttpCrit.CommitObs`：最后一个 `BRead` 携带的列表与全部 `BRecv` |
| 关键不变式 | 可达终态的提交列表等于最后一个 `BRead` 的列表（`MTHttpCrit.buf_got_last`） |
| 公共观察的必要信息 | 收到的写（`BRecv`）、读取时的提交列表（`BRead`）；交付计数与关闭不需要 |
| 可达性条件 | 从 `binit` 出发的运行；不可达状态上不作断言 |
| 非空 | 族级：空运行满足；接受空输入的读取器 `MTHttpCrit.mr0` 有违反运行（`MTHttpCrit.commit_nonvacuous`）。固定模型见 [`mt-v6.md`](mt-v6.md) |
| 反例 | 读内部状态的标准不充分（`MTHttpCrit.hidden_insufficient`） |

## MT50：观察充分性汇总

| 条件 | 结论 | 依据 |
| --- | --- | --- |
| 充要 | 可达执行上标准在观察等价类上为常值 | `MTSufficiency.obs_sufficient_iff` |
| 充分 | 观察精化了一个已充分的观察 | `MTSufficiency.refine_sufficient` |
| 充分（HTTP） | 标准只读收到的写与提交列表，而模型的提交列表由观察中最后一次读取给出 | `MTHttpCrit.buf_commit_sufficient` |
| 必要 | 可达执行中同观察者同判决；反例 `hidden_insufficient`、`reach_matters` | `MTSufficiency.obs_insufficient` |
| 阶段化 | SD 正确 ⇔ 阶段 1 的见证满足阶段 3 | `MTSufficiency.sd_correct_iff` |
| HTTP 化简 | 对 `CommitOK`，SD 正确 ⇔ `SDMatches CommitObs` | `MTHttpCrit.buf_sd_reduces` |

仍需完成的义务：
- MT-III-B：从 H1 观察（或执行）到 SD v1.0 载体的映射 α。
- 在 α 上证明 `SDMatches CommitObs`，或给出阶段 2、3 的失败。
- HAProxy 分阶段模型上的充分性。它有改变状态的内部步，需要单独的不变式（提交列表仍由 `BRead` 携带，预计可行，未证）。
- `Rq` 的规范选择及其与 `CompTrace.Inv` 前缀条件的关系。

## 检查

- `scripts/check-mt.sh`：基础文件新增 `MTSufficiency`，依赖检查通过；全部定理闭合，新增 Σ 定义 `MTHttpEff.h1c_rawrep`；本文引用的 MT 名字存在。
- `scripts/mt-indep.py`：基础文件闭包仍不含候选定义；新增 `MTHttpCrit` 标准的独立性审计。

## 尚未解决的问题

- MT-III-B：H1 执行到 SD 载体的语义对应。
- MT-III-C：在该对应上 SD 的可靠性与完备性。
- MT-IV：`H1E` 上的统一判定。
