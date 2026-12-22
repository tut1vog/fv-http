# JD-II-A：Profile v3 的安全信息充分性（JD11–JD20）

2026-12-22。第二阶段 JD-II 的前半部分。问题只有一个：**在冻结的研究域 D1 中，Profile v3 提供的抽象信息是否足以支持 Q-CROSS 与 Q-END 的判断？**

只用已有的形式定义与合成模型，不对任何历史现象评分。没有修改 Profile v3、SD 1.0 与 MT 的冻结定义，也没有改动 EVAL 的数据与评分。新增三个 Rocq 文件 `JDDomain.v`、`JDCarrier.v`、`JDProfile.v` 与系统层的 `JDSystem.v`，都不含公理。新增定理只做一件事：把 MT 已经建立的一般结果实例化到 Profile v3 的具体观察接口上；一般结果本身没有重新证明。

每条结论标明性质：**[证明]** 由 Rocq 定理给出；**[观察]** 由本轮实际运行的脚本得到；**[假设]** 尚未检验；**[决策]** 是方法上的选择。登记在 [`evidence/jd/round-2/sufficiency.json`](../evidence/jd/round-2/sufficiency.json)，`scripts/check-jd.py` 核对其中每个引用。

## 0. 结论

**Profile v3 的观察足够与否，取决于用哪个接口，而且在每个接口上，两个目标的结论都相同。** 问题出在读方的报文终点，不在两个目标的差别上。

- 读方单独的连接观察不够（IF-1）：同样的字节可以写成一条或两条报文。[证明]
- 写方的分段加读方的连接观察（IF-2），在「读方的报文终点就是它的消费终点」（`Exact`）时充分，而且有封闭的布尔判定函数；去掉这个条件就不充分：一次关闭连接的接受可以丢弃剩余字节，结果里没有报文在哪里结束。[证明]
- 只看请求与关闭标志、不看剩余字节的增量观察（IF-3），即使满足 `Exact` 也不充分。[证明]
- 部件的有序观察（IF-4）在读方不固定时不充分；这是 MT53 的结论在 D1 上的实例。读方固定时，轨迹确定整条执行，对任何性质都充分（IF-5）。[证明]
- SD 1.0 的判定**等价于** ¬Q-CROSS（`JDCarrier.cross_sd`），但**不决定** Q-END：两条都安全的执行，一条结束位置不同、一条相同（`JDCarrier.sd_verdict_not_end`）。SD 1.0 的载体足以表达 Q-END（`JDCarrier.end_hop`）。所以 Q-END 上的缺口在 SD 的谓词，不在 Profile 的观察，也不在 SD 的载体。[证明]

**JD20 矩阵**（对象：IF-2，已审查的接口中不把读方写进观察而保留边界最多的一个）：

| 目标 | 观察充分性 | 存在正确谓词 | 现有 SD 符合性 | 有效可计算性 | 系统级提升 |
| --- | --- | --- | --- | --- | --- |
| Q-CROSS | CONDITIONAL | CONDITIONAL | PROVED | CONDITIONAL | CONDITIONAL |
| Q-END | CONDITIONAL | CONDITIONAL | **REFUTED** | CONDITIONAL | CONDITIONAL |

前四列的条件都是 `Exact`（RO-01）；系统级一列另需「违反目标的抽象观察都有真实执行对应」（RO-05）。每格的依据见第 10 节。

**下一步（按研究负责人的判据，第 11 节）**：Q-END 是「观察充分但谓词不符」，转交 JD-III 审查 SD；IF-1、IF-3、IF-4 是「接口严格丢失信息」，需要审查这些接口的设计限制；系统级提升是「执行级充分而系统级未定」，作为第二阶段的核心问题优先研究。[决策] **以上没有一项证明 Profile v3 必须被替换**：不充分的结论都落在具体接口与具体条件上，Profile v3 的连接观察在 `Exact` 下已经足够。[证明与决策]

这个结论的范围要说清楚。它回答的是研究负责人在 EVAL-V 评审中区分的第二个命题（T₀ =（Profile v3，SD 1.0）在数学上是否不可能达到充分解释能力）的一小部分：在 D1、对两个目标，观察本身没有不可弥补的信息损失。它**不**说明 T₀ 已经展示出历史解释能力（EVAL-V 的结论是没有），也不说明 T₀ 应当继续作为唯一方向（研究负责人已决定不再如此）。本轮的判据、接口清单与矩阵不依赖 Profile v3 的类型：换一个候选 Tᵢ，只要给出它的观察到 D1 执行的映射，同一套实例化义务（第 6 节）就适用，可以作为候选比较的候选适配层。[决策]

## 1. 研究域 D1（JD11）

研究负责人确定的研究域（[`phase-2.md`](phase-2.md) 第 6 节）：HTTP/1.1 连接上，写出方与读取方对有限报文序列的边界解释。下面把它分成三层，互不混用。[决策]

| 层 | 对象 | 定义 |
| --- | --- | --- |
| 合法执行 | 一条连接上写方写出的报文、读方读取的报文，作为字节流中的位置 | `JDDomain.exec`、`JDDomain.Legal` |
| 抽象执行 | Profile v3 的观察：连接观察、有序观察、增量观察；SD 1.0 的载体 | `P3Core.Obs`、`P3Ord.OObs`、`P3Inc.VObs`、`MTSDCarrier.alphaX` |
| 有限评价材料 | 演练用的合成案例与执行；将来 EVAL 交付的编码案例 | `scripts/jd_eval.py`、`evidence/jd/round-1/rehearsal/suite.json` |

`Legal` 的内容：写方的报文首尾相接、各不为空；读方的每条报文有起点、报文终点与消费终点，下一条从上一条的消费终点开始；读方不读没有写出的字节。读方可以少读、读一部分、一条也不读，可以在报文终点之后多消费（例如关闭时丢弃）。[证明：只是定义]

D1 包括的五项与 `Legal` 的对应：

| D1 包括 | 在 `Legal` 中 |
| --- | --- |
| 单跳连接上的报文读写 | 一个写方、一个读方 |
| 多条连续报文 | 两方的报文列表 |
| 提前终止与连接关闭 | 读方的列表可以在任何位置结束；消费终点可以超过报文终点 |
| 已有模型支持的分帧转换 | 转换后写出的各段即写方区间；逐个模型的登记是 RO-07，本轮没有做 |
| 合法执行与抽象观察的对应 | `JDProfile.conn_exec`、`JDCarrier.run_exec` 与第 3 节的映射定理 |

D1 不包括的四项（缓存、路由与业务后果；多跳端到端性质；HTTP/2、HTTP/3 的完整语义；实现的内存、并发与调度）在 `Legal` 中都没有对应对象。这些限制是在看 Profile v3 的能力之前确定的。[决策]

## 2. Profile v3 的观察接口（JD12）

冻结的 Profile v3（[`profile-v3-coverage.md`](profile-v3-coverage.md)）中，与 D1 有关的观察接口：

| 编号 | 接口 | 输入 | 输出 | 适用前提 | 已有定理 |
| --- | --- | --- | --- | --- | --- |
| IF-1 | 读方的连接观察 `P3Core.Obs`（`P3Embed.hcont`） | 连接上的全部字节 | 每次读取的结果；接受时含请求、剩余字节与关闭标志 | 读方只消费输入的前缀（`P3Inc.ISuffix`） | `P3Embed.of_parser_obs`、`P3Inc.ISuffix` |
| IF-2 | 写方的分段与 IF-1 | 写方依次写出的各段 | 同 IF-1 | 同 IF-1 | `JDProfile.conn_legal` |
| IF-3 | 写方的分段与增量观察 `P3Inc.VObs` | 同 IF-2 | 请求与关闭标志（`P3Inc.vw`），没有剩余字节 | 同 IF-1 | `P3Inc.wait_only` |
| IF-4 | 部件的有序观察 `P3Ord.OObs`（`P3PC.lsp`） | 端口事件中的输入 | 端口事件中的输出 | 事件按输入输出分类 | `P3PC.oobs_fintrace` |
| IF-5 | IF-4 加上读方本身 | 同 IF-4 | 同 IF-4 | 读方已知 | `JDCarrier.trace_run` |
| IF-6 | IF-4，限于忠实的读方 | 同 IF-4 | 同 IF-4 | 忠实、稳定、报文终点忠实 | `MTSDCarrier.contract_sdsafe` |
| IF-7 | 双向连接的 Profile `P3Chain.JProfW` | 节点与连接事件 | 交付、转发、停止、关闭 | — | `P3Chain.jprof_witness` |
| IF-8 | 响应读取 `P3Resp` | 上下文、字节、连接结束 | 响应与消费的字节数 | — | `P3Resp.p3_resp_baseline` |
| IF-9 | 组合 `P3Compose.seq`、`P3ADec.ADecomp` | 第一个部件的输入 | 第二个部件的输出 | — | `P3Compose.hide_loses` |

IF-7 至 IF-9 本轮没有实例化，各登记一项剩余义务（RO-02 至 RO-04）。IF-9 按设计隐藏中间连接，而中间连接正是 D1 的研究对象；要评价一跳，须在组合之前取两个部件的观察，也就是 IF-2。[决策]

## 3. 从执行到观察（JD13）

**IF-2 的映射**（`JDProfile.conn_exec`）：写方的各段给出写方区间；每次接受的剩余字节给出消费终点（连接上的字节数减去剩余字节数）；读方的报文终点另由一个列表给出，因为没有一个结果包含它。

- 这个映射在 D1 中有定义：读方只消费前缀并且每次至少消费一个字节，写方各段不为空，报文终点取消费终点时，结果是合法执行（`JDProfile.conn_legal`）；对参考读方 `iota1 b` 成立（`JDProfile.spec_legal`）。[证明]
- **保留**：写方的全部边界，读方的全部消费终点，读取次数，关闭标志。
- **丢失**：读方的报文终点与消费终点不同时，前者不在观察中。这正是 RO-01。

**IF-4 的映射**（`JDCarrier.run_exec`）：带缓冲后端的一次运行，用 `MTSDCarrier` 已经记录的写入、消费终点与报文终点读成 D1 的执行；它与 SD 1.0 的载体 `alphaX` 相同，只差写方事件的名字（`JDCarrier.run_exec_alphaX`）。[证明]

- **保留**：写入的字节（`MTSDCarrier.writes_obs`）、交付的请求、关闭与次序。
- **丢失**：读方的边界。MT53 已证明（`MTSDCarrier.reader_hidden`），本轮把它读成两个目标（第 7、8 节）。

## 4. Q-CROSS（JD14）

三样东西分开登记：

| | 对象 | 依据 |
| --- | --- | --- |
| 数学定义 | 读方某条报文，不是任何一条写方报文的开头或全部 | `JDDomain.QCross` |
| 评价程序 | 布尔函数，与定义等价 | `JDDomain.qcrossb`、`qcrossb_spec` |
| 与 SD 1.0 的对应 | 在 D1 的执行上，SD 1.0 判安全（`HopSI` 与 `Exclusive`）当且仅当不违反 Q-CROSS | `JDCarrier.cross_sd`、`cross_si` |

`Exclusive` 在 D1 上自动成立（读方报文的起点各不相同），所以 SD 1.0 的判定在 D1 上就是 `HopSI`。[证明] 演练用的 `scripts/jd_eval.py` 的 Q-CROSS 标签按同一定义计算；两者一致是核对过的（`scripts/test_jd_eval.py`），不是定理。[观察]

## 5. Q-END（JD15）

| | 对象 | 依据 |
| --- | --- | --- |
| 数学定义 | 读方某条报文与某条写方报文起点相同、终点不同 | `JDDomain.QEnd` |
| 评价程序 | 布尔函数，与定义等价 | `JDDomain.qendb`、`qendb_spec` |
| 与 SD 1.0 载体的对应 | 同一锚点上，读写两方的足迹不同 | `JDCarrier.EndDiffers`、`end_hop` |

三种边界情况的语义（[决策]，结论是 [证明]）：

- **空序列**：读方一条也没读，两个目标都不违反（`JDDomain.none_read`）。
- **提前终止**：读方读了一条报文的前一部分就停下（例如读了四个字节就回应并关闭），违反 Q-END，不违反 Q-CROSS（`JDDomain.early_close`）。
- **部分读取**：「读到哪里」与「读方认为报文在哪里结束」是两回事。记录只有前者，同一份记录可以来自两种情形（`JDDomain.declared_hidden`）。Q-END 按记录计算，所以两种情形都算违反。这是否是 Q-END 的本意，需要研究负责人确定（RO-06）。Q-END 的违反不等于请求走私：它衡量的是边界信息有没有保留，提前终止的良性回应也算在内。

两个目标的关系：消费终点都在报文终点上（最后一条除外，`JDDomain.GapLast`）时，Q-CROSS 蕴含 Q-END，并且 Q-END 恰好是 Q-CROSS 或者「最后一条报文读到写方报文中间」（`JDDomain.cross_end`、`end_split`）；一般情况下不蕴含：中间有字节被跳过时，可以违反 Q-CROSS 而不违反 Q-END（`JDDomain.cross_not_end`）。[证明] 所以两个目标确实要分开评价，与研究负责人的决定一致。

## 6. 充分性判据（JD16）

**定义.** 观察 α 对目标 Q 在 D1 上充分：

  Sufficient_{D1}(α, Q) ⇔ ∀x, y ∈ D1, α(x) = α(y) ⇒ (Q(x) ⇔ Q(y))

这就是 MT 的 `MTSufficiency.ObsSufficient`，等价于存在 Q_O 使 Q = Q_O ∘ α（`MTSufficiency.obs_sufficient_iff`）。不充分时，任何 SD 谓词都不可能忠实（`MTSemAdequacy.not_suff_no_faithful`）。[证明，MT 已有，没有重证]

「存在 f」与「存在可计算的 f」分开：前者是上面的充分性；后者要求给出一个函数。本轮对 IF-2 给出的是封闭的布尔函数（`JDProfile.split_decider`），所以在 `Exact` 下两者都成立。[证明]

**实例化义务.** 要把 MT 的结果用到一个具体接口上，须逐项给出：

1. 执行的集合：D1 中哪些执行能由这个接口观察到（IF-2：`JDProfile.CReach`）。
2. 映射：从接口的对象读出 D1 的执行（`JDProfile.conn_exec`），并证明结果合法（`JDProfile.conn_legal`）。
3. 观察函数：接口实际输出什么（`JDProfile.obs_pair`、`obs_reader`、`obs_view`）。
4. 不充分时：一对合法执行、观察相同、目标不同（`MTSufficiency.obs_insufficient`）。
5. 充分时：一个只读观察的判定函数，或者对观察相等的执行证明目标相同。

## 7. Q-CROSS 的现有充分性证明（JD17）

| 结果 | 在 D1 上的状态 | 依据 |
| --- | --- | --- |
| MT53：端口轨迹不决定 `HopSI`（两个读方） | **已证明**，实例化到 Q-CROSS | `MTSDCarrier.no_obs_decider` → `JDCarrier.trace_insufficient` |
| MT54：忠实的读方上，载体是端口轨迹的函数 | **条件成立**：条件是读方忠实；此时 Q-CROSS 恒不违反，充分性是平凡的 | `MTSDCarrier.carrier_factor` → `JDCarrier.faithful_free` |
| 读方固定时轨迹确定执行 | **已证明**（本轮） | `JDCarrier.trace_run`、`reader_trace_sufficient` |
| Profile v3 的连接观察 | **条件成立**：`Exact`；去掉条件**不成立** | `JDProfile.split_sufficient`、`split_insufficient` |
| 读方单独的观察；不含剩余字节的观察 | **不成立** | `JDProfile.reader_insufficient`、`view_insufficient` |
| 双向连接、响应读取、组合 | **尚未证明** | RO-02 至 RO-04 |

## 8. Q-END 的现有充分性证明（JD18）

观察能力的结论与第 7 节**逐项相同**（同一组定理的第二个合取项）。区别在 SD：

- **观察能力**：IF-2 在 `Exact` 下充分，Q-END 有正确的判定函数。[证明]
- **SD 1.0 的载体**：在 D1 的执行上与 Q-END 等价（`JDCarrier.end_hop`），载体没有丢失信息。[证明]
- **SD 1.0 的谓词**：`SDsafe` 不决定 Q-END（`JDCarrier.sd_verdict_not_end`）。SD 1.0 本来就不是为 Q-END 设计的；这里登记的是事实，不是缺陷判断。[证明]

所以 Q-END 上的不符属于研究负责人判据中的「观察充分但谓词不符」。[决策]

## 9. 执行级与系统级（JD19）

现象主张是「能够发生」，判断单位是系统（`jd-v1.md` 第 5 节）。从执行级提升到系统级：

- **恰好的像**：观察充分时，「存在一条违反的执行」等价于「存在一个违反的抽象观察」，抽象观察取真实执行的像（`JDSystem.can_lift`）。[证明]
- **过度近似**：精化只给出包含关系。抽象系统没有违反，真实系统就没有（`JDSystem.over_safe`）；反过来不成立（`JDSystem.over_spurious`）；成立的充要条件是违反的抽象观察都有真实执行对应（`JDSystem.over_right_iff`、`bad_real`）。[证明]
- **可判定性**：单元由有限列表给出时，判定可计算（`JDSystem.can_listed`）；由枚举给出时，判定任一目标都蕴含 LPO（`JDSystem.can_lpo`），虽然每条执行都可判定。[证明] MT 的 `MTRelDec.pointwise_not_universal` 与 `MTFinite.image_listing_lpo` 是一般形式，这里是在 D1 上的实例。

所以系统级一列是 CONDITIONAL：执行级的条件之外，还要对具体的抽象系统证明它的违反不是虚假的（RO-05）。这就是升为核心问题的 OQ-08。

## 10. Profile v3 充分性矩阵（JD20）

**Q-CROSS**

| 列 | 值 | 依据 | 剩余义务 |
| --- | --- | --- | --- |
| 观察充分性 | CONDITIONAL（`Exact`） | `JDProfile.split_sufficient`、`split_insufficient` | RO-01 |
| 存在正确谓词 | CONDITIONAL（同上） | `MTSufficiency.obs_sufficient_iff` | RO-01 |
| 现有 SD 符合性 | PROVED | `JDCarrier.cross_sd` | — |
| 有效可计算性 | CONDITIONAL（`Exact`，观察完整给出） | `JDProfile.split_decider` | RO-01 |
| 系统级提升 | CONDITIONAL | `JDSystem.can_lift`、`over_right_iff`、`over_spurious`、`can_lpo` | RO-05 |

**Q-END**

| 列 | 值 | 依据 | 剩余义务 |
| --- | --- | --- | --- |
| 观察充分性 | CONDITIONAL（`Exact`） | 同上 | RO-01 |
| 存在正确谓词 | CONDITIONAL（同上） | 同上 | RO-01 |
| 现有 SD 符合性 | REFUTED | `JDCarrier.sd_verdict_not_end`；载体本身足够：`JDCarrier.end_hop` | 转 JD-III |
| 有效可计算性 | CONDITIONAL | `JDProfile.split_decider` | RO-01 |
| 系统级提升 | CONDITIONAL | 同上 | RO-05 |

「现有 SD 符合性」一列看的是 SD 1.0 的判定在 D1 上是否与目标一致，前提是 SD 的载体取自同一条执行；它不依赖 IF-2 的条件。其余接口的结论只登记在接口表中（`sufficiency.json` 的 `interfaces`），不进入矩阵：IF-1、IF-3、IF-4 为 REFUTED，IF-5、IF-6 为 PROVED（前者把读方写进观察，后者是安全性结论），IF-7 至 IF-9 为 OPEN。

**剩余义务**

| 编号 | 内容 | 用于 |
| --- | --- | --- |
| RO-01 | 给 D1 中各读方登记报文终点的来源，并证明满足 `Exact`，或另行给出终点 | 去掉 IF-2 的条件 |
| RO-02 | 双向连接的 Profile：给出合并的一对合法执行，或证明充分 | IF-7 |
| RO-03 | 响应方向的读取映射到 D1 | IF-8 |
| RO-04 | 组合后的观察：隐藏连接之后两个目标何时仍可判定 | IF-9 |
| RO-05 | 对具体的抽象系统，证明违反目标的抽象观察都有真实执行对应，或给出反例 | 系统级一列 |
| RO-06 | Q-END 是否收窄到「读方认为报文在此结束」 | Q-END 的解释，不影响矩阵 |
| RO-07 | 已有分帧转换模型逐个登记为 D1 的写方 | D1 中分帧转换的实例 |

## 11. 是否进入 JD-II-B

按研究负责人给出的判据逐项对照：

| 情形 | 本轮是否出现 | 建议 |
| --- | --- | --- |
| 观察充分，但实例不足 | 部分：`Exact` 要逐个读方落实，分帧转换还没登记 | RO-01、RO-07，审查实例化能力 |
| 观察充分，但谓词不符 | **是**：Q-END 与 SD 1.0 | 转交 JD-III 审查 SD |
| 某观察接口严格信息损失 | **是**：IF-1、IF-3、IF-4 | 审查这些接口的设计限制：它们本来不承担读方边界 |
| 执行级充分，系统级有问题 | **未定**：执行级已证，系统级要 RO-05 | 优先研究系统语义与过度近似（OQ-08） |
| 缺决定性证据 | IF-7 至 IF-9 | RO-02 至 RO-04 是最小的剩余义务 |

建议进入 JD-II-B，顺序是：RO-05（系统级），RO-01（报文终点的来源），然后 RO-02 至 RO-04。Q-END 的谓词问题同时交给 JD-III。[决策，待研究负责人确认]

**没有依据认定 Profile v3 必须被替换。** 不充分的三个接口，都能由同一个 Profile 中保留更多信息的接口（IF-2）补上；IF-2 唯一的条件是读方报文终点的来源，这是实例化义务，不是结构限制。这与「T₀ 不再作为唯一研究方向」不矛盾：后者是资源分配决策，不需要以 T₀ 不可能达到为前提。本轮对应研究负责人列出的七项性质中的忠实性（Faithfulness：观察保留了目标所需的事实）与可推导性的一部分（存在正确且可计算的谓词）；表示、组合、独立性、非空性与普遍性不在本轮范围内。[决策]

### 与 IV 的观察边界对照

IV 线程在 nginx 的 Host 处理上登记了同类现象（[`iv-v5.md`](iv-v5.md) IV47）：有效服务器名对 nginx 可以由 target 与头部算出（`IVNgxHost.line_host_wins`、`header_host_else`），但两个实现取名不同，只有一起比较才看得出；虚拟服务器的选择没有表达；转发后的 Host 是常量。研究负责人据此指出：**某个观察能在单一实现中恢复，不足以证明它可以从通用 Profile 中省略。**

本轮的 IF-4 与 IF-5 是这个原则在 D1 上的形式实例。对每一个固定的读方，端口轨迹确定整条执行，所以两个目标都是轨迹的函数（`JDCarrier.reader_trace_sufficient`）；但这个函数随读方而变，不存在一个对所有读方都正确的函数（`JDCarrier.trace_insufficient`）。也就是：

  ∀ 读方 r，∃ f_r，Q = f_r ∘ α  　推不出　　∃ f，∀ 读方 r，Q = f ∘ α

所以 IF-5 的 PROVED 不能当作 Profile 观察充分的证据；矩阵只用不依赖读方的 IF-2。[证明与决策] 有效服务器名等三项不在 D1 中（D1 只含边界解释），登记在这里，作为候选比较时「忠实性」一项的材料，不进入本轮矩阵。[决策]

## 12. 六项数字

本轮没有对候选评分，所以第二阶段要求同时公布的六项数字（已定案比例、表示覆盖率、强解释覆盖率、错误判定率、未判定比例、观察合并情况）在这里都不适用。只有「观察合并情况」有形式结论：IF-1、IF-3、IF-4 上各有一对合并的执行，是对整个 D1 的证明，不是样本观察。

## 13. 局限

- D1 只是一条连接上的位置。分帧转换只作为写方的分段出现，逐个模型的登记没有做（RO-07）。
- 合并的见证是最小的合成读方（每次读一个字节、读一段就关闭），足以否定充分性，但不说明真实实现会这样分段。
- IF-4 的见证沿用 MT53 的两个读方，其中一个不忠实；它说明的是观察能力，不是实际出现的读方。
- 本轮没有外部审阅。

## 14. 检查

- `theories/JDDomain.v`、`JDCarrier.v`、`JDProfile.v`、`JDSystem.v`：不含 `Admitted` 与公理（`scripts/check-axioms.py`）。
- `python3 scripts/check-jd.py`：JD-I 的登记，以及本轮的接口与矩阵：每格取五个值之一，每个引用的定理存在，OPEN 都指向剩余义务，每项义务与接口都出现在本文中。
- `python3 scripts/test_jd_eval.py`：评价程序的测试。
