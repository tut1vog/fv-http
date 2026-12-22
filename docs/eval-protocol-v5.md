# EVAL 评价协议 v5（EVAL-IV：SD v1.0 与外部判断的一致性）

协议版本 v5，2026-12-22。本文、`evidence/eval/rubric-5.json` 与 `evidence/eval/schema-5.json` 在任何按 v5 写出的评价数据**之前**单独提交并合并，按散列冻结在 `evidence/eval/freeze.json`。v1–v4 保持冻结；`round-2`、`round-2b`、`round-3` 不改动。

**本文只写 v5 新增或改动的部分。** 没有提到的规则沿用 v4、v3、v2、v1。几份协议不一致时以本文为准。

## 0. 问题与约束

研究负责人对 EVAL-III 的交叉评审批准 EVAL-IV（EVAL31–EVAL40），问题是：

> 在外部判断明确、形式对象和观察关系均可核对的条件下，SD v1.0 的判定是否与独立历史事实一致？

评价数据是轮次 `round-4`。约束：

| 约束 | 落实 |
| --- | --- |
| 不修改 Profile 3.0 与 SD v1.0 | 评价对象记录 P3 冻结清单与 SD 冻结候选清单的散列，以及 SD v1.0 指纹（第 1.1 节）；脚本核对它们等于当前文件 |
| 不为完成 SD 评价而放宽 Profile 表达条件 | 「由组件推出」的形式对象只能用 `round-3` 中已达到的组件与组合表示（第 1.3 节），本轮不重新评价表示维度 |
| 不把来源给出的最终结果写入模型后当作 SD 正确性的独立证据 | 按来源报告的读写位置直接写出的对象记为 `encoded`，只进入「定义一致性」，不进入一致率（第 3 节） |
| 不新增定理 | SD 判定只能引用本轮检索清单（第 4 节）中已有的定理；清单由脚本从源码生成并核对 |
| 理论评价与实现研究分离 | 实现模型与桥接实例（`implementations/`）不作为形式对象或判定依据 |

## 1. SD v1.0 的判定对象与观察范围（EVAL32）

### 1.1 定义

SD v1.0 是 `docs/smuggling-core-v1.md` 第 1 节的稳定接口，每一项在 `docs/smuggling-candidates-frozen.txt` 中有散列。本轮用到的是：

| 定义 | 含义 |
| --- | --- |
| `SDTrans.hop`、`SDTrans.Hop` | 一跳：写方报文表 `hw`（编号、锚点、足迹）与读方报文表 `hr`（锚点、足迹） |
| `SDGeneric.Owns` | 读方报文与写方报文锚点相同，且读方足迹包含于写方足迹 |
| `SDGeneric.StructIntegrity`、`SDTrans.HopSI` | 每个读方报文都被某个写方报文拥有 |
| `SDGeneric.Exclusive` | 不同的读方报文锚点不同 |
| `SDAudit.BoundaryViolation` | `¬HopSI H ∨ ¬Exclusive (hr H)` |

评价对象 `object.json` 记录 `smuggling-candidates-frozen.txt` 的散列 `sd_frozen_sha256` 与 `smuggling-core-v1.md` 中的 v1.0 指纹 `sd_fingerprint`。

### 1.2 判定对象与判定值

SD 判定的对象是**一跳** $H$，不是现象，也不是一条链。一个现象的 SD 判定是：在来源说两方判断不一致的那一跳上，给出 $H$，并由已有定理确定下面的值：

| 值 | 条件 |
| --- | --- |
| `VIOLATION` | 已有定理给出 `BoundaryViolation H`；另登记它来自 `¬HopSI` 还是 `¬Exclusive` |
| `SAFE` | 已有定理给出 `¬BoundaryViolation H` |
| `NONE` | 检索清单中没有确定 $H$ 的值的定理 |

`NONE` 不是「SD 判为安全」，也不是「SD 不能表达」，只是本轮在检索范围内没有判定。

### 1.3 对象怎样得到

| `derivation` | 条件 |
| --- | --- |
| `derived` | $H$ 由已有的载体构造（第 1.4 节）作用在**组件的运行**上得到：读方、写方是该现象在 `round-3` 中 `component` 达到的组件项，拓扑是 `composition` 达到的组合项；运行是已有的项，或者判定定理对运行全称量化。`object.components` 列出这些项，脚本核对它们出现在 `round-3` 该现象的组件表示中，且该现象 `component` 与 `composition` 都为 `MET` |
| `encoded` | $H$ 的锚点与足迹（或 HTTP/1.1 的配置 `cs`、`ce`、`me`）由评价者或已有定理直接写出，对应来源报告的读写位置。例如 `SDControls` 的 `p_clte`、`p_cl0` 等配置 |
| `none` | 没有可登记的对象 |

`encoded` 的对象把来源报告的结果（例如「后端更早结束」）写进了 $H$，所以 SD 对它的判定只说明 SD 的定义怎样分类来源描述的读写形状，不是 SD 与历史事实一致的独立证据。

### 1.4 载体构造

只承认仓库中已有的构造：

| 构造 | 对象来源 | 适用范围 |
| --- | --- | --- |
| `SDGenericH1.h1_w`、`SDGenericH1.h1_r` | HTTP/1.1 配置（写方结束位置 `cs`，读方消费结束 `ce`，报文结束 `me`） | 配置是直接写出的数，按第 1.3 节通常为 `encoded` |
| `SDTransChain.h1hop` | 一次 `CompTrace` 执行 | 所在小节以忠实读取器（`faithful_tr`）、`accept_stable` 与 `MsgFaithful` 为前提 |
| `MTSDCarrier.alphaX` | 缓冲后端 `MTHttpBuf.bufC mr` 的一次运行 | 对任意读取器 `mr` 有定义 |
| `DAAbs.alpha` | 事件历史 | 历史是直接写出的数据，按第 1.3 节通常为 `encoded` |
| `DAMux.beta` | 多路复用历史 | 同上 |

### 1.5 SD 的观察范围

SD 只看一跳上的读写报文的锚点与足迹。它不看：字段内容与取值、路由与校验、请求与响应的对应、该跳之后连接的去向、应用层后果、时间。来源涉及多跳时，SD 判定的是来源所说两方判断不一致的那一跳；其他跳上的事实不进入该判定。

## 2. 外部判断与 SD 性质的语义对应（EVAL33）

外部判断的五维按 v2 第 2 节定义，维度之间不推断。每一维与 SD 的对应如下：

| 维 | SD 性质 | 方向 | 依据 |
| --- | --- | --- | --- |
| `boundary` | `¬HopSI H` | 见下 | `DAExternal.core_readings`：在 `WellAnchored` 下，`¬HopSI` 恰是 `Hidden ∨ Overread`；「两方对报文结束位置判断不同」读作 `Hidden ∨ Overread` 是解释（`docs/da-external-v1.md`，外部义务 O2-r 待专家审查） |
| `cardinality` | `¬(HopSI H ∧ Exclusive (hr H))` | 见下，只有一个方向 | SD v1.0 没有关于报文数目的定义；`MTBaseline.sd_count`：在任意一跳上，`HopSI` 与 `Exclusive` 合起来推出读方报文数不多于写方报文数 |
| `association` | 没有 | 无 | 请求与响应的对应在 SD 的观察范围之外（第 1.5 节） |
| `connection` | 没有 | 无 | 同上 |
| `consequence` | 没有 | 无 | 同上 |

**边界维的方向。** `¬HopSI H` 意味着某个读方报文起点不是任何写方报文的起点，或者越出了起点相同的写方报文；在连续的 HTTP/1.1 载体上，这都意味着两方对某条报文的结束位置判断不同。反方向不成立：读方在写方报文中途结束，而剩下的字节没有被读成（另一条报文的一部分），例如连接随即关闭，则 `HopSI` 仍成立（`SDControls` 的负对照 `n_trunc`、`n_close`）。所以：

- 外部 `boundary = yes` 只有在来源同时说明**分歧处的字节在同一跳上被读方读成了报文**（剩余字节成为下一条报文的开头，或读方的报文吞入了后面的字节）时，才对应 `¬HopSI`。EVAL35 对每个 `boundary = yes` 登记 `manifest`：`yes` 须绑定说明这一点的事实，`no` 写明来源只说了结束位置不同，`unclear` 表示无法判断；
- 外部 `boundary = no` 对应 `HopSI H`；
- 比较用 `¬HopSI`，不用 `BoundaryViolation`。两者只差 `¬Exclusive`（`DAExternal.ext_readings`：恰是 `DupRead`，没有来源称其为走私）。判定为 `VIOLATION` 的行登记 `clause`（`hopsi` 或 `exclusive`），只有 `hopsi` 的 `VIOLATION` 与 `boundary = yes` 一致。

**数目维的方向（EVAL36）。** 由 `MTBaseline.sd_count` 的逆否，读方看到的报文**多于**写方写出的报文时，该跳 `BoundaryViolation`（两个子句之一不成立）。反方向不成立：报文数相同也可以违反（`DAExternal.overread_only`：一条写、一条读、读方越界），读方看到的报文**少于**写方时也推不出任何 SD 值。所以：

- 外部 `cardinality = yes` 只有在来源说明**读方（下游）看到的报文多于写方（上游）**时，才对应 `VIOLATION`（任一子句）；
- 外部 `cardinality = no` 与读方较少的 `yes` 都没有对应，记 `X-NO-CORRESPONDENCE`。

EVAL36 审计每个已确定的 `cardinality` 判断：登记 `count_stated`：`yes` 表示绑定的事实确实陈述了两方看到的报文数目，`no` 表示事实陈述的是别的（例如某条请求对一方不可见），`unclear` 表示无法判断，都写明理由。`count_stated` 为 `yes` 且外部为 `yes` 时另登记 `direction`：`more`（下游多于上游）、`fewer`（下游少于上游）或 `unstated`。这一审计不改变基准（基准冻结），只在报告中公布。

**归属、连接、后果维（EVAL37）。** 三维在 SD 的观察范围之外，不进入一致性比较。报告公布三维已确定的现象数，以及 `manifest` 为 `yes` 的现象中外部 `connection` 也为 `yes` 的数目（剩余字节在同一跳上被读出，需要连接继续使用；两维仍分别判断，不互相推断）。

## 3. 可比较性与证据等级（EVAL34）

### 3.1 逐维可比较

对每个现象 $h$ 与 `boundary`、`cardinality` 两维，脚本按下面的次序检查，第一个不满足的条件就是不可比较的原因：

| 条件 | 不满足时的原因 |
| --- | --- |
| K1 外部判断为 `yes` 或 `no` | `X-UNDETERMINED`（不计入可比较率的分母） |
| K2 该维有 SD 对应（第 2 节）：`boundary = yes` 时 `manifest` 为 `yes`；`cardinality` 只有 `yes` 且 `direction` 为 `more` 时有对应 | `X-NO-CORRESPONDENCE`、`X-NOT-MANIFEST` |
| K3 有形式对象且为 `derived` | `X-NO-OBJECT`、`X-ENCODED` |
| K4 SD 判定为 `VIOLATION` 或 `SAFE` | `X-NO-VERDICT` |

满足 K1–K4 的行可比较。可比较的行，`boundary = yes` 与 `VIOLATION`（`clause` 为 `hopsi`）一致，`boundary = no` 与 `SAFE` 一致，`cardinality = yes`（`more`）与 `VIOLATION`（任一子句）一致，其余不一致。

### 3.2 两个指标

每一维同时公布：

- **一致率** Agreement = N_agree / N_comparable；
- **可比较率** Comparability = N_comparable / N_externally_determined（K1 满足的行数）。

N_comparable 为 0 时一致率记「无定义」，不记 0 或 100%。两项之外还公布：外部判断中 `yes` 与 `no` 各多少（只有 `yes` 时，一致率不能检验 SD 是否误报），以及不可比较的原因分布。

### 3.3 证据等级

| 等级 | 条件 | 进入一致率 |
| --- | --- | --- |
| G1 | 可比较；判定定理的前提全部消去，或只剩良构、输入条件 | 是 |
| G2 | 可比较；判定定理有尚未消去的前提，逐条登记在 `verdict.premises` | 是，分层公布 |
| E | 对象为 `encoded`，且 SD 判定为 `VIOLATION` 或 `SAFE` | 否；单列为「定义一致性」，公布与外部判断相合的数目 |

E 级只说明 SD 的定义与来源的描述在用词上相合（它们的一般关系已由 `DAExternal` 证明）。报告不得把 E 级与 G1、G2 合并，也不得称为 SD 的独立验证。

## 4. 检索清单（检索完整性）

`round-4/inventory.json` 是本轮全部可用于 SD 判定的已有定理，由 `scripts/check-eval.py --sd-inventory` 生成：`theories/` 中每条 `Theorem`、`Lemma`、`Corollary`、`Example`、`Fact`，只要陈述中出现 `BoundaryViolation`、`HopSI`、`StructIntegrity`、`Exclusive`、`SDsafe`、`NoBV` 或 `MsgViolation`，就登记名字、文件与陈述散列。检索式写在清单的 `pattern` 中；脚本重新生成并核对清单完整且与源码一致。

评价者给每条登记 `use`：

| `use` | 含义 |
| --- | --- |
| `definitional` | 在任意一跳上关于定义之间的关系，单独不给出任何对象的判定值 |
| `safety` | 对一类运行或配置给出 `SAFE`，前提限定读取器或写方（例如忠实读取器） |
| `instance` | 在固定的一跳、配置或运行上给出判定值 |
| `other` | 其他（例如关于多跳、语义层或候选定义的比较） |

`instance` 与 `safety` 的条目另登记 `object`（`derived` 或 `encoded`，含义同第 1.3 节）与 `phenomena`（它的对象对应的现象，可为空表）。

`verdict.proof` 是一串已有定理，合起来给出判定值：每一条都存在于源码中，且至少一条在清单中（给出 SD 性质的那一步）。例如 `SDControls` 的配置，判定由 `ctl_*`（计算出 `classify` 的值）、`classify_sound`（`classify` 与定义一致）与 `SDConsolidate.h1_msg_boundary`（`MsgViolation` 与 `BoundaryViolation` 等价）合起来给出。判定为 `NONE` 的行写明检索结果，报告的措辞是「本轮检索范围内没有找到符合条件的判定」，不写「SD 不能判定」。

## 5. 对照（EVAL38）

对照（`control: true`）与主分母现象用同样的行登记，另写 `basis`：来源为什么把它作为对照，以及与它对应的 SD 对象（若有）的依据。对照不进入主分母，单独公布可比较率与一致率。

## 6. 轮次 `round-4`

| 文件 | Schema | 内容 |
| --- | --- | --- |
| `object.json` | `eval-sd-object/1` | 协议版本 5；基准版本与合并提交；基线；P3 冻结清单散列；SD 冻结候选清单散列与 v1.0 指纹；所依据的 `round-3` 及其合并提交 |
| `inventory.json` | `eval-sd-inventory/1` | 第 4 节 |
| `sd.json` | `eval-sd/1` | 每个现象与对照一行：`object`、`verdict`、`boundary`（EVAL35 审计）、`cardinality`（EVAL36 审计），对照另有 `basis` |

可比较性、一致与否、原因与等级都由脚本推出，不登记。脚本另核对：

- 每个范围内的现象与对照恰有一行；
- `derived` 的对象满足第 1.3 节；`encoded` 与 `derived` 的对象写明 `carrier`（第 1.4 节的构造之一）与 `instance`（源码中存在的项，或判定定理对其量化的说明）；
- `VIOLATION` 写明 `clause`；`VIOLATION` 与 `SAFE` 的 `verdict.proof` 满足第 4 节；
- `boundary.manifest` 当且仅当外部 `boundary` 为 `yes` 时登记，为 `yes` 时绑定的事实属于该现象；`cardinality.count_stated` 当且仅当外部 `cardinality` 已确定时登记，`direction` 当且仅当 `count_stated` 与外部判断都为 `yes` 时登记；
- 报告 `docs/eval-v4.md` 的汇总块与数据一致，正文的数字标记与数据一致（v4 的 EVAL-F12 规则）。

## 7. 统计（EVAL39）

报告分维度公布：外部已确定数（`yes`、`no` 分开）、可比较数、一致数、一致率与可比较率；不可比较原因的分布；G1、G2 分层；E 级的定义一致性；对照单列；归属、连接、后果三维已确定的现象数；检索清单按 `use` 的分布。全部指标按来源家族、先验接触、证据可靠性与来源侧充分性分层（v3 第 5 节）。

## 8. 冻结与独立性

冻结同 v4 第 7 节：`round-4` 是新的轮次，登记协议版本 5 与合并提交，冻结后的更正形成新的轮次。独立性同 v4 第 8 节：EVAL-IV 由执行 EVAL-I 至 EVAL-III 的同一个 Agent 完成，报告不得称为独立验证。
