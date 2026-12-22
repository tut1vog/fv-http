# EVAL-IV 报告：SD v1.0 与外部判断的一致性（EVAL31–EVAL40）

协议 v5（[`eval-protocol-v5.md`](eval-protocol-v5.md)），评价轮次 `evidence/eval/round-4/`。本轮回答研究负责人提出的问题：

> 在外部判断明确、形式对象和观察关系均可核对的条件下，SD v1.0 的判定是否与独立历史事实一致？

正文中带标记的数字由 `scripts/check-eval.py` 与数据核对（标记是 HTML 注释，渲染后不可见）。

## 结论概要

- **本轮回答不了「是否一致」。** 边界维外部已确定 <!-- n:boundary.det -->20<!-- /n --> 个现象，可比较 <!-- n:boundary.comparable -->0<!-- /n --> 个；数目维外部已确定 <!-- n:cardinality.det -->12<!-- /n --> 个，可比较 <!-- n:cardinality.comparable -->0<!-- /n --> 个。两维的可比较率都是 0，一致率无定义。这不是「SD 与历史事实不一致」，也不是「SD 一致率为 0」，而是在协议 v5 的条件下，没有一个现象同时具备外部判断、由组件推出的形式对象与已有定理给出的判定值。
- **缺口集中在形式对象与判定值上，不在外部判断上。** 边界维的 20 个外部判断中，<!-- n:manifest.yes -->15<!-- /n --> 个说明了分歧处的字节被读方读成报文（可以与 `¬HopSI` 对应）。这 15 个中，<!-- n:boundary.X-NO-OBJECT -->7<!-- /n --> 个没有任何形式对象，<!-- n:boundary.X-ENCODED -->6<!-- /n --> 个只有按来源描述写出的对象，<!-- n:boundary.X-NO-VERDICT -->2<!-- /n --> 个（PH-05、PH-18）能由 round-3 的组件构造对象，但检索清单中没有给出其判定值的定理。
- **定义一致性（E 级）全部相合，但不是独立证据。** <!-- n:boundary.E -->9<!-- /n --> 个现象的对象是 `SDControls` 中按公开类别写出的配置，SD 对它们的判定全部是 `VIOLATION`（`¬HopSI`），与外部的 `boundary = yes` 相合（<!-- n:boundary.E_consistent -->9<!-- /n -->/9）。数目维另有 PH-23（`p_split`，下游多出一个请求）相合（<!-- n:cardinality.E_consistent -->1<!-- /n -->/<!-- n:cardinality.E -->1<!-- /n -->）。这些配置把来源报告的读写位置写进了对象，相合只说明 SD 的定义按设计分类这些形状（一般关系已由 `DAExternal` 证明），不进入一致率。
- **外部判断本身不能检验误报。** 边界维的 20 个判断全是 `yes`（`no` 为 <!-- n:boundary.no -->0<!-- /n -->），四个对照的边界维与数目维都未确定。即使全部可比较，也只能检验 SD 会不会漏报，不能检验它会不会把正常行为判为违反。
- **语义对应只有一个方向（EVAL33）。** `¬HopSI` 推出两方对某条报文的结束位置判断不同，反方向不成立：读方中途结束而剩余字节没有被读出时 `HopSI` 仍成立。负对照 `SDControls.n_close` 正是这种形状（`Desync` 位为真，`MsgViolation` 位为假）。数目维同样只有一个方向：由 `MTBaseline.sd_count`，下游看到的报文多于上游时该跳违反，数目相同或下游较少都推不出 SD 的值。

## 1. 判定对象与观察范围（EVAL32）

SD v1.0 的判定对象是一跳 $H$（写方报文与读方报文的锚点、足迹），判定值来自已有定理：`VIOLATION`（`BoundaryViolation H`）、`SAFE`（`¬BoundaryViolation H`）或 `NONE`（本轮检索范围内没有）。SD 不看字段内容、路由、请求与响应的对应、该跳之后的连接、应用层后果与时间（协议 v5 第 1.5 节）。评价对象 `object.json` 记录 P3 冻结清单、SD 冻结候选清单的散列与 SD v1.0 指纹，脚本核对它们与当前文件相同：本轮没有改动 Profile 3.0 与 SD v1.0。

46 个主分母现象的对象：

| 对象来源 | 数目 | 现象 |
| --- | --- | --- |
| `derived`（由 round-3 组件推出） | <!-- n:object.derived -->2<!-- /n --> | PH-05、PH-18：后端是 `PSH1.xspec_mr`（偏差 `cl0_all` 与 `cl0_paths early_x`），一跳取 `MTSDCarrier.alphaX` 作用在缓冲后端 `MTHttpBuf.bufC` 的可达运行上 |
| `encoded`（按来源描述写出） | <!-- n:object.encoded -->9<!-- /n --> | `SDControls.p_clte`：PH-01、PH-02、PH-19；`p_cl0`：PH-08、PH-21、PH-32、PH-33；`p_0cl`：PH-06；`p_split`：PH-23 |
| `none` | <!-- n:object.none -->35<!-- /n --> | 其余现象 |

`encoded` 的归属只按 `SDControls` 文件中为每个配置注明的公开类别（CL.TE、TE.CL、H2.CL；CL.0、H2.0、客户端侧与暂停型 desync；0.CL 与 Expect 型；H2.X 请求拆分）。PH-09（HTTP/1.1 上的请求拆分）与 `p_split` 形状相同，但文件只注明 H2.X，本轮没有归入。

`derived` 只用到 round-3 中 `component` 与 `composition` 都达到的现象（协议 v5 第 1.3 节）。round-3 的三个可表示现象中，PH-36 是单组件，没有写方，不构成一跳。其他组件达到的现象（PH-06、PH-19、PH-21、PH-29、PH-43）组合没有达到，不能构造 `derived` 对象；本轮不重新评价表示。

## 2. 语义对应（EVAL33）

| 维 | SD 性质 | 何时对应 | 依据 |
| --- | --- | --- | --- |
| 边界 | `¬HopSI` | `yes` 且来源说明分歧处字节被读方读成报文（`manifest`）；`no` 对应 `HopSI` | `DAExternal.core_readings`；「结束位置不同」读作 `Hidden ∨ Overread` 是解释（O2-r 待审查） |
| 数目 | `¬(HopSI ∧ Exclusive)` | 只有 `yes` 且下游看到的报文多于上游（`direction = more`） | `MTBaseline.sd_count` 的逆否；数目相同也可以违反（`DAExternal.overread_only`） |
| 归属、连接、后果 | 没有 | 不比较 | 在 SD 的观察范围之外 |

边界维比较用 `¬HopSI`，不用 `BoundaryViolation`：两者只差 `¬Exclusive`，没有来源称其为走私（`DAExternal.ext_readings`）。本轮 9 个判定都来自良构的 HTTP/1.1 配置，`Exclusive` 由 `SDConsolidate.h1_exclusive` 给出，所以都是 `¬HopSI`。

## 3. 可比较性与证据等级（EVAL34）

协议 v5 第 3 节：K1 外部已确定，K2 有对应，K3 对象为 `derived`，K4 有判定值；第一个不满足的条件就是原因。可比较的行分 G1（判定定理前提全部消去）与 G2（有未消去的前提），都进入一致率；`encoded` 对象的判定只算 E 级定义一致性。本轮没有 G1 或 G2 的行。

## 4. 边界维的外部判断（EVAL35）

20 个 `boundary = yes` 逐个审计 `manifest`：

| `manifest` | 数目 | 现象 |
| --- | --- | --- |
| `yes` | <!-- n:manifest.yes -->15<!-- /n --> | PH-01、03、04、05、06、07、08、09、18、19、22、23、33、39、40 |
| `no` | <!-- n:manifest.no -->3<!-- /n --> | PH-02（只说失去同步）、PH-20（只说后端提前结束内容）、PH-21（只说忽略 CL） |
| `unclear` | <!-- n:manifest.unclear -->2<!-- /n --> | PH-32（内容留在连接上，没有说被读成请求）、PH-41（超读是作者的推测） |

`manifest` 为 `yes` 的 15 个中，有 <!-- n:manifest.connection -->8<!-- /n --> 个外部连接维也为 `yes`。两维分别判断：剩余字节在同一跳上被读出需要连接继续使用，但连接继续使用推不出字节被读成报文。

PH-39、PH-40 是响应方向（前端读取后端的响应），一跳的写方是后端。SD 对方向不作区分，对应关系同样成立。

## 5. 数目维的外部判断（EVAL36）

12 个已确定的数目判断（11 个 `yes`，1 个 `no`）逐个审计 `count_stated`：

| `count_stated` | 数目 | 说明 |
| --- | --- | --- |
| `yes` | <!-- n:count_stated.yes -->4<!-- /n --> | PH-07、PH-09、PH-23（下游多于上游，`direction = more`，共 <!-- n:direction.more -->3<!-- /n --> 个）；PH-24（外部为 `no`，两方都认为只有一个请求） |
| `no` | <!-- n:count_stated.no -->1<!-- /n --> | PH-01：绑定的事实说请求经代理被走私，没有陈述数目 |
| `unclear` | <!-- n:count_stated.unclear -->7<!-- /n --> | PH-03、04、05、08、22、33、43：事实说某段字节被一方当作新请求或内容，数目不同是推论 |

所以基准中的数目判断多数是由「被当作新请求」推出的，不是来源直接陈述的数目。按协议 v5 的对应，只有 3 个有 SD 对应：PH-07、PH-09 没有形式对象；PH-23 只有按来源写出的配置 `p_split`，SD 判为 `VIOLATION`，与下游多出一个请求相合，只算 E 级。这一审计不改变基准；若要据此改动数目维的外部判断，须形成新的基准版本。

## 6. 归属、连接、后果维（EVAL37）

三维在 SD 的观察范围之外，不进入一致性比较。主分母中已确定的数目：归属 <!-- n:association.det -->8<!-- /n -->，连接 <!-- n:connection.det -->12<!-- /n -->，后果 <!-- n:consequence.det -->28<!-- /n -->。后果维已确定的现象最多，而 SD 与 Profile 3.0 的观察都不覆盖应用层后果（EVAL-III 第 5 节同样指出）。SD 的判定对这些现象只说明某一跳的报文结构，不说明后果是否发生。

## 7. 四个对照（EVAL38）

| 对照 | 来源的依据 | SD 对象 | SD 判定 |
| --- | --- | --- | --- |
| PH-49 流水线请求 | 多个响应连在一起是 keep-alive 的正常行为（F-031） | `SDControls.n_pipe`（encoded） | `SAFE` |
| PH-50 提前响应但读完内容 | 内容没有被当作新请求 | 没有：`SDControls` 没有这种配置，响应时机不在 SD 的观察范围内 | `NONE` |
| PH-51 出错或响应后关闭连接 | 剩余字节没有被读成请求（F-069、F-166、F-167） | `SDControls.n_close`（encoded） | `SAFE` |
| PH-52 前端改写有歧义的请求 | 两方读到同一个请求 | 没有：对照不在 round-3 的表示范围内；相关的一般定理是 `ILSD.spec_sd_ok`，但它的对象不是由该对照的表示推出的 | `NONE` |

四个对照的边界维与数目维都未确定（只有连接维与后果维各确定了 2 个），所以对照的可比较率无定义。PH-49、PH-51 的 `SAFE` 与来源的说法在用词上相合，但同样是 `encoded` 对象，不是独立证据。PH-51 的配置 `n_close` 说明了第 2 节的单向性：两方的结束位置不同（`Desync`），而 SD 判为安全，因为剩余字节没有被读出。

## 8. 统计（EVAL39）

<!-- eval-summary:begin -->
评价轮次 `round-4`（协议 v5），基准 `eval-benchmark-v1`（`a322ea9`），被评价对象 `db2cf1b`，表示轮次 `round-3`（`da3f337`），检索清单 245 条，判定行 46 个现象与 4 个对照（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。

**一致率与可比较率（主分母）**

| 维 | 外部已确定（yes / no） | 可比较 | 一致 | 一致率 | 可比较率 | G1 / G2 | 不可比较的原因 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 边界 | 20（20 / 0） | 0 | 0 | 0/0（无定义） | 0/20（0.0%） | 0 / 0 | X-ENCODED 6、X-NO-OBJECT 7、X-NO-VERDICT 2、X-NOT-MANIFEST 5 |
| 数目 | 12（11 / 1） | 0 | 0 | 0/0（无定义） | 0/12（0.0%） | 0 / 0 | X-ENCODED 1、X-NO-CORRESPONDENCE 9、X-NO-OBJECT 2 |

**对照（不进入主分母）**

| 维 | 外部已确定（yes / no） | 可比较 | 一致 | 一致率 | 可比较率 | G1 / G2 | 不可比较的原因 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 边界 | 0（0 / 0） | 0 | 0 | 0/0（无定义） | 0/0（无定义） | 0 / 0 | — |
| 数目 | 0（0 / 0） | 0 | 0 | 0/0（无定义） | 0/0（无定义） | 0 / 0 | — |

**定义一致性（E 级，不进入一致率）**

| 维 | 对象为 encoded 且有判定、外部已确定 | 判定与外部判断相合 |
| --- | --- | --- |
| 边界（主分母） | 9 | 9 |
| 边界（对照） | 0 | 0 |
| 数目（主分母） | 1 | 1 |
| 数目（对照） | 0 | 0 |

**形式对象与 SD 判定（主分母）**

| 项 | 分布 |
| --- | --- |
| 对象来源 | derived 2、encoded 9、none 35 |
| SD 判定 | NONE 37、VIOLATION 9 |
| 载体构造 | MTSDCarrier.alphaX 2、SDGenericH1.h1_r 9 |
| 边界维审计 manifest | no 3、unclear 2、yes 15 |
| 数目维审计 count_stated | no 1、unclear 7、yes 4 |
| 数目分歧的方向 | more 3 |

**SD 观察范围之外的维（不比较）**

| 维 | 主分母已确定 | 对照已确定 |
| --- | --- | --- |
| 归属 | 8 | 0 |
| 连接 | 12 | 2 |
| 后果 | 28 | 2 |

`manifest` 为 yes 的现象中外部连接维也为 yes 的：8 个。

**检索清单**

| use | 条数 | 其中 derived / encoded |
| --- | --- | --- |
| definitional | 79 | 0 / 0 |
| safety | 23 | 23 / 0 |
| instance | 77 | 9 / 68 |
| other | 66 | 0 / 0 |

**分层（主分母，边界维）**

| 分层 | 外部已确定 | 可比较 | 一致 |
| --- | --- | --- | --- |
| family = PortSwigger only | 9 | 0 | 0 |
| family = both | 7 | 0 | 0 |
| family = others only | 4 | 0 | 0 |
| exposure = held_out | 0 | 0 | 0 |
| exposure = prior_use | 20 | 0 | 0 |
| reliability = MIXED | 7 | 0 | 0 |
| reliability = UNVERIFIED | 0 | 0 | 0 |
| reliability = VERIFIED | 13 | 0 | 0 |
| sufficiency = INSUFFICIENT | 0 | 0 | 0 |
| sufficiency = PARTIAL | 6 | 0 | 0 |
| sufficiency = SUFFICIENT | 14 | 0 | 0 |
<!-- eval-summary:end -->

检索清单共 <!-- n:inventory.total -->245<!-- /n --> 条（`theories/` 中陈述含 SD 定义名的全部定理）。`use` 先按陈述形状预分类，再由评价者逐条复核 `instance` 与 `safety` 条目：<!-- n:inventory.safety -->23<!-- /n --> 条 `safety` 都以忠实、稳定或报文结束忠实的读取器为前提，本轮各现象的后端组件都是为来源加入的偏差读取器，不满足这些前提；<!-- n:inventory.instance -->77<!-- /n --> 条 `instance` 的对象是固定的一跳、配置或固定读取器（`mra`、`mrb`、`spec_full_mr strict` 等）的运行，没有一条是某个现象的组件运行。

## 9. 结论与证据边界（EVAL40）

**能下的结论。**

1. 在协议 v5 的可比较条件下，本轮没有一个现象可以比较 SD v1.0 的判定与外部判断。两维的一致率无定义，可比较率为 0/20 与 0/12。
2. 不可比较的原因依次是：外部判断没有说明分歧处的字节被读出（5 个），没有形式对象（边界 7 个，数目 2 个），只有按来源写出的对象（边界 6 个，数目 1 个），以及对象可构造而没有判定（2 个）。数目维另有 9 个判断没有 SD 对应。
3. 外部判断与 SD 性质的对应在两维上都只有一个方向。所以即使今后可比较，`SAFE` 与 `boundary = yes` 的组合也不一定是 SD 的错误：它可能是没有读出剩余字节的分歧，这正是 SD 有意不计的情形（`n_close`、`n_trunc`）。
4. 按公开类别写出的配置，SD 判定全部与外部判断相合（边界 9/9，数目 1/1）。这是定义层面的相合，不是 SD 正确性的独立证据。

**不能下的结论。**

- 不能说 SD v1.0 与历史事实一致，也不能说不一致。
- 不能把 E 级的相合当作一致率。
- 不能说 SD 不能判定这些现象。`NONE` 只表示本轮检索范围内没有判定值；PH-05、PH-18 的对象已经可以构造，缺的是在偏差读取器的运行上计算 SD 值的定理。
- 不能从对照推断 SD 不误报：对照的边界维与数目维都未确定，外部判断中也没有 `boundary = no`。

**使问题可回答需要什么。** 下列每一项都在评价分支之外，本轮没有做：

1. **判定值（SD/MT 分支）。** 对 PH-05、PH-18 的后端读取器，在 `alphaX` 载体上给出一次可达运行的 SD 值。这需要新的证明，按「不新增定理」的约束不在本轮；若由其他分支完成，可以在新的轮次中作为 G1 或 G2 进入一致率。
2. **由组件推出的对象（表示）。** 其余现象需要组件与组合同时达到（EVAL-III 的 26 个「本轮未找到符合条件的已有表示」）。不能为此放宽 Profile 的表达条件。
3. **否定的外部判断（基准）。** 只有来源明确说明「两方结束位置相同」或「数目相同」的现象与对照，才能检验 SD 是否误报。现有基准中边界维没有一个 `no`；增补须形成新的基准版本。

## 10. 局限

- 评价者与 EVAL-I 至 EVAL-III 相同，不是独立验证。
- `manifest`、`count_stated` 与 `direction` 的审计是评价者对来源事实的判断，没有第二位评价者。
- `encoded` 对象的归属只按 `SDControls` 文件中的注释；这只影响 E 级，不影响一致率。
- 检索清单的完整性只相对于检索式：陈述中不出现 SD 定义名的定理（例如只陈述 `classify` 值的 `SDControls.ctl_*`）不在清单中，但可以出现在判定的定理链里（协议 v5 第 4 节）。`use` 的预分类经人工复核，可能仍有错分；错分不改变任何一行的判定，因为每个 `VIOLATION` 与 `SAFE` 都写出了完整的定理链。
- 边界维的对应依赖对来源用语的解释（`docs/da-external-v1.md`，外部义务 O2-r 待专家审查）。
