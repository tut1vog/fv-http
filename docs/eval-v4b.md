# EVAL-IV 更正轮次报告：对象证据状态与两类一致性（EVAL-F13–F16）

协议 v6（[`eval-protocol-v6.md`](eval-protocol-v6.md)），评价轮次 `evidence/eval/round-4b/`，更正 `round-4`（[`eval-v4.md`](eval-v4.md)）。`round-4` 与其报告保持冻结，两轮并列公布。外部判断的审计（`manifest`、`count_stated`、`direction`）沿用 `round-4`，本轮没有改动。正文中带标记的数字由脚本与数据核对。

## 结论概要

- **可比较率仍为 0，一致率仍无定义。** 边界性质与完整判定各有 <!-- n:boundary_property.det -->20<!-- /n --> 个外部已确定的判断，可比较的分别是 <!-- n:boundary_property.comparable -->0<!-- /n --> 个和 <!-- n:boundary_full.comparable -->0<!-- /n --> 个。数目维已确定 <!-- n:cardinality.det -->12<!-- /n --> 个，可比较 <!-- n:cardinality.comparable -->0<!-- /n --> 个。
- **PH-05、PH-18 的原因改了（EVAL-F13）。** 两者只达到「载体可用」，因此记为没有实例化的对象（<!-- n:boundary_property.X-NOT-INSTANTIATED -->2<!-- /n --> 个）。`round-4` 的原因写作缺少判定值，这个说法撤回。源码中没有这两个后端读取器的具体运行，前端角色也被载体 `alphaX` 抽象掉了。所以既谈不上对象已经构造，也谈不上对象对应来源现象。
- **E 级分三层（EVAL-F16）。** 边界维的 E 级标签相合 <!-- n:boundary_property.E_consistent -->9<!-- /n -->/<!-- n:boundary_property.E -->9<!-- /n -->。其中满足 K2 的 <!-- n:boundary_property.E_K2 -->6<!-- /n --> 个，缺少 K2 的 <!-- n:boundary_property.E_noK2 -->3<!-- /n --> 个（PH-02、PH-21 的 `manifest = no`，PH-32 的 `manifest = unclear`）。数目维 E 级 <!-- n:cardinality.E_K2 -->1<!-- /n --> 个，满足 K2。三层都不进入一致率。
- **两类一致性分开（EVAL-F15）。** 本轮的 9 个判定都来自良构的 HTTP/1.1 配置，`exclusive` 由 `SDConsolidate.h1_exclusive` 给出，为 <!-- n:exclusive.holds -->9<!-- /n --> 个 `holds`。所以两类一致性的数字相同。区别要等出现 `boundary = no` 的样本才显现：那时完整判定需要 `Exclusive` 的依据，边界性质不需要。

## 1. 对象的证据状态（EVAL-F13）

| 状态（达到的最后一个） | 现象 |
| --- | --- |
| `phenomenon_matched`（由构造对应） | `encoded` 的 9 个配置：PH-01、02、06、08、19、21、23、32、33 |
| `carrier_available` | PH-05、PH-18 |
| 没有对象 | 其余 35 个 |

研究负责人区分了三个命题。PH-05、PH-18 现在的证据只支持第一个：

$$\forall x \in \mathrm{Run}(\mathrm{bufC}\ mr),\ \mathrm{alphaX}(x) \in \mathrm{Hop}$$

第二个命题 $\exists x,\ \mathrm{Matches}(x,h)$ 缺两样东西：一次具体运行，以及说明这次运行就是来源所述交互的定理。第三个命题还要再加一个判定值。两者的角色登记如下：

| 现象 | 角色 | 使用 |
| --- | --- | --- |
| PH-05、PH-18 | 后端（`PSH1.xspec_mr`） | `used` |
| PH-05、PH-18 | 前端（`ClosePolicy.ngx_close_mr`） | `abstracted`：`alphaX` 的写方报文取运行收到的任意写出，不经过前端组件 |

`encoded` 对象的对应是构造出来的：配置按公开类别写出，所以它们由构造具备前三个状态，原因仍记为 `X-ENCODED`。

## 2. 两类一致性（EVAL-F15）

| 一致性 | 外部 `yes` | 外部 `no` | 本轮可比较 |
| --- | --- | --- | --- |
| 边界性质一致 | `hopsi = fails` | `hopsi = holds` | 0 |
| 完整 SD 判定一致 | `VIOLATION` | `SAFE`（`hopsi` 与 `exclusive` 都为 `holds`） | 0 |

对照 PH-49（`n_pipe`）与 PH-51（`n_close`）的 `SAFE` 现在分别登记 `hopsi = holds` 与 `exclusive = holds`，各有定理链。

- `hopsi` 由三步得到：`SDConsolidate.h1_msg_boundary` 给出 `¬BoundaryViolation`，于是 `¬¬HopSI`；`DALogic.h1_si_dec` 说明 `HopSI` 在 HTTP/1.1 配置上可判定；所以 `HopSI` 成立。
- `exclusive` 由 `h1_exclusive` 给出。

## 3. 更正 `eval-v4.md` 第 9 节（EVAL-F14、EVAL-F15）

`round-4` 报告冻结，不原地修改。下面两处更正以本报告为准。

1. **能检验误报的外部判断。** `eval-v4.md` 第 9 节说「来源明确说明两方结束位置相同或数目相同」的判断可以检验误报，其中「数目相同」一项撤回。由 `MTBaseline.sd_count` 只有 $S \Rightarrow N_r \le N_w$；数目相同推不出 SD 安全（`DAExternal.overread_only`）。现有的 PH-24（`cardinality = no`）因此不能用来检验误报。按协议 v6 第 3 节，只有 `boundary = no` 能检验，而且只检验边界性质；检验完整判定还需要 `Exclusive` 的依据。
2. **未来不一致的解释。** `eval-v4.md` 第 9 节第 3 点说，今后 `SAFE` 与 `boundary = yes` 同时出现，可能是剩余字节没有被读出的分歧。这一点撤回。没有 `manifest` 的正面判断已被 K2 排除在可比较样本之外，不能再拿来解释可比较样本中的不一致。今后若可比较样本中出现 `SAFE` 与 `boundary = yes`（`manifest = yes`），那就是不一致，须按不一致报告。

## 4. 统计

<!-- eval-summary:begin -->
评价轮次 `round-4b`（协议 v6），基准 `eval-benchmark-v1`（`a322ea9`），被评价对象 `db2cf1b`，表示轮次 `round-3`（`da3f337`），检索清单 245 条，判定行 46 个现象与 4 个对照（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。

**一致率与可比较率（主分母）**

| 维 | 外部已确定（yes / no） | 可比较 | 一致 | 一致率 | 可比较率 | G1 / G2 | 不可比较的原因 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 边界（性质） | 20（20 / 0） | 0 | 0 | 0/0（无定义） | 0/20（0.0%） | 0 / 0 | X-ENCODED 6、X-NO-OBJECT 7、X-NOT-INSTANTIATED 2、X-NOT-MANIFEST 5 |
| 边界（完整判定） | 20（20 / 0） | 0 | 0 | 0/0（无定义） | 0/20（0.0%） | 0 / 0 | X-ENCODED 6、X-NO-OBJECT 7、X-NOT-INSTANTIATED 2、X-NOT-MANIFEST 5 |
| 数目 | 12（11 / 1） | 0 | 0 | 0/0（无定义） | 0/12（0.0%） | 0 / 0 | X-ENCODED 1、X-NO-CORRESPONDENCE 9、X-NO-OBJECT 2 |

**对照（不进入主分母）**

| 维 | 外部已确定（yes / no） | 可比较 | 一致 | 一致率 | 可比较率 | G1 / G2 | 不可比较的原因 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 边界（性质） | 0（0 / 0） | 0 | 0 | 0/0（无定义） | 0/0（无定义） | 0 / 0 | — |
| 边界（完整判定） | 0（0 / 0） | 0 | 0 | 0/0（无定义） | 0/0（无定义） | 0 / 0 | — |
| 数目 | 0（0 / 0） | 0 | 0 | 0/0（无定义） | 0/0（无定义） | 0 / 0 | — |

**定义一致性（E 级，不进入一致率；协议 v6 第 4 节分三层）**

| 维 | 对象为 encoded 且有判定、外部已确定 | 标签相合 | 其中满足 K2 | 其中缺少 K2 |
| --- | --- | --- | --- | --- |
| 边界（性质）（主分母） | 9 | 9 | 6 | 3 |
| 边界（性质）（对照） | 0 | 0 | 0 | 0 |
| 边界（完整判定）（主分母） | 9 | 9 | 6 | 3 |
| 边界（完整判定）（对照） | 0 | 0 | 0 | 0 |
| 数目（主分母） | 1 | 1 | 1 | 0 |
| 数目（对照） | 0 | 0 | 0 | 0 |

**形式对象与 SD 判定（主分母）**

| 项 | 分布 |
| --- | --- |
| 对象来源 | derived 2、encoded 9、none 35 |
| SD 判定 | NONE 37、VIOLATION 9 |
| 载体构造 | MTSDCarrier.alphaX 2、SDGenericH1.h1_r 9 |
| 证据状态（达到的最后一个） | carrier_available 2、phenomenon_matched 9 |
| hopsi | fails 9、unknown 37 |
| exclusive | holds 9、unknown 37 |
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

**分层（主分母，边界性质）**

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

## 5. 结论与证据边界

- `round-4` 的核心结论不变：没有足够的独立证据评价 SD v1.0 与历史研究事实的一致性。本轮既没有证伪 SD，也没有验证 SD。
- 更正后，缺口的位置更清楚了：
  - 35 个现象没有任何形式对象；
  - 9 个只有按来源写出的配置；
  - 2 个只有可用的载体，没有具体对象，也没有对象与现象的对应。
- 本轮没有一个 `derived` 对象越过 `carrier_available`。所以「对象可构造而缺判定值」这一说法撤回。若要使这两个现象可比较，需要依次补上三样东西：偏差读取器的一次具体运行，说明该运行对应来源交互的定理（含被抽象掉的前端角色），以及该运行上的 SD 值。
- 评价者与前几轮相同，不是独立验证。
