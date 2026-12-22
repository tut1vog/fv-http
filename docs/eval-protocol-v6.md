# EVAL 评价协议 v6（EVAL-F13–F16：SD 对象的证据状态与两类一致性）

协议版本 v6，2026-12-22。本文、`evidence/eval/rubric-6.json` 与 `evidence/eval/schema-6.json` 在任何按 v6 写出的评价数据**之前**单独提交并合并，按散列冻结在 `evidence/eval/freeze.json`。v1–v5 保持冻结；`round-4` 不改动，修正后的登记形成新轮次 `round-4b`，与 `round-4` 并列公布。

**本文只写 v6 新增或改动的部分。** 没有提到的规则沿用 v5 及以前各版。几份协议不一致时以本文为准。EVAL-V（EVAL41–EVAL50）的协议另行冻结；本文第 1 节同时是 EVAL42「联合表示的证据要求」在 SD 对象上的部分。

## 0. 研究负责人提出的四个问题

| 编号 | 问题 | 本文 |
| --- | --- | --- |
| EVAL-F13（P0） | `derived` 只登记了后端组件，实例是「任一可达运行」，没有对应来源的具体运行，也没有覆盖它的判定定理；检查器只核对组件名在允许集合中，不核对角色是否齐全 | 第 1 节 |
| EVAL-F14（P0） | 报告说补充「数目相同」的判断可以检验误报；由 `MTBaseline.sd_count`，数目相同推不出 SD 安全 | 第 3 节 |
| EVAL-F15（P1） | 边界维比较 `¬HopSI`，完整判定是 `¬HopSI ∨ ¬Exclusive`；`boundary = no` 对应完整的 `SAFE` 需要 `Exclusive` 的依据 | 第 2 节 |
| EVAL-F16（P1） | E 级的 9/9 混入了不满足 K2 的行 | 第 4 节 |

## 1. 形式对象的四个证据状态（EVAL-F13、EVAL42）

v5 把对象只分为 `derived`、`encoded`、`none`。三个命题被混在一起：

$$\forall x \in \mathrm{Run}(P),\ \alpha(x) \in \mathrm{Hop} \qquad \exists x \in \mathrm{Run}(P),\ \mathrm{Matches}(x,h) \qquad \exists x \in \mathrm{Run}(P),\ \mathrm{Matches}(x,h) \land \mathrm{SD}(\alpha(x)) = v$$

v6 对每个对象按次序登记四个状态，后一个以前一个为前提：

| 状态 | 条件 | 登记 |
| --- | --- | --- |
| `carrier_available` | 有适用的载体构造（v5 第 1.4 节），其定义域包含这些组件的运行或配置 | `carrier`：构造的全名 |
| `object_instantiated` | 有一个**具体的**形式对象：源码中已有的项（一次运行、一个配置或一跳），不是「任一可达运行」 | `instance`：项的全名，脚本核对它存在于源码中 |
| `phenomenon_matched` | 该对象对应来源现象：`encoded` 的对象由构造对应（`by: encoding`）；`derived` 的对象须有已有定理或可核对的计算说明该运行就是来源描述的那次交互（`by: theorem`，`refs` 列出定理） | `match`：`by`、`refs`、`why` |
| `verdict_established` | 有适用的 SD 判定依据（v5 第 4 节的定理链） | `verdict` 的值不是 `NONE` |

`derived` 对象还须逐个登记 round-3 中该现象**每个**组件角色（`roles`）：`use` 为 `used` 时写出所用的项（须是 round-3 中该角色的项），为 `abstracted` 时写明载体怎样抽象掉这个角色（例如 `alphaX` 的写方报文取运行收到的任意写出，不经过前端组件）。脚本核对角色齐全。有角色被抽象掉时，`phenomenon_matched` 只能由覆盖该角色的定理建立。

K3 与 K4 改为按状态推出原因：

| 第一个不满足的状态 | 原因 |
| --- | --- |
| 没有对象 | `X-NO-OBJECT` |
| 对象为 `encoded` | `X-ENCODED`（不论状态，都不进入一致率） |
| `carrier_available` | `X-NO-CARRIER` |
| `object_instantiated` | `X-NOT-INSTANTIATED` |
| `phenomenon_matched` | `X-NOT-MATCHED` |
| `verdict_established`（或比较所需的性质值未知，第 2 节） | `X-NO-VERDICT` |

## 2. 边界性质一致与完整判定一致（EVAL-F15）

判定行分别登记两个性质的值，各带定理链：

| 字段 | 取值 |
| --- | --- |
| `verdict.hopsi` | `holds`、`fails` 或 `unknown` |
| `verdict.exclusive` | `holds`、`fails` 或 `unknown` |

与 `verdict.value` 的关系由脚本核对：`VIOLATION` 至少一项为 `fails`，`clause` 指向它；`SAFE` 两项都为 `holds`；`NONE` 两项都不是 `fails`，且至少一项为 `unknown`。

边界维公布两种一致性，各有自己的可比较条件：

| 一致性 | 外部 `yes` 对应 | 外部 `no` 对应 | 所需的性质值 |
| --- | --- | --- | --- |
| 边界性质一致 | `hopsi = fails`（且 `manifest = yes`） | `hopsi = holds` | `hopsi` 已知 |
| 完整 SD 判定一致 | `VIOLATION`（且 `manifest = yes`） | `SAFE` | `yes` 时 `verdict.value` 已知；`no` 时 `hopsi` 与 `exclusive` 都已知 |

`boundary = no`（两方对每条报文的结束位置判断相同）在连续的 HTTP/1.1 载体上对应 `HopSI`，不对应 `Exclusive`；所以它只有在 `exclusive` 有依据（例如 `SDConsolidate.h1_exclusive`）时才能检验完整判定。数目维只有完整判定一致（v5 第 2 节，`direction = more` 对应 `VIOLATION`）。

## 3. 哪些否定判断能检验误报（EVAL-F14）

能检验 SD 是否误报的外部判断，必须在语义上蕴含所比较的 SD 性质成立：

| 外部判断 | 能否检验误报 | 依据 |
| --- | --- | --- |
| `boundary = no` | 能检验边界性质（`HopSI`）；检验完整判定还要 `Exclusive` 的依据 | 第 2 节 |
| `cardinality = no`（数目相同） | 不能 | `MTBaseline.sd_count` 只给出 $S \Rightarrow N_r \le N_w$；$N_r = N_w \not\Rightarrow S$（`DAExternal.overread_only`）|
| 读方少于写方的 `cardinality = yes` | 不能 | 同上 |
| 归属、连接、后果维的任何值 | 不能 | 在 SD 的观察范围之外（v5 第 1.5 节）|

报告讨论误报时只能引用第一行。

## 4. E 级分层（EVAL-F16）

E 级（`encoded` 对象且有判定）分三层公布，不合并：

| 层 | 条件 |
| --- | --- |
| E 级标签相合 | v5 的 E 级计算：判定与外部标签相合 |
| E 级且满足 K2 | 另满足 K2（边界维 `manifest = yes`，数目维 `direction = more`） |
| E 级缺少 K2 | 外部已确定、判定与标签相合，但不满足 K2 |

独立一致率仍只由 G1、G2 计算；E 级的任何一层都不进入。

## 5. 轮次 `round-4b`

| 文件 | Schema | 内容 |
| --- | --- | --- |
| `object.json` | `eval-sd-object/1` | 协议版本 6，另登记 `corrects: round-4` |
| `inventory.json` | `eval-sd-inventory/1` | 与 `round-4` 相同的检索式，脚本重新生成核对 |
| `sd.json` | `eval-sd/2` | 每行另有 `object.states`（第 1 节，按次序）、`carrier`、`instance`、`match`、`roles`（`derived`）与 `verdict.hopsi`、`verdict.exclusive`（第 2 节） |

外部判断的审计（`manifest`、`count_stated`、`direction`）沿用 `round-4` 的登记；改动须在行的 `corrections` 中写明。报告 `docs/eval-v4b.md` 的汇总块与正文数字由脚本核对。

## 6. 统计

在 v5 第 7 节之外：边界维分两行公布（性质一致、完整判定一致），每行都同时给出一致率与可比较率；不可比较原因按第 1 节的细分公布；对象按四个状态的分布；E 级按第 4 节分三层。

## 7. 冻结与独立性

同 v5 第 8 节。`round-4` 原样保留；`round-4b` 登记协议版本 6 与合并提交。
