# TD-L2-II-C：能否冻结的解释方法（TDL2-31–TDL2-40）

按 #605 交叉评审的安排，本轮判断当前候选理论能否形成可重复使用、可审查、能够冻结的解释方法。不扩大历史案例集，不接触封存材料，不要求统一底层执行语义、完整实现精化或全部 SD 对应，不引入新的复杂度框架，不启动 L3；局部语义之间的对应交给 SC（第 9 节）。

登记在 [`evidence/td-sigma/l2-ii-c.json`](../evidence/td-sigma/l2-ii-c.json)，由 `make check-td-sigma` 检查。本轮没有新定理。

**结论。** 请求方向的解释责任边界已写成规则，四项主张的每一部分都按它分类。实例化规则 IR-1–IR-7 已写出，在四项已有登记上可以一致地回顾使用。四项合计 20 个选择点：10 个由研究者决定，4 个由事实或写方得到，6 个取规则默认。不能由事实确定的选择集中在写方与载荷。所以仍不冻结：**NO**。实例化规则已写出，但写方仍由研究者选择：冻结后另一位研究者用同一规则可能选出不同的写方与载荷，泛化评价测到的会是研究者的选择，不是理论。

## 任务

| 编号 | 工作 | 状态 | 登记 |
|---|---|---|---|
| TDL2-31 | 完成 F10–F13 | DONE | #605（328c7e3） |
| TDL2-32 | 正式明确请求方向的解释责任边界 | DONE | boundary、scope |
| TDL2-33 | 整理现有写方模型的输入、输出、参数和语义差异 | DONE | writers |
| TDL2-34 | 评估现有写方抽象的复用程度与表达限制 | DONE | writer_abstraction |
| TDL2-35 | 区分参考观察与有形式化依据的写方观察 | DONE | observations |
| TDL2-36 | 制定历史事实到 Profile 的实例化证据规则 | DONE | rules |
| TDL2-37 | 明确哪些调整属于参数实例化，哪些属于模型修改 | DONE | adjustment_classes、adjustments |
| TDL2-38 | 使用四项已有登记回顾性检查规则的一致性 | DONE | retrospective |
| TDL2-39 | 评价候选理论的自由度、专用假设和可重复性 | DONE | freedom、evaluation |
| TDL2-40 | 再次判断是否具备冻结条件，向 SC 汇总未解决的语义对应问题 | DONE | freeze、handoff |

## 1. 请求方向的解释责任边界（TDL2-32）

TD 的解释责任限于请求方向：一项主张的部分在范围内，当且仅当它是关于一条连接上请求方向字节的陈述，即读方从这些字节读出的请求（条数、顺序、方法、目标、内容，CompStream.mstream 的层次），或这些字节本身是否构成合规请求。范围之外：`RESPONSE`（响应方向、响应与请求的对应、缓存）；`MULTI_CLIENT`（多个客户端共享后端连接、后果归属到其他用户）；`GENERAL_FORM`（对任意攻击者输入的一般形式（可以在范围内陈述，但不在固定实例的责任内））；`DEPLOYMENT`（真实部署与实现）。GENERAL_FORM 在范围内可表达，只是当前没有证明；其他三类在 TD 当前的执行语义之外。

| 主张 | 各部分 |
|---|---|
| L2-1 | P1 `IN`；P2 `IN`；P3 `IN`；P4 `IN` |
| L2-2 | P1 `IN`；P2 `IN`；P3 `IN`；P4 `MULTI_CLIENT` |
| L2-3 | P1 `IN`；P2 `IN`；P3 `IN`；P4 `RESPONSE` |
| L2-4 | P1 `IN`；P2 `IN`；P3 `GENERAL_FORM` |

检查器核对：范围之外的部分在评价中都是未覆盖；范围之内的部分都被覆盖（推出、写出或登记为重述）。

## 2. 现有写方模型（TDL2-33）

| 编号 | 写方 | 主张 | 输入 | 参数 | 输出 | 语义 | 来源 |
|---|---|---|---|---|---|---|---|
| WR-1 | `Pair.ngx_fwd` | L2-1 | 客户端请求经 NgxReq.ngx_req 读出的方法、目标、字段与内容 | `hostv`、`buffering`、`part`、`chunked` | `QWRITE` | nginx 转发的组装，有 C 合同（CX-1） | `MODEL` |
| WR-2 | `H2Stream.front_progressive` | L2-2 | HTTP/2 消息的字段、数据与尾部字段 | `H2Msg.mprofile`、`cap`、`H2Trans.tprofile` | `BYTES` | 逐步转发的降级转换器，另给出事后发现的不合法标志 | `MODEL` |
| WR-3 | `NgxNgx.uri_write` | L2-4 | 无（固定写出），目标由 NgxUri.ngx_norm 解码得到 | — | `QWRITE` | 带变量的 proxy_pass 把解码后的路径放进请求行 | `HANDWRITTEN` |
| WR-4 | — | L2-3 | — | — | `NONE` | 没有写方模型：两跳读同一段客户端字节（C3-SAME），代理的转发没有建模 | `ABSENT` |

## 3. 写方抽象的复用与限制（TDL2-34）

候选：`ReqFwd.qwrite`，覆盖 L2-1、L2-4；复用程度 `PARTIAL`。qwrite 是现有最接近共同写方抽象的定义，覆盖 4 项中的 2 项；把 H2Stream 的输出接到它上面是 SC 与 TD 之间的接口问题（HO-5），本轮不做。

- 不覆盖 L2-2：转换器输出字节串，没有 qw_view：写方意图的视图不在输出里，参考数量只能由人给出。
- 不覆盖 L2-3：没有写方。
- **WL-1**：qwrite 的视图只有方法、目标与内容；写方的配置（变量、缓冲、分块）不在视图里，只能由写方模型的参数表达。
- **WL-2**：H2Stream 的“事后发现”标志与 cap 是写方的行为，qwrite 没有对应的位置。
- **WL-3**：L2-4 的写出是手写的：qwrite 能承载它，但没有一个由配置算出写出的函数。
- **WL-4**：前端自己的读方（客户端请求如何被读成写方的输入）只在 L2-1 建模。

## 4. 参考观察与有写方依据的观察（TDL2-35）

类：`REFERENCE`（读方观察与人给出的参考数量比较）；`WRITER_GROUNDED`（读方的输入是形式化写方的写出（ReqFwd.qstream ws），参考数量是 length ws）。与 TD-L2-II-B 的参考数量来源一致，检查器核对。

| 主张 | 类 | 写方 | 依据 | 说明 |
|---|---|---|---|---|
| L2-1 | `WRITER_GROUNDED` | WR-1 | `TSL2B.l21_sd`、`TSL2B.l21_excess` |  |
| L2-2 | `REFERENCE` | WR-2 | `TSL2B.l22_excess` |  |
| L2-3 | `REFERENCE` | WR-4 | `TSL2B.l23_excess` |  |
| L2-4 | `WRITER_GROUNDED` | WR-3 | `TSL2B.l24_shape`、`TSL2B.l24_excess` | 写方是手写的（WR-3）：有形式化依据，但依据本身是为这一现象写的 |

## 5. 实例化证据规则（TDL2-36）

| 编号 | 要素 | 规则 | 证据 |
|---|---|---|---|
| IR-1 | `WRITER` | 写方模型按事实中点名的组件从已登记的写方中选取；事实没有点名组件时只能用一般模型，并在 E 维度登记 | 点名组件的事实（OBSERVED 或 REPORTED） |
| IR-2 | `DEVIATION` | 读方偏差必须由一条机制事实给出；事实是结果反推或可能由结果推断时，偏差登记为假设 | 机制事实及其来源分类 |
| IR-3 | `PROFILE` | 读方 Profile 默认 strict；选 lenient 或其他 Profile 必须有事实或已有定理说明不影响结论 | 事实，或 Profile 无关的定理 |
| IR-4 | `INPUT` | 载荷由研究者选取，必须登记为 INPUT 条件，并且不比事实写的更具体地编码结果 | 条件登记 |
| IR-5 | `COUNT` | 参考数量优先由写方的写出得到（WRITER_GROUNDED）；否则登记为 REFERENCE 并说明理由 | observations |
| IR-6 | `ENVIRONMENT` | 环境默认一条连接、一次读；偏离默认要有事实 | 条件登记 |
| IR-7 | `TIMING` | 看到推导结果之后，只能在登记过的参数族内改变取值（例如对任意偏差 d 量化，或登记过的对照）；其他改变是模型修改 | adjustments |

## 6. 参数实例化与模型修改（TDL2-37）

类：`PARAMETER`（在已有定义内取值（偏差、cap、Profile、载荷、限值））；`MODEL_CHANGE`（新增或修改组件定义（新的写方、偏差家族、手写写出））；`INTERFACE`（新增陈述方式，不改变组件（例如 Excess））。

| 编号 | 主张 | 调整 | 类 | 时间 | 说明 |
|---|---|---|---|---|---|
| AD-1 | L2-1、L2-3 | BodyDev（内容偏差家族） | `MODEL_CHANGE` | `BEFORE_L2` | 为 HC-05 加入，早于 TD-L2 |
| AD-2 | L2-2 | H2Stream.front_progressive | `MODEL_CHANGE` | `BEFORE_L2` | 为候选见证写的 |
| AD-3 | L2-4 | NgxNgx.uri_write | `MODEL_CHANGE` | `BEFORE_L2` | 为这一现象手写 |
| AD-4 | L2-1 | TSL2.kw | `PARAMETER` | `IN_L2` | 由已有定义算出的写出 |
| AD-5 | L2-3 | TSL2X.w_get_cl | `PARAMETER` | `IN_L2` | 载荷，方法换成 GET |
| AD-6 | L2-2 | cap = true 的对照 | `PARAMETER` | `IN_L2` | 已有参数的另一取值 |
| AD-7 | L2-1、L2-2、L2-3、L2-4 | TSL2B.Excess、Exact | `INTERFACE` | `IN_L2` | 只改变陈述方式 |
| AD-8 | L2-1 | TSL2R.skip_sd 中对任意偏差 d 量化 | `PARAMETER` | `IN_L2` | 参数族上的量化，不是看到结果后选值 |

## 7. 回顾检查（TDL2-38）

| 主张 | IR-1 | IR-2 | IR-3 | IR-4 | IR-5 | IR-6 | IR-7 |
|---|---|---|---|---|---|---|---|
| L2-1 | `FAIL` / RESEARCHER | `PASS` / FACT | `PASS` / DEFAULT | `PASS` / RESEARCHER | `PASS` / FACT | `PASS` / DEFAULT | `PASS` / CONSTRAINT |
| L2-2 | `PARTIAL` / RESEARCHER | `NA` / NA | `PARTIAL` / RESEARCHER | `PASS` / RESEARCHER | `PASS` / RESEARCHER | `PASS` / DEFAULT | `PASS` / CONSTRAINT |
| L2-3 | `NA` / NA | `PASS` / FACT | `PASS` / DEFAULT | `PASS` / RESEARCHER | `PASS` / RESEARCHER | `PASS` / DEFAULT | `PASS` / CONSTRAINT |
| L2-4 | `PARTIAL` / RESEARCHER | `NA` / NA | `NA` / NA | `PASS` / RESEARCHER | `PASS` / FACT | `PASS` / DEFAULT | `PASS` / CONSTRAINT |

- L2-1 IR-1 `FAIL`：事实没有写前端是谁，nginx 是选出来的（v0.6 的 not_independent 已登记）。
- L2-2 IR-1 `PARTIAL`：组件在 FA2-5 中点名，但用的是一般转换器。
- L2-2 IR-3 `PARTIAL`：选了 lenient，没有说明 strict 下结论是否相同。
- L2-4 IR-1 `PARTIAL`：组件点名（nginx），但写出是手写的（AD-3）。

规则可以一致地用在四项上：没有一项需要为规则修改登记。不一致集中在写方（IR-1：一项 FAIL、两项 PARTIAL）与 Profile 的选择（IR-3：一项 PARTIAL）。三项 MODEL_CHANGE 都早于 TD-L2，冻结时它们要么进入冻结的定义，要么被一个共同写方取代。

## 8. 自由度、专用假设与可重复性（TDL2-39）

choices 是 IR-1–IR-6 中适用的选择点（IR-7 是约束）；by_fact、by_default、by_researcher 按 retrospective 的 decided 计；assumptions 是该报告的 AS 条数。这是计数，不是新的复杂度框架。

| 主张 | 选择点 | 由事实 | 规则默认 | 由研究者 | AS |
|---|---|---|---|---|---|
| L2-1 | 6 | 2 | 2 | 2 | 5 |
| L2-2 | 5 | 0 | 1 | 4 | 4 |
| L2-3 | 5 | 1 | 2 | 2 | 4 |
| L2-4 | 4 | 1 | 1 | 2 | 5 |

- **EVC-1 FREEDOM：`HIGH`。** 四项合计 20 个选择点：10 个由研究者决定，4 个由事实或写方得到，6 个取规则默认。
- **EVC-2 SPECIFIC_ASSUMPTIONS：`PARTIAL`。** 每项 4–5 条 AS，都登记了条件审查；没有一项因规则而需要新增假设。
- **EVC-3 REPEATABILITY：`PARTIAL`。** 按 IR-1–IR-7，偏差、Profile 默认值、环境与数量来源可以重复得到；写方选择与载荷不能：另一位研究者可以合理地选不同的写方或载荷。

## 9. 冻结条件，以及交给 SC 的问题（TDL2-40）

当前 TD-Σ 是否具备冻结并接受泛化评价的条件：`NO`。阻塞项：`FZ-3`、`FZ-4`。

| 编号 | 条件 | 状态 | 依据 | 说明 |
|---|---|---|---|---|
| FZ-1 | 观察层有共同的定理形式 | `MET` | `TSL2B.l21_excess`、`TSL2B.l22_excess`、`TSL2B.l23_excess`、`TSL2B.l24_excess` |  |
| FZ-2 | 从观察到 SD 的一步有共同的结论 | `PARTIAL` | `TSL2B.excess_refutes` | 交给 SC，按评审不作为 TD 的绝对阻塞项 |
| FZ-3 | 写方有共享的抽象 | `PARTIAL` | `ReqFwd.qwrite` | qwrite 覆盖 2/4；H2Stream 的输出与 L2-3 的缺失没有覆盖 |
| FZ-4 | 从历史材料实例化 Profile 的规则已写出并一致 | `PARTIAL` | — | IR-1–IR-7 已写出，回顾检查一致适用，但写方选择（IR-1）不能由事实确定 |
| FZ-5 | 解释责任的边界已明确（请求方向） | `MET` | — | boundary 与 scope；检查器核对每一部分 |

实例化规则已写出，但写方仍由研究者选择：冻结后另一位研究者用同一规则可能选出不同的写方与载荷，泛化评价测到的会是研究者的选择，不是理论。冻结之前需要：写方选择规则能由事实确定（一份写方目录，每个写方写明适用的组件与配置），以及 H2Stream 的输出接到 qwrite（交给 SC，HO-5）。

交给 SC 的语义对应问题：

- **HO-1**（来自 SM-1）：rloop 在一次读、不提前关闭时等于 mstream 的一般陈述。
- **HO-2**（来自 SM-2）：be_mr 与 spec_view_mr 在不关闭的请求上一致。
- **HO-3**（来自 SM-3）：Exec.spec 与 NgxReq.ngx_req 的关系。
- **HO-4**（来自 SM-4）：be_mr (be_ngx lim) 与 ngx_mr lim early 的一般对应。
- **HO-5**（来自 WL-2）：H2Stream 的输出与 ReqFwd.qwrite 之间的对应，使 L2-2 的参考数量可以由写方得到。
- **HO-6**（来自 FZ-2）：Excess 到 SD 的一步推广到 ReqFwd 形状之外的成员（MH2 等）。

## 暂缓

TD-L2-III、扩大历史案例集、统一底层执行语义、完整实现精化、全部模型的 SD 对应、新的复杂度评价框架、L3。
