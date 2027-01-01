# FS 最终交付与冻结记录（FS96）

**状态：FS 已冻结，转入按需维护。** 用户 2027-01-01 批准，评审等级 A−，三项整改见[第十节](#rework)。汇总 FS-I 至 FS-V 的成果，给出可以直接引用的定义、定理、接口与剩余义务，登记为 [FS-V-D](research-goals.md#fs-v-d)。本文不引入新的定义或定理。[SD 2.2](sd2-2.md) 与 HF 都没有改动，总裁决不变。

**冻结之后：** 推送成为 SK-Q7 目标域的实际需求，用户 2027-01-01 恢复定向维护，启动 [FS-VI-A](fs-vi-a.md)（已闭合）与 [FS-VI-B](fs-vi-b.md)（已闭合），以及 [FS-VI-C](fs-vi-c.md)（待评审）。SD 2.3 进入候选阶段，没有发布。本文保留冻结时的内容，标明“冻结后”的地方除外。

<a id="advice"></a>
## 一、冻结裁决

| 对象 | 裁决 |
| --- | --- |
| HF 形式化语义 | 冻结当前研究基线 |
| SD 2.2 | 维持正式冻结 |
| SD 2.3、SD 3.0 | 不启动 |
| FS 后续研究 | 转入按需维护，不安排 FS-VI，重新启动的条件见[第八节](#restart) |

依据：

- **没有发现需要修改 SD 2.2 的证据。** 四项审查（FS-V-A 至 FS-V-D）中发现的差异都来自事实提取、登记或模型覆盖范围。SD 2.2 已经能够正确区分它们。
- **没有发现需要修改 HF 的证据。** 已知的缺口都是范围限制，见[第七节](#open)。
- **没有阻塞冻结的缺陷。** 剩余义务分为实现侧义务与暂缓研究的问题。

**各阶段的裁决**

| 阶段 | 最终成果 | 裁决 |
| --- | --- | --- |
| FS-I | RFC 多解释分类与 HTTP/1.1 准入 | 闭合 |
| FS-S10 | SD 2.2 定义、版本迁移与九种组合 | 闭合 |
| FS-II | HTTP/2 消息合规、来源与使用 | 闭合 |
| FS-III | HTTP/3 消息合规、完成义务与来源 | 闭合 |
| FS-IV | 三版本提前响应的独立性与服务器行为域 | 闭合 |
| [FS-V-A](fs-v-a.md) | 标准读取规则下消去请求承诺 | 通过 |
| [FS-V-B](fs-v-b.md) | HF 与 DELTA 的共同域对应 | 通过 |
| [FS-V-C](fs-v-c.md) | 实际取材与登记取材的双向证据要求 | 通过 |
| [FS-V-D](fs-v-d.md) | 共同依赖核查与最终交付 | 整改后通过 |

**SD 独立性的评价**

| 独立性 | 结论 | 依据 |
| --- | --- | --- |
| 判定不依赖没有发生的后续执行 | 标准读取规则下成立 | [FS-V-A](fs-v-a.md) |
| 判定不依赖 RFC 解释 | 固定执行、端点行为与事实提取规则时成立，此时解释只决定准入。解释若改变端点的读写行为或提取规则，不在此列 | [FS-V-A](fs-v-a.md) |
| 判定不依赖共用的响应文法 | 给定执行时，每条 HTTP/1.1 连接除至多一条可精确描述的响应外成立 | [FS-V-D](fs-v-d.md) |
| HF 与实现模型各自提取的事实一致 | 在限定的共同执行域内逐项对应，允许不影响裁决的局部差异，三种状态分别等价 | [FS-V-B](fs-v-b.md) |
| 安全与违反各有明确的证据要求 | 成立 | [FS-V-C](fs-v-c.md) |
| 登记忠实反映真实程序 | **没有证明**，由 DELTA 负责 | [第七节](#open) |

<a id="trust"></a>
**三个可信度问题须分开**

| 问题 | 当前状态 |
| --- | --- |
| 给定执行后，响应是否完整能否独立判断 | 已在限定前提下证明（`FSGrammar.whole_is`、`FSGrammar.blank_verdict`） |
| 生成的内容是否有自己的终点 | 仍依赖 `TRHop.Framed` 与 `RspOctets` |
| HF 的文法是否准确决定全部合法执行 | 仍依赖 RFC 形式化的正确性。即使 SD 与 HF 完全分开，也不能由此证明 |

后两项是保留的可信前提。没有发现实际的语义反例，所以不阻塞冻结；有具体证据时再检查。

**停止条件**（用户 2027-01-01 确定）逐项满足：附件的两条手工推导已有机器证明（FS-V-A、FS-V-C）；完成了一次共同执行域核对与一次域外诊断（FS-V-B）；安全与违反的证据要求已明确（FS-V-C）；没有发现必须修改 SD 2.2 的独立语义反例。

<a id="rfc"></a>
## 二、RFC 解释集合

四类的含义：**Required** 写入合规定义；**Admissible** 是条文允许的正式解释，结论须对每一种说明；**Policy** 是实现策略，只作对照；**Unresolved** 条文不能决定，只在限定域中使用。依据与反对意见见 [FS-I-A 第八节](fs-i-a.md#candidates)。

| 问题 | Required | Admissible | Policy | Unresolved |
| --- | --- | --- | --- | --- |
| HTTP/1.1 空闲 408，服务器（D1 至 D3） | 无 | S₀；S₂-生成；S₂-发送 | S₁ | S₂-决定 |
| 408，客户端（沿用已有裁决，不在 D1 至 D11 之内） | 按次序关联 | 无 | 拒收 408 | 无 |
| 关闭 | RFC 9112 §9.2、§9.5 的 SHOULD | 无 | 408 后必须关闭 | 无 |
| HEAD（D4、D6），HTTP/3 的 `SentR` 等与此相同 | 已知方法时不发送内容 | H₁-发送，主解释 | H₂ | H₀；H₁-生成 |
| HTTP/1.1 服务器独立于未到达的内容（D11） | 无 | 主解释 | 无 | 无 |
| HTTP/2 负窗口（D7） | 无 | W-字面；W-默认；W-宽松 | 无 | `caused` |
| HTTP/3 何时可以作答（D8） | 收齐头部前不应用请求；不依赖未收到的部分 | G-字节 | G-读取；G-解码 | G-流 |
| HTTP/2、HTTP/3 的事务关联（D9、D10） | 流对应；响应语义（限规范实际规定的部分）；协议层的按流关联 | 无 | 应用层的使用 | 响应由该请求的处理实例生成 |
| HTTP/3 完成义务（HSD-H3-G5） | `FSH3Done.Read_out` | 无 | 无 | 无 |

另有三项已登记的 Unresolved 不在上表的各组之内，不影响本轮结论：“in parallel”是否包括乱序但不重叠的处理（HF-Q64）；HTTP/2 伪头部取值检查到哪一级（在 `FSH2Msg.Asks`、`FSH2Msg.Answers` 中保留为参数）；设置标识符 0（EID 8999）。

**不属于任何一类的两项：** `FSH3Duty.Filed`（按流登记来源）是额外的服务器端点义务，不是 RFC 的要求。`FSH3Duty.Bound` 是“始终合规的独立服务器能产生哪些执行”的刻画，不是新的规范义务。

<a id="domains"></a>
## 三、三个版本的合规域

**两个层次不能混用。** 单条执行合规，说的是这一次通信符合规则。服务器行为合规，说的是同一个服务器在它的全部执行中都符合规则，并且不依赖它看不到的内容。

| | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| **单条执行** | `FSUse.Conf21` | `FSH2Entry.MessageConf21` | `FSThree22.FullMessageConf22` |
| **独立且始终合规的服务器** | `FSH1Early.Kept` | `FSH2Seen.Kept2`，含消息规则 `FSH2Seen.KeptM` | `FSH3Duty.Kept3` |
| **对这种服务器量化的接口** | `FSServer.Servers1` | `FSServer.Two.Servers2`、`FSServer.Two.ServersM` | `FSH3Duty.ServersM3` |
| **后者的执行域是否更小** | 更小（`FSH1Early.blind_strict`） | 相同（`FSH2Seen.message_exact`） | 更小（`FSH3Duty.bound_split`、`FSH3Duty.bound_local`） |

- 对全部合规执行证明的结论，可以直接用于服务器。反过来，HTTP/1.1 与 HTTP/3 上不成立；HTTP/2 在当前已建模的范围内成立，两者双向等价（`FSH2Seen.message_exact`）。
- 提出 HTTP/1.1 或 HTTP/3 的反例时，须说明它属于哪个层次。HTTP/3 的反例必须检查 `Bound`。
- 不含推送、CONNECT 隧道、0-RTT 与缓存复用的合法条件。

<a id="layers"></a>
## 四、SD 2.2 的模块边界

> HF 和 DELTA 负责证明事实来自自己的实际执行，SD 负责判断这些事实是否相容。

| 层 | 内容 | 定义 | 改变它意味着什么 |
| --- | --- | --- | --- |
| **抽象定义** | 五项核心，独立的失步定义，单侧与组合的判定 | `TRCommon.Core`、`TRUnits.Desync_u`、`FSFinal.FL_desync` | 安全目标改变，要评估 SD 3.0 |
| **协议事实提取** | 从标准执行中读出边界、来源、使用与时刻 | `FSCandSide.side22`、`TRSides.side2`、`FSH3Side.side3o`、`FSFinal.Early` | 读出规则改变，要评估 SD 2.3 |
| **实现对应** | 从程序记录中得到同样的事实 | `FSTake.Registers22`、`IVPair.ConnSide.conn_side`、`FactWhole.SeenW` | 修改适配器，SD 的版本不变 |

RFC 解释与合规条件不在这三层之内。它们只决定哪些执行进入讨论范围。第二层对底层定义的依赖及其影响范围见 [FS-V-D 第六、七节](fs-v-d.md#list)。

<a id="to-sk"></a>
## 五、交给 SK 的接口

**判定**

| 用途 | 引用 |
| --- | --- |
| 失步、未定、安全 | `FSFinalNine.Final_viol`、`FSFinalNine.Final_pending`、`FSFinalNine.Final_safe` |
| 核心成立 ⇔ 没有失步；失步不会撤销 | `FSFinalNine.final_exact`、`FSFinalNine.final_stays` |
| 消息边界安全、真实事务归属安全 | `FSFinalNine.Bounds_safe`、`FSFinalNine.Attributed`、`FSFinalNine.final_attributed` |

**各版本可以直接引用的定理**

| 版本 | 定理 | 内容 | 前提 |
| --- | --- | --- | --- |
| HTTP/1.1 | `FSThree22.h1_final` | 失步 ⇔ 连接本身显示失步，或者字节用于错误的请求 | `FSUse.Conf21` 的执行 |
| | `FSThree22.h1_safe` | 没有失步 | 同上；连接本身不显示失步；两端计数一致；来源与使用正确；没有未定的边界 |
| HTTP/2 | `FSThree22.h2_final`、`FSThree22.h2_safe` | 同上，没有未定的边界由合规推出 | `FSH2Entry.MessageConf21`；来源与使用正确 |
| HTTP/3 | `FSThree22.full22_verdict` | 失步 ⇔ 有字节用于错误的请求 | `FSThree22.FullMessageConf22` |
| | `FSH3DutyEx.filed_safe` | 没有失步，也没有未定的边界 | 同上；`FSH3Duty.Filed`；`TRMade3.By_stream` |
| | `FSH3DutyEx.serving_safe` | 上一条对服务器陈述的形式 | 另加 `FSH3Duty.Kept3` |
| 代理组合 | `FSFinalNine.final_is` | 失步 ⇔ 某条连接失步，或取用错误，或提前转交 | `JRun`、`Goods` |
| | `FSThree22.relay_rest` | 各条连接都没有失步时，还剩什么可以出错 | 同上 |

**可供 SK 进一步研究的定理。** `FSGrammar.std_cut_other`：HF 的客户端若在写停处把一条被截断的响应（生成的内容有自己的终点）读作完整，它登记的请求编号与这条响应所属的请求编号必然不同。它把 HTTP/1.1 的响应边界与事务归属联系起来。FS 不再单独展开。

**HTTP/3 的研究分别报告三个执行域：** `FullMessageConf22`；再加 `Bound`；再加 `Filed` 与 `By_stream`。前两个域上没有普遍的安全保证（`FSThree22.h3_three`、`FSH3DutyEx.duty_not_enough`），第三个域上有（`FSH3DutyEx.filed_safe`）。优先引用前提较弱的 `filed_safe`。

**引用规则**

1. 合规与安全分开陈述。被一种解释拒绝的执行中，`Safe` 与失步都有。
2. 只有 `Final_safe` 时，写“已登记的事实中没有失步”，不写“真实事务归属安全”。
3. 有 `FSJoinAsk.Method_open` 时，不得无条件报告 `Safe`。
4. 每条安全知识须注明属于哪一种：所有认可的 RFC 解释都成立；仅特定解释成立；需要额外的服务器、客户端或代理行为保证；依赖当前模型的特定限制。
5. HTTP/1.1 与 HTTP/3 的结论须区分单条合规执行与独立且始终合规的服务器。
6. 旧版本的结论按 [SD 2.2 第七节](sd2-2.md)迁移，不改写原来的裁决。

SK 不需要继续等待 FS。

<a id="to-delta"></a>
## 六、交给 DELTA 的接口

**实现模型接入 SD 2.2 的六项正式验收依据**

| 义务 | 参考接口 |
| --- | --- |
| 实际取材的覆盖与来源对应 | `FSTake.Registers22` |
| 生成对象与实际使用 | `FactConn.Own_tags`，以及实现的对应证明 |
| 中间响应的分类 | `LineDuty.inter_ok` 或等价证据 |
| 方法相关的响应完整性 | `FactWhole.SeenW` 或等价证据 |
| HTTP/3 提前转交的时序 | `FSTake.r_soon` |
| 非标准读取规则对承诺的影响 | `FSPledge.Misbound` |

它们是 DELTA 的后续工作，不由 FS 完成。各接口的细节与已证明的强度：

| 接口 | 要求 | 已证明的强度 |
| --- | --- | --- |
| 来源对应 `FSTake.Registers22` | 取材可以多登记，不能少登记；为谁生成、替谁发送须准确 | 登记 `Safe` 推出实际 `Safe`（`FSTakeNine.reg_safe`）。没有为任何实现证明 |
| 独立登记 `FactConn.Own_tags` | 用 HF 执行比较时，标签须来自 HF 服务器与客户端自己的处理记录 | 前提，不是结论。它不说明实际程序的因果来源 |
| 中间响应 `LineDuty.inter_ok` | 代理看作中间响应的单位，恰好是源站写成中间响应的单位 | 充分（`FactO50.enough`）。没有失步时，在读取方**已经越过**的单位上必要（`FactO50.needed`）。最后一个已读单位与全局最弱条件没有证明 |
| 方法相关的完整性 | 服务器中途关闭时，对请求的方法，已写出的部分是否已经完整。最小证据见 [FS-V-D 第五节](fs-v-d.md#evidence) | 在 `FactWhole.SeenW` 的其余事实都对应时充分（`FactWhole.states_whole`）；`FactWhole.blank_states` 的全部前提见 [FS-V-D 第四节](fs-v-d.md#closed)。在那条响应上必要（`FSGrammar.close_asks`），其他响应不需要 |
| HTTP/3 的时序 | 上游为 HTTP/3 时，保留转交与上游请求开始的先后 | 必要（`FSTakeEx.moment_matters`）。上游不是 HTTP/3 时不需要（`FSTakeNine.timeless`） |
| HTTP/3 的流结束 | 实现若能以其他方式可靠得知流已结束，须重新检查它与 `CEnd` 的对应 | 见 [FS-IV-B](fs-iv-b.md) |
| 读取规则 | 证明它是标准规则；否则检查 `FSPledge.Misbound` | 精确（`FSPledge.free_split`） |

**三个名字相近的对象须分开**（[FS-V-B](fs-v-b.md#interfaces)）：`DMAttr.ConnSide.conn_side` 丢失中间响应的信息；`IVPair.ConnSide.conn_side` 保留它；`FactO50.Wrong22` 是单位模型上的判断，不是读出。

**证据要求**

| 要证明的结论 | 需要 |
| --- | --- |
| 实际没有失步 | `FSTake.Registers22` 的全部对应，不只是“实际取材全部登记”：两侧连接的事实、替谁发送、记录时刻、提前转交与未结束的一端都须对应。再加登记为 `Safe`（`FSTakeNine.reg_safe`） |
| 实际存在失步 | 同样的全部对应，并且每次转交是否提前可以判定（`r_soon` 成立或不成立）。此时，实际失步 ⇔ 连接自身失步，或者一项错误取材确实发生（`FSTakeNine.reg_found`） |

两行都限于 `JRun` 与 `Goods` 的执行。

<a id="open"></a>
## 七、剩余义务

**甲、阻塞冻结的缺陷：没有。**

**乙、实现侧义务，由 DELTA 承担**

| 义务 | 不满足时 |
| --- | --- |
| 为具体实现证明 `FSTake.Registers22` | 只能报告登记层的安全 |
| 函数模型的登记与实际程序的行为一致 | 结论只对函数模型成立 |
| DELTA-O50-D：支持中间响应的实现接入 | 该实现在响应方向上的 SD 2.2 判定没有依据 |
| 提供方法相关的完整性事实 | 服务器中途关闭时可能误报（`FactBack.closed_head`） |
| [FS-S10-C](fs-s10-c.md) 的事实 E1 至 E5 | 可能取错方法，或把格式无效当作关闭定界 |

**丙、暂缓研究的问题**

| 问题 | 何时重新考虑 |
| --- | --- |
| 复用的合法条件（RFC 9111，FS-SD-I6）。已有形式化的潜在误报 `SKH2Reach.held2_viol`，见 [SK-Q7-O4](sk-q7-t41.md#cache) | 由 SK-Q7-E3 承接（2027-01-01）；SK-Q7-O4 的初步裁定不改定义 |
| 推送、CONNECT 隧道、0-RTT | 目标域需要它们时。冻结后：HTTP/2 推送由 [FS-VI-A](fs-vi-a.md) 完成，HTTP/3 推送由 [FS-VI-B](fs-vi-b.md) 完成 |
| 代理串联到 SD 2.2 的迁移 | 同上。SD 2.1 已有结论，不能直接继承。任意多客户端的迁移已恢复并完成，见 [FS-S12](fs-s12.md) |
| HTTP/3 只写出部分帧的情形 | 实现模型需要表达它时 |
| 第二节的全部 Unresolved：S₂-决定；H₀；H₁-生成；`caused`；G-流；响应由该请求的处理实例生成；以及 HF-Q64、伪头部取值检查的级别、EID 8999 | 出现新的条文依据时 |
| 可执行的三值判定器；五项核心在全部组合上的独立必要性 | 不影响现有结论，没有计划 |

<a id="restart"></a>
## 八、何时重新启动 FS

| 触发条件 | 处理方式 |
| --- | --- |
| 出现新的 RFC 解释依据 | 修订 HF 的解释集合 |
| SK 发现形式化执行无法合理对应规范 | 复核 HF 语义 |
| DELTA 无法提供现有接口要求的事实 | 优先调整接口 |
| 忠实、完整的事实被 SD 错误解释 | 评估 SD 2.3。冻结后：推送触发，见 [FS-VI-A](fs-vi-a.md) 与 [FS-VI-B](fs-vi-b.md) |
| 完整的事实仍无法区分安全意义不同的行为 | 评估 SD 3.0 |
| 缓存复用、多客户端、代理串联成为实际研究需求 | 按具体需求恢复相应义务。多客户端已由 DELTA-D1-A 触发，处理见 [FS-S12](fs-s12.md) |

修改底层定义时，按 [FS-V-D 的复核表](fs-v-d.md#four)处理。

**本轮证据与版本裁决**

按用户批准的裁决表核对本轮发现的每一类证据：

| 观察到的证据 | 出现在 | 决策 |
| --- | --- | --- |
| 可以消除的承诺依赖 | FS-V-A | 维持 SD 2.2 |
| 适配器覆盖不足 | FS-V-B：严格文法以外的请求 | 扩大适配器 |
| 适配器丢失事实 | FS-V-B：中间响应、方法相关的完整性 | 补充事实。补充后裁决一致（`FactO50.enough`、`FactWhole.closed_fixed`） |
| 登记不完整 | FS-V-C | 限制结论的证据强度 |
| 忠实的事实被冻结的读出错误解释 | 没有出现 | 不评估 SD 2.3 |
| 忠实保留全部事实仍无法区分 | 没有出现 | 不评估 SD 3.0 |

## 九、四个基本问题

- **获得了什么新的 HTTP 安全知识。** 合规与安全是两个独立的问题。在三个版本上，合规的通信都可以把响应交给错误的请求，只看连接上的内容也无法恰好判定。决定安全的是来源与使用；此外，HTTP/1.1 还取决于服务器中途关闭时响应对请求的方法是否完整，HTTP/3 代理还取决于转交与上游请求开始的先后。
- **适用范围。** HTTP/1.1、HTTP/2、HTTP/3 的标准模型与九种代理组合。一个代理，一条客户端连接，任意多条上游连接。不针对具体软件。
- **证据性质。** 写明定理名的结论由 Rocq 证明，没有公理。条文与定义的对应依靠人工审查与用户裁决。没有做实验。
- **可能直接改变结论的假设。** 登记是否忠实反映真实程序；条文的解释是否正确。前者影响所有用于实现的结论，后者影响执行域。

<a id="rework"></a>
## 十、评审整改（FS-F27 至 FS-F29）

评审中的编号是 FS-F25 至 FS-F27。FS-F25 与 FS-F26 已由 [FS-V-B](fs-v-b.md#rework) 使用，这里依次登记为 FS-F27 至 FS-F29。三项都只修改文档。

| 编号 | 评审编号 | 要求 | 处理 |
| --- | --- | --- | --- |
| FS-F27 | FS-F25 | 准确限定“一条响应” | 统一为每条 HTTP/1.1 连接至多一条；代理组合可以涉及多条连接上的候选响应。“两种错误”限定在 `Framed` 与相关生成事实已经正确时，并保留状态码对 CONNECT 的影响。见 [FS-V-D 第一、二节](fs-v-d.md)与入口文档 |
| FS-F28 | FS-F26 | 收紧“不再排除任何执行” | 只说不再需要 `FactBack.Cut_there`，并列出其余前提。见 [FS-V-D 第四节](fs-v-d.md#closed)与入口文档 |
| FS-F29 | FS-F27 | 修正本文的索引与证据边界 | 第一、二、三、六、七节各一处 |
