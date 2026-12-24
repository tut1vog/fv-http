# SD-II-E：Semantic Soundness I：SD 1.0 的独立安全意义（SD241–SD250）

本轮回答一个问题：fv-http 证明了一次 SD 1.0 违反时，安全研究人员能据此确信什么。形式上就是

$$\neg SD_{1.0}(e)\Rightarrow\neg S(e)\ ?$$

其中 $SD_{1.0}$ 是 PAIR 执行上的 `SCPair.SD10`（正形式 `SCPair.SD10pos`），$S$ 是独立于 SD 1.0 的安全保证。本轮不扩充联合执行模型，不新增安全维度，不做跨协议推广，只在已有的 PAIR 执行与 SD 1.0 观察（`HSDomain.pi`）上作答。

- 定义与证明：`theories/SSOrigin.v`。
- 登记：`evidence/sd-ii-e/soundness.json`；检查：`make check-sd-ii-e`。

**基线。** 本分支叠在 PR #628（SD-II-D）之上。判断由实施 agent 一人作出，没有第二人复核。见证中的后端都是字节上的抽象函数，不是任何实现的模型；没有在任何实现或真实环境中复现任何行为。SD 1.0 及其他冻结数据没有修改。

**评审与整改。** 首轮评审（评审版本 `58415c2`）批准 SD250 的“限制并拆分”（第 7 节），并要求 SDII-F25–F29 五项整改（第 9 节）。本版是整改后的版本。

## 0. 结论

本轮的三个独立保证都是**内容观察层面**的：它们只看后端处理的请求的方法、目标、内容（`Refine.obs`），不看请求身份、所属客户端、授权上下文或来源事件（SDII-F25）。以下结论都只在这一层成立，记作 $S_{\mathrm{content}}$；基于处理事件身份的来源保证 $S_{\mathrm{origin}}$ 是 SD-II-F 的任务。

1. **对任意后端，SD 1.0 的违反不能推出内容层面的违反：** $\neg SD_{1.0}\not\Rightarrow\neg S_{\mathrm{content}}$。SD 1.0 违反的三种读法（DA 的 `Hidden`、`Overread`、`DupRead`）各有一个执行：读法成立、SD 1.0 不成立，而 `IsoSafe`（从而三项内容保证）成立（`hidden_safe`、`overread_safe`、`dupread_safe`）。这只说明内容观察区分不了这些情形，**不**说明真实的处理来源是安全的。
2. **在一个只约束读取器的条件下，SD 1.0 的违反推出内容层面的违反（命题 A，单向）。** `ConsHonest W be`：后端在 `W` 的一个写出的起点报告了这个写出的请求时，它恰好消费了这个写出。`cons_sound`：`ConsHonest` ∧ 写出属于 `W` ∧ `IsoSafe` ⇒ SD 1.0 ∧ `Full`；逆否形式 `cons_violation`：`ConsHonest` ∧ 写出属于 `W` ∧ ¬SD 1.0 ⇒ ¬`IsoSafe`。这是单向蕴含，不是等价（SDII-F29）。
3. **这个条件可以被触发（SDII-F26）。** `cons_nontrivial`：`be_greedy` 按 RFC 解析器分帧，后面还有字节时再多读一个字节进内容。它在 `qw_ok` 上满足 `ConsHonest`，不是忠实读取器（`greedy_not_faithful`，所以不在 `SCPair.core_both` 的范围内），并且在两个合规的 GET 上违反 SD 1.0。所以 `cons_violation` 的前提有非平凡实例。`cons_needed` 只说明三个见证的后端不满足 `ConsHonest`，不说明 `ConsHonest` 是必要条件。
4. **命题 C 成立：`R1Exact` 不是 `IsoSafe` 的必要条件。** `early_stop`：抽象读取器在最后一个请求结束前一字节停止，`IsoSafe` 与 SD 1.0 成立，`R1Exact` 不成立。这个读取器没有被证明是 RFC 合法的执行（SDII-F28）。在 `ConsHonest` 下 `IsoSafe` 推出 `R1Exact`（`cons_r1exact`）；反方向（`ConsHonest` ∧ `R1Exact` ⇒ `IsoSafe`）没有证明。
5. **命题 B 仍然开放（SDII-F27）。** `overread_safe` 说明忠实记录消费仍可能不反映处理；`HSObs.keep_yes_observation_artifact` 说明不同观察映射对同一执行可以给出不同判定。两者没有在同一执行域中建立 `FaithfulObservation ∧ ¬SD(Obs e) ⇒ ¬IsoSafe` 的对应。
6. **SD250 已裁决：保留、限制、拆分**（第 7 节）。

## 1. 已有可靠性结论的审查（SD241）

| 来源 | 结论 | 是否是独立可靠性 |
| --- | --- | --- |
| SD 1.0（`SDCore.ChainSmuggling`、`SDAudit.BoundaryViolation`） | 定义：`~ HopSI \/ ~ Exclusive` | 定义本身，不涉及独立标准 |
| DA（`DAExternal`） | 文献读法 `Hidden`、`Overread`、`DupRead` 与 `BoundaryViolation` 的必要性、充分性、穷尽与独立（DA66、DA67、DA74、DA75） | 读法与 SD 1.0 定义在同一组载体记录（锚点、足迹）上，是同一边界概念的改写，不是独立的安全标准 |
| SC（`SCPair`、`SCChar`） | `SD_pair`（内容前缀）与 SD 1.0 不可比较（`sdpair_sd10_incomparable`）；`core_both`：忠实读取器同时满足两者；`sd10_aligned`：SD 1.0 在 `pi` 上就是 `Aligned` | `SD_pair` 是内容层的、与边界无关的性质；`sdpair_not_sd10` 已给出一个“SD 1.0 违反而内容前缀成立”的执行，但没有给出任何“独立性质推出 SD 1.0”的条件 |
| HS（`HSObs`） | `keep_yes_observation_artifact`：同一状态的两种观察给出不同的 SD 1.0 结论 | 关于观察的忠实性，不是关于独立标准 |

所以在本轮之前，没有形如“在条件 $C$ 下 $S\Rightarrow SD_{1.0}$”（等价于 $C\land\neg SD_{1.0}\Rightarrow\neg S$）的定理。`core_both` 是两者的共同充分条件，不是两者之间的蕴含。

## 2. 内容观察层面的独立保证（SD242）

只用后端**处理**的请求的观察内容（方法、目标、内容，`Refine.observed`）与客户端**发出**的请求的观察内容（`Refine.forwarded`）陈述，不出现字节位置、锚点、足迹、`Owns`、`HopSI` 或 `Exclusive`：

| 保证 | 实际保证 |
| --- | --- |
| `OriginSafe` | 每个处理请求的观察内容都能在发送列表中找到 |
| `UniqueSafe` | 处理请求与发送请求之间有保持观察内容的单射 |
| `IsoSafe` | 处理请求的观察序列是发送序列的前缀（可以在任意处停止：拒绝、关闭） |

`iso_pairx`：`IsoSafe` 就是 SC 的 `PairX`；`iso_origin`、`iso_unique`：它推出另外两项。检查脚本核对这三个定义的正文不含 `Owns`、`HopSI`、`Exclusive`、`StructIntegrity`、`pi`。

**范围（SDII-F25）。** `Refine.obs` 是 `(bytes * bytes * bytes)`，没有请求身份、所属客户端、授权上下文、来源事件，也没有完整的字段语义。发送事件 $[A_1,A_2]$ 且 $obs(A_1)=obs(A_2)$ 时，仅凭处理后的观察序列无法区分一一处理与重复使用同一来源。所以 `OriginSafe` 这个 Rocq 名字指的是内容层面的来源，不是真实事件来源的安全；“处理了哪一次请求”是否有独立的安全意义，本轮没有回答（SD-II-F 的命题 D）。

**RFC 依据（SDII-F28）。** RFC 9112 §9.3.2 允许服务器并行处理使用安全方法的流水线请求，同时要求响应按请求接收的次序发送。所以要区分请求的接收次序、解析与提交次序、实际执行次序和响应发送次序。`IsoSafe` 是对**请求读取（解析与提交）序列**的内容保持要求：后端读出的请求序列是发出序列的前缀。它不要求服务器按同样的次序执行应用操作。

## 3. 三种读法与内容保证（SD243–SD245）

| 读法 | 见证 | 执行 | 结果 |
| --- | --- | --- | --- |
| `Hidden`（SD243） | `hidden_safe` | 两个相同的 GET；第一次读取在第一个请求结束前一字节停止，第二次读取从那里开始，报告的仍是 GET | `Hidden` 成立，SD 1.0 不成立，`IsoSafe` 成立 |
| `Overread`（SD244） | `overread_safe` | SC 的 `be_close`：回答第一个请求后关闭，消费了第二个请求的字节而没有处理它 | `Overread` 成立，SD 1.0 不成立，`IsoSafe` 成立 |
| `DupRead`（SD245） | `dupread_safe` | 后端两次读取都不消费字节，两次都从第一个写出开始 | `DupRead` 成立，SD 1.0 不成立，`IsoSafe` 成立 |

三种读法都不必然违反内容层面的三项保证。原因各不相同：`Hidden` 的见证中读取的内容碰巧与发出的请求相同；`Overread` 的见证中多消费的字节被丢弃而没有被处理；`DupRead` 的见证用了零长度的读取（相继读取的起点相同）。`hidden_safe` 与 `dupread_safe` 都依赖两个内容相同的请求：在内容层面它们无法区分，所以这两个见证正是 SDII-F25 所说需要谨慎解释的情形。

**条件性结论。** `cons_sound` 用归纳证明：在 `ConsHonest` 下，若后端处理的观察序列是发出序列的前缀，那么每次读取都恰好消费对应的写出，读取的终点就是写出终点的前缀（`cons_prefix`），于是由 `H1Exact.prefix_aligned` 与 `SCChar.sd10_aligned` 得到 SD 1.0 与 `Full`。`ConsHonest` 对报告了别的请求的读取不作任何要求，也不提 SD 1.0 的任何条款；每个 `faithful_on` 的读取器都满足它（`faithful_cons`），`be_greedy` 这样不忠实的读取器也可以满足它（`cons_nontrivial`）。

所以研究人员能确信的是：**如果读取器满足 `ConsHonest` 而且写出属于相应的类，一次 SD 1.0 违反意味着后端读出的观察序列不是发出序列的前缀**（它读出了一个内容不同的请求，或者读出的请求多于发出的请求）。对一般的读取器，SD 1.0 违反只说明读取的边界与写出的边界不一致。

## 4. 违反与观察（SD246）

| 情形 | 定理 | 说明 |
| --- | --- | --- |
| 消费与处理 | `overread_safe` | `pi` 忠实于读取器函数（读取器确实消费了这些字节），但把关闭时丢弃的字节算进了读取；SD 1.0 的 `Overread` 在这里是消费的事实，不是处理的事实 |
| 观察映射与执行不一致 | `HSObs.keep_yes_observation_artifact` | 同一状态，`kpi` 观察给出 `~ HopSI`，忠实观察 `opi` 给出 `HopSI` 与 `Exclusive`；`Contiguous` 时两者一致（`HSObs.opi_kpi_of_contiguous`） |

命题 B 的形式是 `FaithfulObservation(e) ∧ ¬SD(Obs(e)) ⇒ ¬IsoSafe(e)`。状态是 **OPEN**（SDII-F27）：上面两个结果分别说明忠实记录消费仍可能不反映处理内容，以及不同观察映射可以对同一执行给出不同判定，但没有在同一执行域中建立这条对应。`cons_violation` 是在 `pi` 上陈述的；PAIR 执行中读取是相继的，`pi` 的足迹就是读取器的消费，但这不构成命题 B 的证明。

## 5. SD 1.0 与 R1Exact（SD247）

| 定理 | 内容 |
| --- | --- |
| `H1Exact.exact_iff`、`H1Exact.pi_r1exact` | 相继读取上 `R1Exact` ⟺ SD 1.0 ∧ `Full` |
| `early_stop` | 命题 C：`IsoSafe` ∧ SD 1.0 ∧ ¬`R1Exact` |
| `cons_r1exact` | `ConsHonest` ∧ 写出属于 `W` ∧ `IsoSafe` ⇒ `R1Exact`（单向；反方向未证明） |

`Full` 不是 `IsoSafe` 的必要条件：在 `early_stop` 中最后一个请求的观察内容被原样读出，只是读取器没有消费它的最后一个字节。`early_stop` 的读取器是抽象函数，没有证明它属于 RFC 合法的执行（SDII-F28），所以它说明的是两个定义之间的关系，不是一个已确认的正常 HTTP 行为。`R1Exact` 降为协议正确性候选（第 7 节）。

## 6. 正常行为对照与历史核对（SD248、SD249）

| 行为 | 定理 | 是否已确认为正常 HTTP 行为 | SD 1.0 | `IsoSafe` | 判断 |
| --- | --- | --- | --- | --- | --- |
| 回答后关闭并丢弃剩余字节 | `overread_safe`（`SCPair.sdpair_not_sd10`） | 是：SC 的关闭模型 `Expect.be_eclose`，RFC 9112 §9.6 允许回答后关闭 | 违反 | 成立 | SD 1.0 作为内容违反的判据过强 |
| 读完最后一个请求前停止 | `early_stop` | 否：抽象读取器 | 成立 | 成立 | `R1Exact` 不是 `IsoSafe` 的必要条件 |
| 多读一字节进内容 | `cons_nontrivial` | 否：抽象读取器，按 RFC 分帧后多读 | 违反 | 不成立 | `ConsHonest` 下的违反 |
| 只执行适用检查的前端 | `H1Joint.sel_control`（SD-II-D） | — | — | — | R6 可能过强，SD-II-F |

历史核对：`hidden_safe` 与 `dupread_safe` 的后端是抽象函数，不对应任何已知实现，只说明 SD 1.0 的定义允许这样的执行。没有与历史漏洞报告逐一核对；本轮已证明的内容层面的安全后果只有 `cons_violation` 一条，它说的是 `IsoSafe` 被违反，没有说任何具体攻击。

## 7. SD250 裁决（已批准）

研究负责人的裁决（PR #631 评审）：保留 SD 1.0 的冻结定义，限制其安全解释，拆分其组成性质，不再把 SD 1.0 整体作为 HTTP 安全违反的充分判据。拆分是研究定位和安全解释上的拆分：不修改 SD 1.0 的已有定义，不破坏冻结指纹，不要求 HS、SC、TD 重新证明已有定理。

| 性质 | 裁决 | 今后定位 |
| --- | --- | --- |
| SD 1.0 | 保留冻结 | 请求边界结构完整性 |
| `HopSI` | 保留 | 单跳消息归属的结构要求 |
| `Exclusive` | 独立拆出 | 提交锚点排他性 |
| `Hidden` | 保留 | 无对应写方起点的结构异常 |
| `Overread` | 保留 | 超出写方足迹的结构异常 |
| `DupRead` | 保留并单独评价 | 重复起点的结构异常 |
| `R1Exact` | 降为协议正确性候选 | 精确消费与顺序保持 |
| `ConsHonest` | 保留候选 | 边界判断与内容保证之间的充分条件 |
| `IsoSafe` | 保留候选 | 请求观察内容及顺序完整性 |

**SD 1.0 的使用规则。**

- 可以直接声称：在指定执行域和观察映射下，该执行违反了 SD 1.0 定义的请求边界完整性。
- 需要条件才能声称：该执行违反了后端请求观察序列的内容前缀完整性。可以引用 `cons_violation`，但必须证明它的条件，或者给出其他独立的推导。
- 目前不能直接声称：后端执行了客户端从未发出的请求；请求被重复处理；不同用户的请求发生混合；安全授权遭到破坏；真实系统存在有安全影响的请求走私漏洞。这些结论各需要自己的语义证据。

## 8. 局限

- 判断由一人作出；见证都是小的抽象执行。
- 只有一跳、一条连接的 PAIR 执行与 `pi` 观察；没有中间代理、HTTP/2 或多连接。
- 独立保证只在内容观察层面，内容相同的请求无法区分；真实来源与处理完整性没有建立（SD-II-F）。
- `ConsHonest` 是充分条件，不是已证明的必要条件；`cons_nontrivial` 的读取器是抽象函数，没有证明任何具体实现满足 `ConsHonest`，只证明了 `faithful_on` 推出它。
- 命题 B 开放。

## 9. SDII-F25–F29 整改记录

| 整改项 | 处理 | 位置 |
| --- | --- | --- |
| F25 内容层面的保证 | 保留三个定义及证明；报告、登记与入口摘要限定为内容观察层面；删除“安全后果只取决于后端处理了什么”；事件身份的来源保证登记为 SD-II-F 的任务 | 第 0、2、3 节 |
| F26 `ConsHonest` 的非平凡适用性 | `cons_nontrivial`、`greedy_cons`、`greedy_not_faithful`：一个不忠实的、`ConsHonest` 的读取器在合规写出上违反 SD 1.0；`cons_needed` 不再表述为必要性 | 第 0、3 节 |
| F27 命题 B | 登记改为 OPEN；保留已有分析 | 第 4 节 |
| F28 RFC 依据 | 区分接收、解析与提交、执行、响应发送四种次序；`IsoSafe` 是读取序列的要求；`early_stop` 不列为已确认的正常行为 | 第 2、5、6 节 |
| F29 过强的表述 | “三者一致”改为单向蕴含；“SD 违反就是 `IsoSafe` 违反”改为单向蕴含 | 第 0、3、5 节 |
