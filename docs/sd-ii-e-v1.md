# SD-II-E：Semantic Soundness I：SD 1.0 的独立安全意义（SD241–SD250）

本轮回答一个问题：fv-http 证明了一次 SD 1.0 违反时，安全研究人员能据此确信什么。形式上就是

$$\neg SD_{1.0}(e)\Rightarrow\neg S(e)\ ?$$

其中 $SD_{1.0}$ 是 PAIR 执行上的 `SCPair.SD10`（正形式 `SCPair.SD10pos`），$S$ 是独立于 SD 1.0 的安全保证。本轮不扩充联合执行模型，不新增安全维度，不做跨协议推广，只在已有的 PAIR 执行与 SD 1.0 观察（`HSDomain.pi`）上作答。

- 定义与证明：`theories/SSOrigin.v`。
- 登记：`evidence/sd-ii-e/soundness.json`；检查：`make check-sd-ii-e`。

**基线。** 本分支叠在 PR #628（SD-II-D，含 SDII-F17–F22 的整改）之上。判断由实施 agent 一人作出，没有第二人复核。见证中的后端都是字节上的抽象函数，不是任何实现的模型；没有在任何实现或真实环境中复现任何行为。SD 1.0 及其他冻结数据没有修改。

## 0. 结论

1. **对任意后端，SD 1.0 的违反不可靠。** SD 1.0 违反的三种读法（DA 的 `Hidden`、`Overread`、`DupRead`）各有一个执行：读法成立、SD 1.0 不成立，而三项独立保证全部成立（`hidden_safe`、`overread_safe`、`dupread_safe`）。所以“SD 1.0 被违反”本身不能推出“后端处理了客户端没有发出的请求”或“一个请求被处理了两次”。
2. **在一个只约束读取器的条件下，SD 1.0 的违反可靠（命题 A 的条件性肯定）。** `ConsHonest W be`：后端在 `W` 的一个写出的起点报告了这个写出的请求时，它恰好消费了这个写出。`cons_sound`：在 `ConsHonest` 下，`IsoSafe`（按序、原样处理发出的请求，可以中途停止）推出 SD 1.0，而且最后一次读取完整；逆否形式 `cons_violation`：在 `ConsHonest` 的读取器上，SD 1.0 的违反就是 `IsoSafe` 的违反。`cons_needed`：三个见证的后端都不满足 `ConsHonest`，所以这个条件不能去掉。
3. **命题 C 成立：`R1Exact` 比独立保证所需的更强。** `early_stop`：读取器在最后一个请求结束前一字节停止，`IsoSafe` 与 SD 1.0 成立，`R1Exact` 不成立。所以 `R1Exact` 多出来的“最后一次读取完整”不保护 `IsoSafe`；它适合作为协议正确性性质。在 `ConsHonest` 下三者一致（`cons_r1exact`）。
4. **命题 B（观察）**：本轮的定理都在 `pi` 上陈述。`overread_safe` 说明 `pi` 记录的是**消费**，不是**处理**：`be_close` 关闭时丢弃的字节被计入它的读取，所以出现 `Overread`，而这些字节没有作为任何请求被处理。HS 的 `HSObs.keep_yes_observation_artifact` 是另一种情形：观察映射本身与执行不一致（第 5 节）。
5. **SD250 建议（待评审）：限制并拆分。** SD 1.0 保留为边界正确性性质；把它作为安全违反的证据时，必须同时给出读取器满足 `ConsHonest`（或更强的 `faithful_on`）；`Exclusive`（`DupRead`）一条单独列出：本轮的见证由零长度读取产生，在格式良好的 HTTP/1.1 读取器上它为空（第 7 节）。

## 1. 已有可靠性结论的审查（SD241）

| 来源 | 结论 | 是否是独立可靠性 |
| --- | --- | --- |
| SD 1.0（`SDCore.ChainSmuggling`、`SDAudit.BoundaryViolation`） | 定义：`~ HopSI \/ ~ Exclusive` | 定义本身，不涉及独立标准 |
| DA（`DAExternal`） | 文献读法 `Hidden`、`Overread`、`DupRead` 与 `BoundaryViolation` 的必要性、充分性、穷尽与独立（DA66、DA67、DA74、DA75） | 读法与 SD 1.0 定义在同一组载体记录（锚点、足迹）上，是同一边界概念的改写，不是独立的安全标准 |
| SC（`SCPair`、`SCChar`） | `SD_pair`（内容前缀）与 SD 1.0 不可比较（`sdpair_sd10_incomparable`）；`core_both`：忠实读取器同时满足两者；`sd10_aligned`：SD 1.0 在 `pi` 上就是 `Aligned` | `SD_pair` 是内容层的、与边界无关的性质；`sdpair_not_sd10` 已给出一个“SD 1.0 违反而内容前缀成立”的执行，但没有给出任何“独立性质推出 SD 1.0”的条件 |
| HS（`HSObs`） | `keep_yes_observation_artifact`：同一状态的两种观察给出不同的 SD 1.0 结论 | 关于观察的忠实性，不是关于独立标准 |

所以在本轮之前，没有形如“在条件 $C$ 下 $S\Rightarrow SD_{1.0}$”（等价于 $C\land\neg SD_{1.0}\Rightarrow\neg S$）的定理。`core_both` 是两者的共同充分条件，不是两者之间的蕴含。

## 2. 独立的请求来源保证（SD242）

从后端的处理职责出发，只用后端**处理**的请求（方法、目标、内容，`Refine.observed`）与客户端**发出**的请求（`Refine.forwarded`）陈述，不出现字节位置、锚点、足迹、`Owns`、`HopSI` 或 `Exclusive`：

| 保证 | 定义 | 依据 |
| --- | --- | --- |
| `OriginSafe` | 后端处理的每个请求都是客户端发出的某个请求，内容相同 | RFC 9112 §11.2：不能有对发送方“隐藏”的请求 |
| `UniqueSafe` | 有一个单射把后端处理的请求对应到内容相同的发出的请求：没有一个发出的请求被处理两次 | 处理的唯一性 |
| `IsoSafe` | 后端按序、原样处理发出的请求，可以在任意处停止（拒绝、关闭）：处理第 $j$ 个请求不吸收、不混入别的请求 | RFC 9112 §9.3：一条连接上的请求按序处理 |

`iso_pairx`：`IsoSafe` 就是 SC 的 `PairX`；`iso_origin`、`iso_unique`：它推出另外两项。检查脚本核对这三个定义的正文不含 `Owns`、`HopSI`、`Exclusive`、`StructIntegrity`、`pi`。

这些保证只说内容与次序。它们不说请求的字节属于谁：两个内容相同的请求无法区分，这是本轮刻意的选择，因为安全后果只取决于后端处理了什么。

## 3. 三种读法是否必然违反独立保证（SD243–SD245）

| 读法 | 见证 | 执行 | 结果 |
| --- | --- | --- | --- |
| `Hidden`（SD243） | `hidden_safe` | 两个相同的 GET；第一次读取在第一个请求结束前一字节停止，第二次读取从那里开始，报告的仍是 GET | `Hidden` 成立，SD 1.0 不成立，`IsoSafe` 成立 |
| `Overread`（SD244） | `overread_safe` | SC 的 `be_close`：回答第一个请求后关闭，消费了第二个请求的字节而没有处理它 | `Overread` 成立，SD 1.0 不成立，`IsoSafe` 成立 |
| `DupRead`（SD245） | `dupread_safe` | 后端两次读取都不消费字节，两次都从第一个写出开始 | `DupRead` 成立，SD 1.0 不成立，`IsoSafe` 成立 |

三种读法都不必然违反 `OriginSafe`、`UniqueSafe` 或 `IsoSafe`。原因各不相同：`Hidden` 的见证中读取的内容碰巧与发出的请求相同；`Overread` 的见证中多消费的字节被丢弃而没有被处理；`DupRead` 的见证用了零长度的读取（相继读取的起点相同）。

**条件性肯定。** `cons_sound` 用归纳证明：在 `ConsHonest` 下，若后端处理的是发出请求的前缀，那么每次读取都恰好消费对应的写出，读取的终点就是写出终点的前缀（`cons_prefix`），于是由 `H1Exact.prefix_aligned` 与 `SCChar.sd10_aligned` 得到 SD 1.0 与 `Full`。`ConsHonest` 对报告了别的请求的读取不作任何要求，也不提 SD 1.0 的任何条款；每个 `faithful_on` 的读取器都满足它（`faithful_cons`）。

所以研究人员能确信的是：**如果读取器满足 `ConsHonest`，一次 SD 1.0 违反意味着后端没有按序原样处理客户端发出的请求**（它处理了一个内容不同的请求，或者处理的请求多于发出的请求）。对不满足 `ConsHonest` 的读取器，SD 1.0 违反只说明读取的边界与写出的边界不一致。

## 4. 违反与观察（SD246）

| 情形 | 定理 | 说明 |
| --- | --- | --- |
| 消费与处理 | `overread_safe` | `pi` 忠实于读取器函数（读取器确实消费了这些字节），但把关闭时丢弃的字节算进了读取；SD 1.0 的 `Overread` 在这里是消费的事实，不是处理的事实 |
| 观察映射与执行不一致 | `HSObs.keep_yes_observation_artifact` | 同一状态，`kpi` 观察给出 `~ HopSI`，忠实观察 `opi` 给出 `HopSI` 与 `Exclusive`；`Contiguous` 时两者一致（`HSObs.opi_kpi_of_contiguous`） |

命题 B 的形式：`FaithfulObservation(e) ∧ ¬SD(Obs(e)) ⇒ ¬S(e)`。本轮的回答是：忠实观察是必要的（HS 的结果），但不充分（`overread_safe` 中观察是忠实的，结论仍不可靠）；`cons_violation` 在 `pi` 上成立，因为 PAIR 执行中读取是相继的，`pi` 的足迹就是读取器的消费。

## 5. SD 1.0 与 R1Exact（SD247）

| 定理 | 内容 |
| --- | --- |
| `H1Exact.exact_iff`、`H1Exact.pi_r1exact` | 相继读取上 `R1Exact` ⟺ SD 1.0 ∧ `Full` |
| `early_stop` | 命题 C：`IsoSafe` ∧ SD 1.0 ∧ ¬`R1Exact` |
| `cons_r1exact` | 在 `ConsHonest` 下，`IsoSafe` 推出 `R1Exact` |

`Full` 保护的不是 `IsoSafe`：最后一个请求被按原样处理，只是读取器没有消费它的最后一个字节。所以精确前缀适合作为协议正确性性质（读取器读完了它处理的消息），不应作为安全违反的判据。SD-II-D 的 `h1_transport` 在其执行域上给出 `R1Exact`，这是那个执行域的性质，不影响这里的判断。

## 6. 正常行为对照与历史核对（SD248、SD249）

| 正常行为 | 定理 | SD 1.0 | `IsoSafe` | 判断 |
| --- | --- | --- | --- | --- |
| 回答后关闭并丢弃剩余字节 | `overread_safe`（`SCPair.sdpair_not_sd10`） | 违反 | 成立 | SD 1.0 过强 |
| 读完最后一个请求前停止 | `early_stop` | 成立 | 成立 | `R1Exact` 过强 |
| 只执行适用检查的前端 | `H1Joint.sel_control`（SD-II-D） | — | — | R6 过强，SD-II-F |

历史核对：`be_close` 是 SC 已有的关闭模型（`Expect.be_eclose`），对应 RFC 9112 §9.6 允许的“回答后关闭”；`hidden_safe` 与 `dupread_safe` 的后端是抽象函数，不对应任何已知实现，只说明 SD 1.0 的定义允许这样的执行。没有与历史漏洞报告逐一核对；本轮已证明的独立安全后果只有 `cons_violation` 一条，它说的是 `IsoSafe` 被违反，没有说任何具体攻击。

## 7. SD 1.0 的裁决建议（SD250）

建议**限制并拆分**，待评审：

1. 保留 SD 1.0 的定义与冻结数据不变，把它定位为**边界正确性**性质。
2. 把 SD 1.0 的违反作为安全证据时，附上读取器的 `ConsHonest`（或 `faithful_on`）证明；此时它推出 `IsoSafe` 被违反（`cons_violation`）。
3. 拆出 `Exclusive`：它对应的 `DupRead` 在本轮的见证中由零长度读取产生，在格式良好的 HTTP/1.1 读取器上为空（`SDConsolidate.h1_exclusive`），本轮没有找到它的独立安全依据。“`pi` 上的 `DupRead` 只能由零长度读取产生”是一个未证明的猜想。
4. `R1Exact` 作为协议正确性候选保留，不进入安全定义（命题 C）。

R3、R6、R7 的完整可靠性研究留给 SD-II-F。独立标准草案：R3 对应“前端的决定所依据的请求含义就是后端执行的请求含义”；R6 对应“后端执行的每个请求都有有效的授权依据”（不要求逐个检查）；R7 对应“客户端收到的每个响应都是对它发出的那个请求的回答”。

## 8. 局限

- 判断由一人作出；见证都是小的抽象执行。
- 只有一跳、一条连接的 PAIR 执行与 `pi` 观察；没有中间代理、HTTP/2 或多连接。
- 独立保证只看内容与次序，内容相同的请求无法区分；所以“处理了别人的请求字节”在内容相同时不会被看作违反。这是选择，不是证明的结论。
- `ConsHonest` 是充分条件；没有证明它是使 SD 1.0 可靠的最弱条件。
- 没有证明任何具体实现满足 `ConsHonest`，只证明了 `faithful_on` 推出它；已有的 nginx、HAProxy 等忠实性结论可以由此接入，这一步没有在本轮做。
