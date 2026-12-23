# TD-Σ v0.6：TD-L2-I 第一份历史解释报告

本轮只做一项公开主张：L2-1，来源 SRC-K2022（EVAL 主张 CL-033，类 HC-05）。要回答的问题是：对这项主张，TD-Σ 究竟解释了什么，哪些事实有独立依据，哪些是数学推论，哪些只是假设。不接触封存评价材料，不重新计算历史评分，HC-05 的 H1–H5 不变。

登记在 [`evidence/td-sigma/v06.json`](../evidence/td-sigma/v06.json)，由 `make check-td-sigma` 检查；事实编号到 EVAL 编号的对应只在 [`historical-correspondence.json`](../evidence/td-sigma/historical-correspondence.json) 的 `l2_traces`（Σ-P1）。新定理在 [`theories/TSL2.v`](../theories/TSL2.v)（CI 检查，不含公理）与 [`implementations/td-sigma/TSL2Link.v`](../implementations/td-sigma/TSL2Link.v)（本地 `scripts/check-td-sigma-iv.sh`）。

**简短回答。**

- **解释了什么：** 主张的后果（P3：内容成为下一个请求的开头）与合规性的意义（P4）。在登记的条件下，后果成立，而且恰好依赖后端是否跳过这一请求的内容（MC-1，充要）。
- **哪些事实有独立依据：** 主张自己的事实（FA-1a–FA-3）与主张同源；其中描述后端的片段 FA-1b 很可能是作者从结果推断的。其他来源的五条事实（FA-4–FA-8）说的是别的系统或别的请求，只支持附加条件，不独立证明后果。
- **哪些是数学推论：** MC-1–MC-10，其中 MC-1、MC-2、MC-4、MC-8、MC-9、MC-10 是本轮新证明的。
- **哪些只是假设：** 后端忽略 Content-Length 是从同源事实接受的（AS6-1）；前端是 nginx 是为存在性主张选的实例（AS6-2）；载荷是特例（AS6-3）；连接、发送与传输是前提（AS6-4）；nginx 读方给出的输入是手写模型（AS6-5）。

**解释等级：** L2-1 为 `CONDITIONAL_EXPLANATION`（之前 `MODEL_EXPLANATION`）。P3、P4 在模型内由 F ∧ C 推出，五项条件都做了五项审查，并有模型层的联合见证（joint）；C-BACK、C-INPUT、C-PAYLOAD、C-CONN 的依据只是部分的，四项条件改变了范围，都如实登记。这是 TD 内部的等级，JDC 的正式准入另见 jdc。这一升级只针对 L2-1 这一项主张，HC-05 的 H1–H5 不变。主张的后果在模型中成立，而且恰好依赖后端是否跳过这一请求的内容；这不证明任何真实部署发生过或会发生。

## 五个核心问题（TD-L2 标准）

- **TD-Q1：本轮产生或实质改善了哪个具体候选理论？** TD-Σ 对 CL.0 的解释（theories/TSL2.v）：前提从过宽的 cl0_all 收紧为“后端跳过这一请求的内容”，并证明它是充要条件；前端字节接到 nginx 的 C 合同（TSL2Link）。
- **TD-Q2：本轮对已有历史研究的形式化解释获得了什么新证据？** 第一份逐项的 L2 报告：L2-1 的后果部分（P3、P4）是条件解释，五项附加条件都做了五项审查，有模型层的联合见证；FA-2、FA-3 有了证明过的形式对应（MC-2、MC-4、MC-9）。
- **TD-Q3：相比上一版本，哪些解释结论获得了更强的独立依据？** AS6-1 从过近似变为恰好需要的前提；AS6-2 从手写模型变为有条件的 C 合同。AS6-3 下调为特例。“独立”只到实现与证明一侧：L2-1 的事实依据仍然同源。
- **TD-Q4：哪些结论仍然只是描述、条件性解释或未经验证的假说？** P1、P2 是接受的前提，P2 的机制同源；P3、P4 是条件解释，不是独立解释；OP-1–OP-6 未决；HC-05 的其他主张没有逐项审查。
- **TD-Q5：本轮新增数学工作解决了哪个实际存在的必要依赖？** 判断 L2-1 的解释等级需要知道：后果依赖过宽的 cl0_all，还是只依赖后端忽略这一请求的 Content-Length；前端字节是否只有手写模型。MC-1 回答前者（充要），CX-1 回答后者（有条件）。

## 评审整改（TDL2-F01–TDL2-F04）

| 编号 | 改动 | 依据 |
|---|---|---|
| TDL2-F01 | FA-1 拆成前端、后端、结果三个片段；结果片段 FA-1c 只作评价目标；登记后端片段很可能由结果推断，拆分不带来独立性 | `evidence/td-sigma/historical-correspondence.json` |
| TDL2-F02 | AS6-5 由新条件 C-INPUT 审查；联合可满足性由 TSL2Link.joint_model 给出，限定在模型层，真实 C 执行的存在性没有建立 | `TSL2Link.joint_model` |
| TDL2-F03 | MC-3 与 P4 的文字限定在固定输入、正文与剩余字节；MC-4（关系语义）与 MC-9（执行观察）分开；CX-1 分开 TSL2Link 自身的规格层证明与外部 VST 合同 | `Kettle.cl0_needs_a_deviation`、`TSL2.kw_valid_sp` |
| TDL2-F04 | 检查器：每项假设都有条件审查；评价目标不作前提；条件解释要有联合可满足性登记；整体等级与分项一致；CHANGED 只用于 SCOPE。各有回归测试 | `scripts/check-td-sigma.py`、`scripts/test_check_td_sigma.py` |

## 目标

| 目标 | 状态 | 内容 | 依据 |
|---|---|---|---|
| GA | DONE | 第一份完整的 L2 解释报告：一项公开主张（L2-1，来源 SRC-K2022 的 CL.0 主张）逐项列出历史主张、独立事实、建模假设、数学结论、事实对应、未决部分与解释等级 | `docs/td-sigma-v0.6.md`、`theories/TSL2.v` |
| GB | DONE | 这项主张用到的局部理论结论按原生形式登记（NC-1–NC-5），逐项判断语义、适用条件、依赖关系是否保留，哪些损失只来自评价接口 | `TSL2.cl0_iff_skip`、`BodyDev.pair_ngx_xspec` |
| GC | DONE | 只接入一处：nginx 前端写出的字节接到 C 合同（CX-1），强化 AS6-2 与依赖它的 MC-1；HS 与 IV 的读方定理没有接入，理由见 not_connected | `TSL2Link.cl0_c`、`BridgeProxyRequest.create_request_bridge` |

## 1. 历史主张

L2-1（SRC-K2022，量词 `exists`）：后端忽略 Content-Length，前端转发的内容成为下一个请求的开头（CL.0）；请求本身合规。

为什么选它：HC-05 是四项模型解释中唯一有现象达到 EVAL L3 的一类，已有完整的机制见证；主张的三条事实出自同一份公开研究，另有两份来源记录了同一机制的其他实例，可以审计哪些部分有跨来源依据。

| 部分 | 内容 |
|---|---|
| P1 | 前端按 Content-Length 确定内容并转发 |
| P2 | 后端忽略 Content-Length（等于把它当作 0） |
| P3 | 内容成为下一个请求的开头 |
| P4 | 请求本身合规 |

## 2. 事实

| 编号 | 来源 | 作用 | 用法 | 与主张同源 | 内容 | 对应部分 |
|---|---|---|---|---|---|---|
| FA-1a | SRC-K2022 | mechanism | PREMISE | 是 | 前端使用 Content-Length（FA-1 的前端片段） | P1 |
| FA-1b | SRC-K2022 | mechanism | PREMISE | 是 | 后端完全忽略 Content-Length（FA-1 的后端片段） | P2 |
| FA-1c | SRC-K2022 | outcome | TARGET | 是 | 后端把内容当作第二个请求方法的开头（FA-1 的结果片段） | P3 |
| FA-2 | SRC-K2022 | context | CONTEXT | 是 | 忽略 Content-Length 等于把它当作 0 | P2 |
| FA-3 | SRC-K2022 | context | TARGET | 是 | 触发它的是完全合规的请求 | P4 |
| FA-4 | SRC-TOPCUOGLU2025 | mechanism | PREMISE | 否 | nginx 处理带内容的 GET，并在转发的请求中带上内容 | P1 |
| FA-5 | SRC-TOPCUOGLU2025 | mechanism | PREMISE | 否 | 后端（另一实现）不读取这段内容 | P2 |
| FA-6 | SRC-TOPCUOGLU2025 | outcome | CONTEXT | 否 | 在持久连接上，这一差异可以导致请求走私 | P3 |
| FA-7 | SRC-TREQS | mechanism | PREMISE | 否 | 一个实现对某一方法（TRACE）忽略请求内容，其他实现不忽略 | P2 |
| FA-8 | SRC-TREQS | mechanism | PREMISE | 否 | 入口解析并转发请求内容 | P1 |

FA-1b：原文写的是后端“evidently”忽略它：后端行为是作者从观察到的结果推断的，不是对后端的独立观察。所以拆开这句话并不带来事实独立性，FA-1b 仍是同源、条件性的机制假设。

FA 编号到 EVAL 事实编号的对应只登记在 historical-correspondence.json 的 l2_traces（Σ-P1）；FA-1a、FA-1b、FA-1c 是同一条 EVAL 事实的三个片段，EVAL 材料不改。TARGET 片段只作评价目标，不能作推导前提（TDL2-F01）。FA-1a–FA-3 与主张同源；FA-4–FA-8 来自其他来源，但说的是别的系统、别的方法或别的请求，只能作为附加条件的依据，不能作为这一主张后果的独立证据。

## 3. 建模假设

| 编号 | v0.2 | 之前 | 现在 | 状态 | 依据 | 限制 |
|---|---|---|---|---|---|---|
| AS6-1 | AS-1 | OVER_APPROXIMATES：后端忽略全部请求的 Content-Length（cl0_all） | 后端忽略这一个方法与目标上的 Content-Length：bd_skip d POST /x = true，d 任意 | `ACCEPTED_FROM_SOURCE` | `TSL2.cl0_iff_skip`、`TSL2.cl0_iff_skip_sp` | MC-1 是充要条件，所以这正是结论需要的前提，不再过宽；但它是从同源事实 FA-1 接受的，不是推出的。BodyDev 的偏差词汇是为这一类加入的（G-SAME、来源特化） |
| AS6-2 | AS-2 | MODEL_ONLY：前端是 nginx 1.31.10 请求方向的手写模型（Pair.ngx_front） | C 代码为这一输入组装的字节，就是手写模型转发请求的字节（字段行多一个 SP） | `C_CONTRACT_CONDITIONAL` | `TSL2Link.kin_bytes`、`BridgeProxyRequest.create_request_bridge`、`Verif_pcr_writer.body_pcr_writer` | 前提：AS6-5 的输入对应、调用返回 NGX_OK、VST 合同是部分正确性、默认配置、请求体的每个数在 [0,255] 内。IV-V-B（S0）在 main 上，状态 CONDITIONAL。不说明历史上的前端是 nginx：FA-1 没有写前端是谁，nginx 是为存在性主张选的实例 |
| AS6-3 | AS-3 | MATCHED：载荷是 Kettle 的 CL.0 形状 | 内容恰好是一条完整请求（w_prefix），只有这一个载荷 | `SPECIAL_CASE` | `Kettle.prefix_is_a_request`、`evidence/eval/round-6/checks.json` | 下调：EVAL round-6 记录推导的固定字节没有与来源逐字比对（not_checked）；FA-1 说内容是下一个请求方法的开头，模型的内容是一整条请求，是它的特例 |
| AS6-4 | AS-4 | MODEL_ONLY：一条连接，后端用 strict 读 | 一条连接只转发这一条请求，后端用 strict 读；接到 C 字节时还要 MI3-P1（发送）与传输保持字节与顺序 | `CONDITION` | `SpecUpstream.w1`、`SpecUpstream.ustar_sends` | 连接复用、超时、多跳与其他客户端的后续请求都不在内；MI3-P1 是可信前提，没有 C 证明（S1 未启动） |
| AS6-5 | 新 | — | nginx 的读方把客户端的请求读成 ngx_req 给出的请求行与字段，并按 c_hdr 存放字段 | `MODEL_ONLY` | `NgxReq.ngx_req`、`TSL2Link.kin` | ngx_req 是手写读方模型（差分测试核对）。IV 的读方定理说的是消耗了哪些字节，不说存放了哪些字段行，所以这里没有接入 |

## 4. 数学结论

| 编号 | 定理 | 本轮新证 | 类型 | 语义 | 内容 |
|---|---|---|---|---|---|
| MC-1 | `TSL2.cl0_iff_skip`、`TSL2.cl0_iff_skip_sp` | 是 | IFF | — | 对 nginx 转发这一载荷的字节，带任意内容偏差 d 的后端读出 POST（无内容）与 GET /evil，当且仅当 d 跳过这一个方法与目标的内容；否则读出带内容的一条 POST |
| MC-2 | `TSL2.skip_is_cl0` | 是 | EQUIVALENCE | — | 跳过这一请求内容的后端，对载荷的读法与把 Content-Length 读成 0 时相同 |
| MC-3 | `Kettle.cl0_needs_a_deviation` | 否 | NECESSARY | RELATION | 对本报告的固定输入 w_cl，所有接受它的 RFC Profile 在正文与剩余字节的观察上一致：正文是前缀，不留剩余。所以对这一输入，CL.0 的读法不是 RFC 内的选择，是偏差。定理不涉及其他输入，也不说解析结果的其他部分唯一 |
| MC-4 | `TSL2.w_cl_valid` | 是 | WITNESS | RELATION | 客户端的请求在 strict 的关系语义（Spec.Req）下是一条请求，不留剩余，内容是前缀 |
| MC-9 | `TSL2.kw_valid_sp` | 是 | WITNESS | EXECUTION | 在 nginx 转发的字节上运行 strict 的执行函数（be_spec），读出带内容的一条 POST：这是一次执行的观察结果，不是关系语义上的证明 |
| MC-5 | `Kettle.prefix_is_a_request` | 否 | WITNESS | — | 前缀单独就是一条请求，目标是 /evil |
| MC-6 | `Kettle.cl0_not_nginx`、`TSL2.kw_front` | 否 | WITNESS | — | nginx 按 Content-Length 读出这一载荷的内容，不留剩余 |
| MC-7 | `BodyDev.pair_ngx_xspec` | 否 | NECESSARY | — | nginx 在前时，后端的内容偏差不在非空内容上生效，后端读出的就是转发请求的前缀：对任意请求序列，读出额外请求需要偏差生效 |
| MC-8 | `TSL2Link.cl0_c`、`TSL2Link.kin_bytes` | 是 | IFF | — | MC-1 在规格 SpecUpstream.bufs 为这一输入算出的缓冲区字节上成立。TSL2Link 证明的是规格计算与 TD 模型字节一致；C 代码写出这些缓冲区，靠的是外部的 VST 合同及其前提 |
| MC-10 | `TSL2Link.joint_model` | 是 | WITNESS | MODEL | 全部条件在模型中同时成立的一个见证：kin 的组装、一次写完的发送满足 MI3-P1、cl0_all 的后端，读出两条请求 |

MC-1 是本轮的主要数学工作。v0.2 的见证（`BodyDev.cl0_backend_smuggles`）用的是忽略全部请求内容的后端（`cl0_all`），比公开描述宽。MC-1 对任意内容偏差成立，并给出两个方向：跳过这一请求的内容，就读出两条；不跳过，就读出一条。所以结论需要的前提正好是事实所说的那一条。

## 5. 事实对应

| 部分 | 对应 | 前提事实 | 评价目标 | 结论 | 假设 | 说明 |
|---|---|---|---|---|---|---|
| P1 | `ACCEPTED_PREMISE` | FA-1a、FA-4、FA-8 | — | MC-6、MC-8 | AS6-2、AS6-5 | 主张的前提，不由定理推出。模型选 nginx 为前端实例；规格缓冲区与模型字节一致（TSL2Link），C 代码写出它们靠外部 VST 合同（CX-1）。FA-4 是另一来源关于 nginx 转发内容的事实，但请求是 GET |
| P2 | `ACCEPTED_PREMISE` | FA-1b、FA-5、FA-7 | — | MC-1、MC-2 | AS6-1 | 主张的机制，从同源片段 FA-1b 接受；它很可能是作者从结果推断的，所以仍是条件性的机制假设。MC-1 说明结论需要的正是这一条；MC-2 是 FA-2 的形式对应。FA-5、FA-7 是其他系统上忽略内容的事实 |
| P3 | `DERIVED` | FA-1a、FA-1b | FA-1c | MC-1、MC-5、MC-7、MC-8、MC-10 | AS6-1、AS6-2、AS6-3、AS6-4、AS6-5 | 模型内的条件推导：由 P1、P2 的条件与载荷、连接条件推出 FA-1c，而且是充要的。FA-1c 只作评价目标，不作前提。只覆盖内容是一整条请求、连接上只有这一条转发请求的特例；FA-6 是另一来源的同类结果，只作背景 |
| P4 | `DERIVED` | — | FA-3 | MC-4、MC-9、MC-3 | AS6-3 | 固定输入上的模型内合规性：客户端请求在 strict 的关系语义下是一条请求（MC-4），转发的字节在 strict 的执行函数上读出一条请求（MC-9，执行观察）。对这一固定输入，所有接受它的 RFC Profile 在正文与剩余字节上一致（MC-3），所以这一输入上的去同步来自偏差。只依赖载荷条件 |

## 6. 附加条件的五项审查（JDC 4.4）

| 条件 | 假设 | 内容 | SEMANTICS | GROUND | NON_CIRCULAR | SATISFIABLE | SCOPE |
|---|---|---|---|---|---|---|---|
| C-BACK | AS6-1 | 后端跳过这一请求的内容（FA-1b 的形式化，不是新增事实；按条件审查，因为形式化用的是为这一类加入的 BodyDev 词汇） | MET：BodyDev.bd_skip 的定义不提下一个请求 | PARTIAL（SAME_SOURCE）：同源片段 FA-1b 与 FA-2；FA-1b 很可能是作者从结果推断的（TDL2-F01）。FA-5、FA-7 是其他系统上的同类事实 | MET：条件不提下一个请求；结论还需要前缀本身是请求（MC-5）与连接条件，MC-1 的另一方向说明条件不是结论的重述。依据上的依赖另见 GROUND | MET：cl0_all、cl0_paths 都满足；与其他条件一起见 joint | MET：只限这一个方法与目标，没有扩大 FA-1 描述的系统 |
| C-FRONT | AS6-2 | 前端是默认配置的 nginx 1.31.10，为这一输入组装 C 合同给出的字节 | MET：写方的定义不读回字节 | MET（IMPLEMENTATION）：nginx 源码与 VST 合同（机器证明，部分正确性）；FA-4 是另一来源关于 nginx 转发内容的事实 | MET：不提后端 | MET：TSL2.kw_front、TSL2Link.kin_bytes | CHANGED：把存在性主张的见证限定为 nginx；不说明历史上的前端是 nginx |
| C-INPUT | AS6-5 | nginx 的读方把客户端请求读成 ngx_req 给出的请求行与字段，按 c_hdr 存放，并以 kin 调用 create_request；内容全部读入，长度 31，不分块 | MET：kin 由读方模型的输出定义，不提后端 | PARTIAL（IMPLEMENTATION）：ngx_req 是读源码写成的手写模型，差分测试核对；c_hdr 的存放方式与 BridgeProxyRequest 相同，没有 C 证明 | MET：只说前端的输入 | MET：TSL2Link.kin 由 ngx_req 的接受结果算出 | CHANGED：只有 nginx 1.31.10 的默认配置、请求体全部在内存的这一条请求 |
| C-PAYLOAD | AS6-3 | 内容恰好是一条完整请求 | MET：一个固定字节串 | PARTIAL（SAME_SOURCE）：形状来自 FA-1；字节没有与来源逐字比对 | MET：不提后端的读法 | MET：Kettle.w_cl | CHANGED：一个载荷，是 FA-1 的特例 |
| C-CONN | AS6-4 | 一条连接只承载这一条转发请求，后端用 strict 读；C 字节被发送且传输保持字节与顺序 | MET：SpecUpstream.Sends 与 be_stream 的定义不提偏差 | PARTIAL（CROSS_SOURCE）：FA-6 是另一来源关于持久连接的事实；MI3-P1 是可信前提 | MET：不提后端是否跳过内容 | MET：SpecUpstream.ustar_sends：发送机的运行满足 MI3-P1；与其他条件一起见 joint | CHANGED：一条连接、一条转发请求 |

SCOPE 记为 CHANGED 的四项都缩小了主张适用的系统或执行；主张的量词是存在，选一个实例是允许的，但结论只对这个实例成立。

**联合可满足性（MODEL，`TSL2Link.joint_model`）。** F ∧ C-BACK ∧ C-FRONT ∧ C-INPUT ∧ C-PAYLOAD ∧ C-CONN 在模型中有共同见证：kin 的组装结果、一次写完的发送（满足 MI3-P1）、cl0_all 的后端与 strict 读法，并且这个见证上读出两条请求。这是模型层面的联合可满足性。真实 C 执行的存在性没有建立：VST 合同是部分正确性，不给出一次调用，发送没有 C 证明。结论限定在模型这一层。

## 7. 解释等级

| 等级 | 含义 |
|---|---|
| `DESCRIPTION` | 描述：用模型的词汇重述主张或事实，没有推导 |
| `MODEL_EXPLANATION` | 模型解释：模型内有与主张机制相同的见证，前提没有逐项审查 |
| `CONDITIONAL_EXPLANATION` | 条件解释：F ∧ C ⊨ Q，事实 F 有来源，附加条件 C 逐项登记并做 JDC 4.4 的五项审查；不升级为 F ⊨ Q |
| `INDEPENDENT_EXPLANATION` | 独立解释：F ⊨ Q，只用独立事实，不需要附加条件 |

| 部分 | 等级 | 说明 |
|---|---|---|
| P1 | `ACCEPTED_PREMISE` | — |
| P2 | `ACCEPTED_PREMISE` | 同源 |
| P3 | `CONDITIONAL_EXPLANATION` | 模型内条件推导成立 |
| P4 | `CONDITIONAL_EXPLANATION` | 固定输入上的模型内合规性成立 |

不是独立解释的原因：

- P2 的机制从同源片段接受，没有推出，而且很可能是作者从结果推断的；
- 前端实例是选出来的，事实没有写前端是谁；
- 载荷是特例，字节没有逐字比对；
- 连接与发送是可信前提。

**JDC 的正式评价等级**（TD-L2-I 交叉评审）：TD 内部的解释等级与 JDC 的正式评价等级分开登记。GROUND 为 PARTIAL 是否足以准入，由 JDC 决定，TD 的检查器不判断。

| 类 | 状态 | 说明 |
|---|---|---|
| E | `NOT_ADMITTED` | — |
| E_apart | `NOT_ADMITTED` | — |
| E_cond | `PENDING_JDC` | 等待 JDC 对 TDL2-F01、F02 整改的审查 |
| E_cond_apart | `INSUFFICIENT` | — |

## 8. 未决部分

| 编号 | 部分 | 内容 |
|---|---|---|
| OP-1 | P1 | 历史上的前端与后端是谁、什么版本、什么配置：事实没有写 |
| OP-2 | P2 | 后端为什么忽略 Content-Length：没有后端实现的模型，机制只能接受 |
| OP-3 | P3 | 内容与另一客户端的下一条请求拼接（事实说的是“下一个请求方法的开头”）：模型只有一条转发请求，内容是一整条请求 |
| OP-4 | P3 | 固定字节与来源逐字比对：EVAL round-6 记为 not_checked，本轮没有做 |
| OP-5 | P1 | nginx 的读方给出 AS6-5 的输入、发送（MI3-P1）与传输：都是前提 |
| OP-6 | — | 主张之外的后果（浏览器发起、响应队列）：CL-033 不要求，不在本报告内 |

## 9. 局部理论的原生结论（目标 B）

| 编号 | 定理 | 原生结论 | 条件 | 依赖关系 | 接口 | 语义 | 条件保留 | 依赖保留 | 只来自接口 | 说明 |
|---|---|---|---|---|---|---|---|---|---|---|
| NC-1 | `TSL2.cl0_iff_skip` | 两条读出 ⇔ 后端跳过这一请求的内容；d 任意 | 载荷、nginx 前端模型、一条连接、strict | IFF | ET-VERDICT（TSET.exec_verdict）对一条确定的执行给出一个判断 | PARTIAL | LOST | LOST | 是 | 接口一次只看一条执行：跳过与不跳过是两条执行、两个判断，“恰好依赖这一位”不在任何一个判断里 |
| NC-2 | `TSL2.skip_is_cl0` | 跳过内容的读法等于把 Content-Length 读成 0 | 载荷 | EQUIVALENCE | 同上 | LOST | LOST | LOST | 是 | 这是两种读法之间的关系，不是一条执行的性质；判断接口没有位置表达它 |
| NC-3 | `Kettle.cl0_needs_a_deviation` | 所有 RFC Profile 对这一载荷只有一种读法 | 载荷 | NECESSARY | 同上，判断固定一个 Profile | PARTIAL | KEPT | LOST | 是 | 对全部 Profile 的量化在接口中退化为对给定 Profile 的一个判断 |
| NC-4 | `BodyDev.pair_ngx_xspec` | nginx 在前时，偏差不在非空内容上生效，后端读出的就是转发请求的前缀；对任意请求序列 | 前端侧条件 ngx_front_ctl | NECESSARY | 同上 | PARTIAL | LOST | LOST | 是 | 对任意序列的量化不能由逐条执行的判断表达 |
| NC-5 | `TSL2Link.cl0_c` | NC-1 在 C 组装的字节上 | AS6-5、NGX_OK、部分正确性、MI3-P1、传输 | IFF | 同上 | PARTIAL | LOST | LOST | 否 | 除了接口损失，还有一处不是接口造成的：执行接口要的是读方的读记录，C 一侧只到组装与发送前提，MI3-P1 与传输没有证明 |

五项原生结论按原形登记在这里；本轮没有为它们新建通用解释语言。四项损失只来自评价接口（一次一条执行），把结论原样登记就能保留；NC-5 另有一处证据缺口（发送与传输），不是接口问题。

## 10. 选择性接入（目标 C）

| 编号 | 线 | 强化 | 结论 | 之前 | 之后 | 依据 | 前提 |
|---|---|---|---|---|---|---|---|
| CX-1 | IV | AS6-2 | MC-1（经 MC-8）：P1 前端字节 | `MODEL_ONLY` | `C_CONTRACT_CONDITIONAL` | `BridgeProxyRequest.create_request_bridge`、`Verif_pcr_writer.body_pcr_writer`、`TSL2Link.kin_bytes`、`TSL2Link.cl0_c` | AS6-5 的输入对应（C-INPUT）；调用返回 NGX_OK，合同是部分正确性；默认配置，proxy_pass http://backend，请求体全部在内存；body_pcr_writer 的前提：调用方拥有请求体缓冲区的数据，数据从 start 开始，请求体的每个数在 [0,255] 内（req_chain_bytes、bytes_at_exact）；支持 MI3-P1 的源码侧假设（request_body_sent 标志、缓冲区不被改写）与 MI3-P1 的对应没有机器证明；接到读方还要 MI3-P1 与传输（C-CONN） |

CX-1：create_request_bridge 已在 main 上，对一般请求成立；body_pcr_writer（IV-V-B，S0）给出请求体缓冲区的字节。TSL2Link 只在规格层把两者落到这一项主张的输入上，并接到 MC-1。两层依据：

- TSL2Link 自身证明：规格 SpecUpstream.bufs 为 kin 算出的字节，与 TD 模型的转发字节一致（kin_bytes）；
- C 实现的保证：C 代码在 u->request_bufs 留下这些缓冲区，来自外部的 VST 合同 body_pcr_writer 及其前提，TSL2Link 不重新证明；


没有接入的：

- **IV 读方（TSIVLink.ngx_chain）**：说的是读方消耗了哪些字节，AS6-5 需要的是存放了哪些字段行；接入不提高任何一项结论的证据等级。
- **SpecUpstream.w1**：把连接上的字节写成具名前提 MI3-P1，可满足（ustar_sends），但 MI3-P1 本身仍是可信前提；只在 C-CONN 中引用，不登记为强化。
- **HS**：L2-1 没有用到发送方或接收方的义务；没有可强化的结论。

## 11. 检查与复现

| 检查 | 状态 | 执行者 | 说明 |
|---|---|---|---|
| theories/TSL2.v（dune 与 CI 的公理检查） | CI | GitHub checks | 本地编译通过，七项结果不含公理 |
| TSL2Link.v（scripts/check-td-sigma-iv.sh） | REPORTED_PASS | 作者 | 本地十二项 closed |
| GitHub CI 对 TSL2Link 的验证 | NOT_ESTABLISHED | — | 脚本不在 CI 中 |
| check-td-sigma 与检查器测试 | CI | GitHub checks 与本地 | 本地 0 错误 |

在干净环境中依次运行：

```
nix develop
dune build theories/TSL2.vo theories/TSET.vo ./implementations/nginx/model
implementations/nginx/tools/build-semantics.sh core
implementations/haproxy/tools/build-semantics.sh core
scripts/check-td-sigma-iv.sh
make check-td-sigma
```

## 12. 暂缓

本轮没有一项 L2 主张提出以下依赖，按评审决定暂缓：完整实现到 Profile 的双向精化；全部执行存在性与终止性；任意写方、读方的组合证明；完整连接生命周期；一般性判定算法；统一解释语言的元理论；最小充分观察；新的复杂度评价框架；为覆盖全部成员而扩展 EF-D1。
