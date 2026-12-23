# LR-IV-A 的应用：TD-Σ v0.1 的成员

2026-12-23。起点：[`lr-v7.md`](lr-v7.md) 的评审结论。通用元理论到此暂停，本轮只把已有工具用在一个具体候选上：TD-Σ v0.1（`theories/TSCand.v`，[`td-sigma-v0.1.md`](td-sigma-v0.1.md)），以 TDS-F11 至 TDS-F15 整改后的版本为准。

交叉评审结论为有条件通过，本版已按 LR-F36 至 LR-F38 修订，第 11 节列出改动。本轮没有修改 TD-Σ 的文件、登记或候选定义，没有接触 EB 的封存材料，没有测试真实软件。新定理在 `theories/LRSigma.v`，共 16 条，不含公理；用到的模型见证都是仓库中已有的。登记在 [`evidence/lr/round-8/`](../evidence/lr/round-8/)，`make check-lr` 核对。

## 0. 结论

1. **三处已有见证可以直接接入。** MBRW、MTIME、MH2 的成员定理只给出安全一侧。仓库中已有的三条模型见证，都落在这三个成员自己的 Profile 空间内，与成员的安全定理只差一个参数（`LRSigma.brw_pair`、`LRSigma.time_pair`、`LRSigma.h2_pair`）。[证明]
2. **四组区分不能被完全遗忘。** MBRW 后端的方法表、MTIME 的时机表、MH2 的正文分帧、MDEV 的偏差各自区分了一个安全与一个不安全的 Profile；把这两个 Profile 视为相同的抽象，安全判断都不再是它的函数（`LRSigma.forgets_loses`）。公共核心可以直接保留参数，可以提取能区分二者的派生属性，也可以交给局部扩展；定理不排除任何一种，也不要求完整保留原参数。[证明]
3. **成员合并分三层：Profile 空间可嵌入、安全谓词保持、评价接口及解释能力保持。** MPAIR 的 Profile 嵌入 MDEV 且安全谓词相同（`LRSigma.mpair_is_mdev`），MTDB 与 MT1 的安全谓词等价；两者都只验证了前两层，暂不建议删除任何成员（LI-221）。沿 T1 观察合并时，MT1 不能覆盖 MSD 的全部 Profile（`LRSigma.sd_outside`）。[证明]
4. **三个成员的判断恒真。** MRFC、MPS、MRESP 的安全谓词在全部 Profile 上成立，所以任何抽象都「保持判断」（`LRSigma.constant_members`）。这正是 lr-v7 所说「判断保持不足以保证解释保持」的实例。[证明]
5. **删去成员只能比较判断。** 成员没有登记机制与假设，lr-v7 的 LQ-12 只能做到判断一项（LI-220，LI-204 保持 OPEN）。[判断]

这些结果说明的是成员内部哪些参数必要，**不说明异构本身必要**，也不说明候选的历史解释能力。

## 1. 逐个成员

| 编号 | 成员 | 可以复用的已有成果 | 必要的区分 | 抽象 | 定理 |
| --- | --- | --- | --- | --- | --- |
| LZ-01 | MRFC | 成员定理已复用 `Ambiguity.req_unique`；它只给出安全一侧，对应 `LRComp.one_way` 中合同的一侧 | 没有：SD 在全部 Profile 上为真 | 任何抽象都保持判断；判断不提供区分 | `LRSigma.constant_members`、`LRComp.one_way` |
| LZ-02 | MPS | 同 MRFC | 没有：SD 在全部 Profile 上为真 | 与 MRFC 合并时判断不变，命题不同（TDS-F12），这是判断保持不足的实例 | `LRSigma.constant_members` |
| LZ-03 | MPAIR | 就是 MDEV 在 RFC 偏差处的子空间 | — | Profile 空间可以嵌入 MDEV，安全谓词保持；评价接口不同（v0.2 中 MPAIR 对 F-RFC 给否定回答，MDEV 对 F-CL0 给肯定回答），评价接口的保持没有验证，暂不建议删除 | `LRSigma.mpair_is_mdev` |
| LZ-04 | MDEV | `TSCand.dev_refuted` 已接入 `BodyDev.cl0_backend_smuggles` | 偏差 d：同一前端与读法，RFC 偏差安全，cl0_all 不安全 | d 所作的区分不能被完全遗忘；保留参数、派生属性还是局部扩展，由 TD 决定 | `LRSigma.dev_pair`、`LRSigma.dev_d_needed` |
| LZ-05 | MBRW | `Browser.csd_smuggles` 的页面在 ms = [POST] 时落在成员内，SD 不成立；原见证用按路径的偏差，不在 cl0_methods 的空间 | 后端的方法表 ms：空表安全，[POST] 不安全 | ms 所作的区分不能被完全遗忘；到 MPAIR 的对应只有单向（`TSCand.brw_of_pair`） | `LRSigma.brw_refuted`、`LRSigma.brw_pair`、`LRSigma.brw_ms_needed` |
| LZ-06 | MTIME | `ExpectTiming.expect_skip_smuggles` 落在成员内，SD 不成立；中止后复用的见证不在量词范围内（LI-219） | 时机表 sa：SFinalRead 安全，SFinalSkip 不安全 | sa 所作的区分不能被完全遗忘 | `LRSigma.time_refuted`、`LRSigma.time_pair`、`LRSigma.time_sa_needed` |
| LZ-07 | MH2 | `H2Trans.ex_cl_verbatim_smuggles` 落在成员内，SD 不成立：SD_h2 的前提 h1_ok 只看由数据算出 Content-Length 的 h1_req，不看 tp_body | tp_body：t_base 与 t_verbatim 只差这一项，前者安全，后者不安全 | tp_body 所作的区分不能被完全遗忘 | `LRSigma.h2_refuted`、`LRSigma.h2_pair`、`LRSigma.h2_body_needed` |
| LZ-08 | MRESP | 成员定理已复用 `RSer.no_response_splitting_through_proxy`；没有检查已有的响应方向见证是否在成员内 | 没有：SD 在全部 Profile 上为真 | 任何抽象都保持判断 | `LRSigma.constant_members` |
| LZ-09 | MSD | 在合法执行上，SD 跳是 T1 观察的函数（`TSProto.sd_factor`） | MSD 有不来自任何合法执行的 Profile；只回答 Q-CROSS（`JDCarrier.sd_verdict_not_end`） | 要完整保留 MSD 当前的 Profile 空间、沿 T1 观察合并时，MT1 不能覆盖全部 MSD Profile；限于合法执行可达的观察时可能可以合并，没有判断。MSD 也不能替代 MT1 | `LRSigma.sd_outside`、`JDCarrier.sd_verdict_not_end`、`TSProto.sd_factor` |
| LZ-10 | MT1 | D1 的比较基线（LE-19）；`LRComp.d1_questions` | — | 公共核心若只取 `joint`，丢失报文来源（`LRExpl.http_joint_source`），要由局部扩展承担 | `LRComp.d1_questions`、`LRExpl.http_joint_source` |
| LZ-11 | MTDB | 与 MT1 的 SD 等价（`TSCand.tdb_t1`）；关系表决定报文来源（`LRComp.http_redundancy`） | — | 完整的安全谓词等价，删去 MTDB 对判断满足 `LRExpl.drop_safe` 的条件；评价接口的实际回答能力与机制（对齐与标记）没有比较，暂不建议删除 | `TSCand.tdb_t1`、`LRExpl.drop_safe`、`LRComp.http_redundancy` |
| LZ-12 | MTDA | `TSCand.tda_t1` 即 `LRComp.guar_exec`；保证只给出安全一侧（`LRComp.one_way`） | — | 逆方向仍为 SO-19；执行反例可补另一侧（`LRComp.contract_probe`） | `LRComp.guar_exec`、`LRComp.one_way`、`LRComp.contract_probe` |

## 2. 三条接入的见证（RQ1）

| 成员 | 安全的 Profile | 不安全的 Profile | 只差 | 来源见证 |
| --- | --- | --- | --- | --- |
| MBRW | ms = []，读法 strict | ms = [POST]，其余相同 | 后端对哪些方法忽略正文 | `Browser.csd_smuggles` 的页面：no-cors 的 POST |
| MTIME | 每个位置 SFinalRead | 每个位置 SFinalSkip | 服务器提前回答后是否跳过正文 | `ExpectTiming.expect_skip_smuggles` |
| MH2 | `H2Trans.t_base`，后端 lenient | `H2Trans.t_verbatim` | 正文分帧（tp_body） | `H2Trans.ex_cl_verbatim_smuggles` |

两点说明：

- `Browser.csd_smuggles` 原来用按路径的偏差，不在 MBRW 的 `cl0_methods` 空间内；同一个页面在 ms = [POST] 时同样使安全谓词不成立。
- MH2 的安全谓词以 h1_ok 为前提，h1_ok 只看由数据算出 Content-Length 的 h1_req，不看 tp_body。所以照抄 Content-Length 的翻译仍在量词范围内，被这条见证否定。
- MTIME 的前提 `c_ok` 排除了中止后复用，`ExpectTiming.expect_abort_reuse_desyncs` 不在量词范围内（LI-219）。要接入它，需要 TD-Σ 扩大这个成员的前提。

## 3. 哪些抽象保持判断（RQ2）

成员合并分三层检查：

| 层次 | MPAIR 到 MDEV | MTDB 到 MT1 |
| --- | --- | --- |
| Profile 空间可嵌入 | 是：(F, q) 对应 (F, rfc_bdev, q) | 是：Profile 类型相同 |
| 安全谓词保持 | 是（`LRSigma.mpair_is_mdev`） | 是（`TSCand.tdb_t1`） |
| 评价接口及解释能力保持 | 没有验证：TD-Σ v0.2 的评价接口中，MPAIR 对 F-RFC 给否定回答，MDEV 对 F-CL0 给肯定回答，删去 MPAIR 会使已有的回答消失 | 没有验证 |

仅凭前两层尚未建立第三层（LI-221），所以暂不建议删除任何成员。

- **MPAIR 与 MDEV**：按 lr-v7 第 7 节，解释不少，判断不变。解释不多不必检查，因为 MDEV 多出的 Profile 本来就是成员。
- **MTDB 与 MT1**：每条执行上判断相同（`TSCand.tdb_t1`），关系表与 T1 观察都决定报文来源。对判断而言，删去 MTDB 满足 `LRExpl.drop_safe` 的条件；评价接口的实际回答能力与机制没有比较。
- **MSD 与 MT1**：在要求完整保留 MSD 当前 Profile 空间、沿现有 T1 观察对应关系进行合并的条件下，MT1 无法覆盖全部 MSD Profile（`LRSigma.sd_outside`）。这不说明多出的 Profile 对解释或评价有用；研究范围限于合法执行可达的观察时，这一差异可能消失，受限子域上的合并没有判断。MSD 只回答 Q-CROSS，也不能替代 MT1。
- **D1 上的公共核心**：若只取 `joint`，报文来源丢失（`LRExpl.http_joint_source`），要由局部扩展承担（LE-22）。
- **MRFC、MPS、MRESP**：判断恒真，合并它们「保持判断」只是因为判断不提供区分。它们的原生命题不同（TDS-F12），这样的合并不能说保持了解释。

## 4. 哪些区分是必要的（RQ3）

`LRSigma.forgets_loses`：一个成员的两个 Profile，一个安全、一个不安全，任何把它们视为相同的抽象都不能保持判断。所以公共抽象必须保留这两种 Profile 之间的区分，但不必保留原参数本身：可以保留参数，可以提取能区分二者的派生属性，也可以交给局部扩展。四个实例：

| 成员 | 不能被完全遗忘的区分 | 定理 |
| --- | --- | --- |
| MBRW | 后端的方法表 ms | `LRSigma.brw_ms_needed` |
| MTIME | 服务器的时机表 sa | `LRSigma.time_sa_needed` |
| MH2 | 正文分帧 tp_body | `LRSigma.h2_body_needed` |
| MDEV | 偏差 d | `LRSigma.dev_d_needed` |

成员之间已登记的区分（MSD 不答 Q-END，MBRW 到 MPAIR、MTDA 到 MT1 只有单向）本轮没有新的证明。

## 5. 对应关系

| 编号 | 左 | 关系 | 右 | 状态 | 前提 | 定理 | 见证 | 文献 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| LI-212 | MBRW 的后端对 POST 忽略正文（ms = [POST]），浏览器为 `Browser.csd_smuggles` 的页面 | ⟹ | SD 不成立 | PROVED | Host 与 UA 取 `Browser.host_a`、`Browser.ua0`，读法 strict | `LRSigma.brw_refuted` | — | — |
| LI-213 | MTIME 的服务器在每个位置提前回答并跳过正文（SFinalSkip） | ⟹ | SD 不成立 | PROVED | 客户端动作为 `ExpectTiming.expect_skip_smuggles` 的那一条 | `LRSigma.time_refuted` | — | — |
| LI-214 | MH2 的翻译照抄收到的 Content-Length（`H2Trans.t_verbatim`） | ⟹ | SD 不成立 | PROVED | 消息为没有 Content-Length、正文是一条请求的 POST；后端 lenient | `LRSigma.h2_refuted` | — | — |
| LI-215 | MPAIR 的系统 (F, q) | ⟺ | MDEV 在 RFC 偏差处的系统 (F, rfc_bdev, q)，SD 相同 | PROVED | 只说 Profile 嵌入与安全谓词保持，不涉及评价接口 | `LRSigma.mpair_is_mdev`、`LRSigma.xspec_rfc` | — | — |
| LI-216 | 遗忘 MBRW 的 ms、MTIME 的时机表、MDEV 的偏差，或 MH2 只差 tp_body 的两个 Profile 被视为相同 | ⟹ | SD 仍是抽象的函数 | REFUTED | — | `LRSigma.brw_ms_needed`、`LRSigma.time_sa_needed`、`LRSigma.dev_d_needed`、`LRSigma.h2_body_needed`、`LRSigma.forgets_loses` | 每个成员都有一对只差这一个参数的 Profile，一个安全、一个不安全（`LRSigma.brw_pair`、`LRSigma.time_pair`、`LRSigma.dev_pair`、`LRSigma.h2_pair`） | — |
| LI-217 | MRFC、MPS、MRESP 的任何抽象 | ⟹ | 保持 SD | PROVED | SD 在这三个成员的全部 Profile 上为真 | `LRSigma.constant_members` | — | — |
| LI-218 | MSD 的每个 Profile | ⟹ | 是某条合法执行的 T1 观察 | REFUTED | 只说明沿 T1 观察合并不能覆盖 MSD 当前的全部 Profile；不说明这些 Profile 对解释或评价有用 | `LRSigma.sd_outside` | 写方表为 [(0, 0)]：合法执行的写方消息非空 | — |
| LI-219 | MTIME 的量词范围 | ⟹ | 包含 `ExpectTiming.expect_abort_reuse_desyncs` 的中止后复用 | REFUTED | — | `ExpectTiming.c_ok`、`ExpectTiming.expect_abort_reuse_desyncs` | `c_ok` 对 CAbortReuse 为假，这条见证不在 SD_time 的前提之内 | — |
| LI-220 | TD-Σ 的局部理论 | ⟹ | 有统一的机制与假设登记，可以按 LQ-12 比较 | OPEN | 成员只登记了判断；机制与假设没有登记，只能比较判断（LI-204 保持 OPEN） | — | — | — |
| LI-221 | Profile 空间可嵌入，且安全谓词保持 | ⟹ | 评价接口的回答与解释能力保持 | OPEN | TD-Σ v0.2 的评价接口中 MPAIR 与 MDEV 的适用事实与回答不同；没有验证，暂不删除成员 | — | — | — |

状态：PROVED 本仓库已证明；REFUTED 本仓库有反例；OPEN 未建立，没有判断。

## 6. 逐项回答

| 编号 | 任务 | 问题 | 回答 | 证据 |
| --- | --- | --- | --- | --- |
| LG-88 | RQ1 | 哪些已经构造出来的局部理论可以复用已有研究成果？ | MBRW、MTIME、MH2 各有一条已有的模型见证落在成员自己的 Profile 空间内，紧挨着成员的安全定理；MPAIR 可以复用 MDEV；MTDA 与 MT1 的对应就是 `LRComp.guar_exec` | LI-212、LI-213、LI-214、LI-215、LZ-05、LZ-06、LZ-07、LZ-12 |
| LG-89 | RQ2 | 哪些公共抽象提取能够保留候选已有的解释能力？ | 分三层：Profile 空间可嵌入、安全谓词保持、评价接口及解释能力保持。MPAIR 到 MDEV、MTDB 到 MT1 只验证了前两层，暂不建议删除成员。沿 T1 观察合并不能覆盖全部 MSD Profile。MRFC、MPS、MRESP 的判断恒真，任何抽象都「保持判断」，不能据此说保持解释 | LI-215、LI-217、LI-218、LZ-03、LZ-11、LZ-09 |
| LG-90 | RQ3 | 哪些理论区分可以通过实际候选证明是必要的？ | 四组区分不能被完全遗忘：MBRW 的 ms、MTIME 的时机表、MH2 的 tp_body、MDEV 的偏差各自区分了一个安全与一个不安全的 Profile。公共核心可以保留参数、提取能区分它们的派生属性，或交给局部扩展；定理不排除任何一种。这不说明异构本身必要 | LI-216、LZ-04、LZ-05、LZ-06、LZ-07 |
| LG-91 | FINAL | LR 的工具对这个候选有什么用？ | 三处已有见证可以直接接入，四组区分不能被完全遗忘，三个成员的判断不提供区分。成员合并只验证到安全谓词，评价接口没有验证。机制与假设没有登记 | LI-212、LI-216、LI-217、LI-220 |

## 7. 给 TD 的建议

研究负责人已逐条裁决（2026-12-23），建议按裁决改写；没有改动 TD-Σ 的登记。这些都不是 TD 继续构建候选的前提。

| 编号 | 对象 | 事项 | 建议 | 裁决 | 依据 |
| --- | --- | --- | --- | --- | --- |
| LE-27 | TD | TDS45 | 复查 HC-04、HC-07、HC-10 的依据类型时，可以引用 `LRSigma.h2_refuted`、`LRSigma.time_refuted`、`LRSigma.brw_refuted`：它们在成员自己的 Profile 空间内，与成员的安全定理只差一个参数。TD 下一版重新评估这三类的模型解释等级；历史解释等级仍需独立证据 | 采纳，优先执行 | LI-212、LI-213、LI-214 |
| LE-28 | TD | SO-21、TD-Σ-IV | 提取公共抽象或研究最小观察时，保留 ms、时机表、tp_body、偏差所作的区分；放在公共核心还是局部，由 TD 决定 | 修订后采纳，已按 LR-F36 改写 | LI-216 |
| LE-29 | TD | SO-20 | MRFC、MPS、MRESP 的 SD 恒真：比较或合并它们时，不把判断相同计为信息相同或解释保持 | 采纳 | LI-217 |
| LE-30 | TD | SO-12、SO-14 | 接受语义对应：MPAIR 的 Profile 嵌入 MDEV 且安全谓词保持，MTDB 与 MT1 的安全谓词等价。目前不删除成员，等待评价接口的保持检查 | 部分采纳 | LI-215、LZ-11 |

## 8. 边界与局限

| 主张 | 属于 | 需要什么 |
| --- | --- | --- |
| 见证落在成员的 Profile 空间内 | 数学 | 本轮的定理 |
| 见证对应的历史现象确实以这种方式发生 | 独立历史证据 | EB；本轮没有读取 |

- 只检查了三个成员的已有见证；MRESP 与 MRFC、MPS 的 Profile 空间内是否有已有见证，没有检查。
- 本轮没有新的外部文献。

此前登记、本轮用到的：

| 编号 | 我们面对的问题 | 能否迁移 | 障碍 |
| --- | --- | --- | --- |
| LB-73 | TD-Σ 的哪些成员可以删去 | 已用：删去成员按「机制、假设、判断」三项比较（LRExpl.drop_safe） | 成员没有登记机制与假设，只能比较判断 |
| LB-80 | 抽象决定判断，是否就能从抽象算出判断 | 作为警告：本轮只说「判断不是抽象的函数」，不说能计算 | — |

## 9. 新颖性

尚未独立复核，以下为自评。

| 结果 | 数学 | 机械化 | 领域 | 复核状态 | 理由 |
| --- | --- | --- | --- | --- | --- |
| LI-212、LI-213、LI-214、LI-215、LI-217 | N0 | N1 | N1 | SELF_ASSESSED | 把已有见证与成员定义对上，计算由 vm_compute 完成 |
| LI-216、LI-218、LI-219 | N0 | N1 | N1 | SELF_ASSESSED | 反例都来自已有见证或成员定义本身 |

## 10. 下一步

按评审结论，LR 到此阶段性闭合：不开 LR-IV-B，不继续研究 LN-19；LI-204、LI-220、LI-221 保持 OPEN。等 TD-Σ 有下一版实质性候选，或遇到具体的理论选择困难时，再按需启动。

| 编号 | 优先级 | 问题 | 什么会推翻它 |
| --- | --- | --- | --- |
| LN-18 | 1 | TD-Σ 的局部理论登记机制与假设之后，能否按 LQ-12 比较；合并成员时评价接口是否保持（LI-204、LI-220、LI-221，等 TD 有下一版候选再处理） | 某个成员的机制或假设无法与其他成员比较 |
| LN-19 | 2 | 假设限定在一个事先登记的语言中时，Weak 与溯因解释相差什么？（暂停，不继续研究） | Weak 成立而登记的假设都不能解释的案例 |

## 11. 评审后的修订

| 编号 | 问题 | 改动 |
| --- | --- | --- |
| LR-F36 | 参数必要不等于必须留在局部 | 第 0、4 节、LZ-04 至 LZ-07、LG-90、LG-91、LE-28 改为「区分不能被完全遗忘」，放在公共核心还是局部由 TD 决定 |
| LR-F37 | 语义冗余与评价接口冗余混在一起 | 第 0、3 节分三层；LI-221 登记评价接口的保持为 OPEN；LZ-03、LZ-11、LG-89、LE-30 改为暂不删除成员 |
| LR-F38 | MSD 的结论超出 `LRSigma.sd_outside` | 第 3 节、LZ-09、LI-218 限定为完整保留 MSD 的 Profile 空间、沿 T1 观察合并；受限子域上的合并没有判断 |
