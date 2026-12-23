# TD-Σ v0.2：解释能力接入与评价接口

本轮是 TD-Σ-II-C，任务 TDS41–TDS50。它以 [TD-Σ v0.1](td-sigma-v0.1.md) 的 12 个成员为起点，让候选能够接受问题，并说明自己的解释依据。本轮不研究新的不交并元理论、严格互补、最小观察、抽象商或统一化。

登记在 [`evidence/td-sigma/v02.json`](../evidence/td-sigma/v02.json)，Rocq 在 [`theories/TSEval.v`](../theories/TSEval.v)（不含公理），由 `make check-td-sigma` 检查。没有接触 EB 封存材料，没有重新评分，没有按历史类别或预期答案选择成员。

## 三个核心问题

- **TD-Q1：本轮产生或实质改善了哪个具体候选理论？** 改善了 TD-Σ v0.1：候选现在能接受问题（TSEval）。给定带事实的对象，它说明哪些成员适用、各自说什么、结果是四种中的哪一种；回答已证明为真。
- **TD-Q2：本轮对候选的现实解释能力获得了什么新证据？** 没有新增现实证据。重新审查后，v0.1 的七项 PARTIAL 中六项只是安全保证，一项（HC-05）是模型解释；这是降级，不是新增能力。HC-05 的依据链与模型假设对照已登记，四项假设中一项与公开描述相符、一项过宽、两项只在模型内。
- **TD-Q3：距离候选能够接受独立评价还剩哪些具体阻碍？** 不进入预审。阻碍是：事实与参数的证据等级（C6）、独立性审计（C9）、复杂度度量（C7）、ET-EXPLAIN 的适配程序与参数规则，以及六个成员还不在任何评价族。

**预审决定：NOT_READY。** C6、C7、C9 为 OPEN，ET-EXPLAIN 没有适配程序；这些是 JDC 1.2 的准入项。

## 1. 任务

| 编号 | 内容 |
|---|---|
| TDS41 | 固定 v0.2 的成员列表（沿用 v0.1 的 12 个）及各成员的语义层次与所在的评价族 |
| TDS42 | 登记每个成员的原生安全谓词与共同评价问题的对应，及其在评价族中回答哪个问题 |
| TDS43 | 成员适用接口：评价对象带声明事实（值与证明），适用关系只由事实是否给出决定 |
| TDS44 | 候选输出：不适用、未决、确定回答与冲突四种结果；回答为真，没有冲突 |
| TDS45 | 重新审查 v0.1 的七项 PARTIAL，区分安全保证与现象解释，接受降级 |
| TDS46 | 为模型解释建立可追溯的依据链：现象、所需事实、成员、成员定理、来源定理 |
| TDS47 | 对照仓库内的公开开发材料，审查用到的模型假设与已有事实的对应，写明条件与限制 |
| TDS48 | 完整的输出实例：确定回答（两个方向）、证据不足时的未决、不适用 |
| TDS49 | 按 jdc-contract/1.2 形成第一份候选提交草案（不写入 JD 登记表）与差距清单 |
| TDS50 | 按 TD-Q1–Q3 评价 v0.2 的进展，决定是否进入预审 |

## 2. 成员与评价族（TDS41、TDS42）

成员列表与 v0.1 相同。每个评价族固定一类评价对象与一组共同问题；一个成员最多属于一个评价族。

| 成员 | 语义层次 | 评价族 | 不在评价族的原因 |
|---|---|---|---|
| MRFC | COMPONENT_PROFILE | — | 原生命题比较两个读方，不是系统；没有到 CQ-PREFIX 或 D1 的已证对应 |
| MPS | COMPONENT_PROFILE | — | 同 MRFC |
| MPAIR | SYSTEM_PROFILE | EF-PAIR | — |
| MDEV | SYSTEM_PROFILE | EF-PAIR | — |
| MBRW | SYSTEM_PROFILE | — | 到 CQ-PREFIX 只有必要方向的对应（brw_of_pair），不能据此回答；留待下一版 |
| MTIME | COMPONENT_PROFILE | — | 后端随请求序号变化，与 CQ-PREFIX 的对应没有写出 |
| MH2 | SYSTEM_PROFILE | — | 只陈述单条请求，没有到请求序列的归纳 |
| MRESP | SYSTEM_PROFILE | — | 响应方向，没有共同问题 |
| MSD | OBSERVATION | EF-D1 | — |
| MT1 | EXECUTION | EF-D1 | — |
| MTDB | EXECUTION | EF-D1 | — |
| MTDA | BEHAVIOR_SET | EF-D1 | — |

### EF-D1（`TSEval.D1`）

对象：D1 上实际发生的一次运行，加两项可选事实：它的执行记录（合法，且等于这次运行），以及它来自的系统与该系统的 TD-α v1.0 证据。

问题：CQC（CQ-CROSS）Q-CROSS 是否发生；CQE（CQ-END）Q-END 是否发生。

| 事实 | 定义 | 内容 | 来源 |
|---|---|---|---|
| F-REC | `TSEval.D1.obj` | 执行记录：一条合法执行，与运行相等 | 提交方给出的去标识化执行记录（ET-VERDICT 的输入） |
| F-SYS | `TSEval.D1.SysFact` | 系统事实：语言对 (W, R)、TD-α v1.0 的证据，以及运行属于该系统 | 提交方给出的系统描述与证据；证据的来源与等级按 JDC C6 登记，v0.2 未登记 |

| 评价成员 | v0.1 成员 | 需要的事实 | 回答的问题 | 怎样回答 | 何时沉默 |
|---|---|---|---|---|---|
| `E_T1` | MT1 | F-REC | CQC、CQE | 在记录上计算 qcrossb、qendb | 不会沉默 |
| `E_TDB` | MTDB | F-REC | CQC、CQE | 记录对齐时回答两个目标都不发生 | 记录不对齐时沉默：不对齐只说明至少一个目标发生 |
| `E_SD` | MSD | F-REC | CQC | SD 安全当且仅当没有 Q-CROSS | 对 Q-END 总是沉默（JDCarrier.sd_verdict_not_end） |
| `E_TDA` | MTDA | F-SYS | CQC、CQE | decideAlpha 判为 Guaranteed 时回答两个目标都不发生 | 其他判定时沉默；不需要执行记录 |

适用关系 `TSEval.D1.app` 只看事实是否给出（`TSEval.D1.d1_blind`）。可靠性 `TSEval.D1.d1_sound`；回答为真 `TSEval.D1.d1_answer`；没有冲突 `TSEval.D1.d1_no_conflict`。

### EF-PAIR（`TSEval.Pair`）

对象：两跳系统：前端写出类与后端，加两项可选事实。

问题：CQP（CQ-PREFIX）后端是否可能读出转发序列前缀之外的内容。

| 事实 | 定义 | 内容 | 来源 |
|---|---|---|---|
| F-RFC | `TSEval.Pair.obj` | 后端是某个 RFC Profile 的读方，且前端只写合规写出 | 组件语义：后端 Profile 与前端写出类的已证性质 |
| F-CL0 | `TSEval.Pair.obj` | 后端是忽略全部 Content-Length 的偏差读方 cl0_all，前端至少写出 nginx 模型的全部写出 | 组件语义：偏差参数与前端模型；与真实组件的对应见 TDS47 |

| 评价成员 | v0.1 成员 | 需要的事实 | 回答的问题 | 怎样回答 | 何时沉默 |
|---|---|---|---|---|---|
| `P_PAIR` | MPAIR | F-RFC | CQP | 回答不可能 | 无 F-RFC 时不适用 |
| `P_DEV` | MDEV | F-CL0 | CQP | 回答可能（已有见证） | 无 F-CL0 时不适用 |

适用关系 `TSEval.Pair.app` 只看事实是否给出（`TSEval.Pair.pair_blind`）。可靠性 `TSEval.Pair.pair_sound`；回答为真 `TSEval.Pair.pair_answer`；没有冲突 `TSEval.Pair.pair_no_conflict`。

事实是值加证明：对象不能声明一条与运行不同的记录，也不能声明一个不含这次运行的系统。所以适用的成员都在自己的研究域内，冲突在两个评价族上都被排除。

## 3. 输出（TDS43、TDS44）

| 结果 | 定义 | JDC 的判断 | 含义 |
|---|---|---|---|
| NOT_APPLICABLE | `TSFamily.NotApplicable` | 未决 | 没有成员适用：给出的事实不足以让任何成员工作 |
| NO_ANSWER | `TSFamily.NoAnswer` | 未决 | 有成员适用，但都沉默 |
| ANSWER | `TSFamily.Answer` | 能发生（true）或不能发生（false） | 至少一个适用成员回答，没有相反回答 |
| CONFLICT | `TSFamily.Conflict` | 不输出判断 | 适用成员回答相反；在两个评价族上由 d1_no_conflict、pair_no_conflict 排除 |

对照 jdc-contract/1.2 第 4 节的五项输出：

| 项 | JDC | 本候选 |
|---|---|---|
| O-1 | 判断 | 四种结果之一；回答时附回答的成员 |
| O-2 | 用到的事实及其证据等级 | F-REC、F-SYS、F-RFC、F-CL0 中给出的那些；证据等级由提交方登记，v0.2 尚未登记（C6） |
| O-3 | 适用域 | 评价族的对象范围：EF-D1 为 D1，EF-PAIR 为两跳系统 |
| O-4 | 与独立结论比对的项目 | NOT_STARTED：没有独立结论可比 |
| O-5 | 解释的证据类别 | v0.2 的回答都是模型内的数学结论，不属于 E 或 E_cond；没有附加条件 |

## 4. 输出实例（TDS48）

| 实例 | 评价族 | 定理 | 对象 | 适用成员 | 结果 | 内容 |
|---|---|---|---|---|---|---|
| IN-1 | EF-D1 | `TSEval.D1.skip2_out` | D1 执行 skip2 的记录（两条报文之间丢了两个字节），无系统事实 | MT1、MTDB、MSD | ANSWER | Q-CROSS：true（MT1）；Q-END：false（MT1）。MTDB 沉默，MTDA 不适用 |
| IN-2 | EF-D1 | `TSEval.D1.close4_out` | D1 执行 close4 的记录（读四个字节后关闭） | MT1、MTDB、MSD | ANSWER | Q-CROSS：false（MSD 与 MT1 一致）；Q-END：true（MT1） |
| IN-3 | EF-D1 | `TSEval.D1.close4_sd_undecided` | 同 IN-2，只用 MSD | MSD | NO_ANSWER | Q-END 未决：MSD 适用而沉默；原因是 SD 的判断不决定 Q-END |
| IN-4 | EF-D1 | `TSEval.D1.bare_out` | 任意运行，不给事实 | 无 | NOT_APPLICABLE | 两个问题都未决：没有成员适用 |
| IN-5 | EF-D1 | `TSEval.D1.system_out` | 没有执行记录，只有系统事实，decideAlpha 判为 Guaranteed | MTDA | ANSWER | 两个问题都回答 false（MTDA）；MT1 不适用 |
| IN-6 | EF-D1 | `TSEval.D1.system_undecided` | 同 IN-5，但 decideAlpha 没有判为 Guaranteed | MTDA | NO_ANSWER | 证据不足时未决：MTDA 适用而沉默 |
| IN-7 | EF-PAIR | `TSEval.Pair.rfc_pair_out` | 合规写出类接 RFC 后端 | MPAIR | ANSWER | CQ-PREFIX：false（不可能），由 MPAIR 给出 |
| IN-8 | EF-PAIR | `TSEval.Pair.cl0_pair_out` | nginx 模型前端接 cl0_all 后端 | MDEV | ANSWER | CQ-PREFIX：true（可能），由 MDEV 给出 |

IN-3 与 IN-6 是证据不足时的未决：成员适用，但它掌握的信息不决定答案。IN-4 是事实不足时的未决：没有成员适用。两者在输出中分开。

## 5. 重新审查七项 PARTIAL（TDS45）

对 v0.1 中数学解释为 PARTIAL 的七类逐类重新审查。只有给出模型内会发生的见证、且见证与该类现象的机制相同的，才记为 MODEL_EXPLANATION；只有「前提成立则安全」的定理，记为 GUARANTEE_ONLY，它不解释现象。逆否方向（发生了，所以某个前提不成立）只定位原因，要作为条件解释，须先按 JDC 4.4 对附加条件做五项审查，本轮没有做。

| 类别 | 名称 | v0.1 | v0.2 | 依据 | 理由 | 逆否方向的定位 | 条件 |
|---|---|---|---|---|---|---|---|
| HC-01 | TE/CL 混淆（CL.TE、TE.CL、TE.TE、CL.CL） | PARTIAL | GUARANTEE_ONLY | `TSCand.rfc_safe` | rfc_safe 只说明两个已形式化的 RFC 读法共同接受时一致；TE/CL 混淆的读法分歧本身没有成员见证 | 若两跳共同接受而边界不同，则至少一方不是已形式化的 RFC 读法 | OPEN（JDC 4.4 五项未审） |
| HC-02 | 行结尾与头部混淆（H-V、V-H） | PARTIAL | GUARANTEE_ONLY | `TSCand.compose_safe` | compose_safe 给出写出类在忠实闭包内的安全条件；H-V、V-H 的见证（TwoHop）不是成员定理 | 若后端读出转发之外的内容，则有写出不在后端的忠实闭包内 | OPEN（JDC 4.4 五项未审） |
| HC-03 | 响应拆分与响应队列 | PARTIAL | GUARANTEE_ONLY | `TSCand.resp_safe` | resp_safe 只说明经序列化闸门的代理不拆分响应；队列投毒的见证没有接入 | 若下游读出不同的响应，则序列化闸门不成立 | OPEN（JDC 4.4 五项未审） |
| HC-04 | HTTP/2 降级 | PARTIAL | GUARANTEE_ONLY | `TSCand.h2_safe` | h2_safe 只说明按数据长度写 Content-Length 的翻译安全；降级向量的见证没有接入 | 若翻译后读回的请求不同，则翻译没有按数据长度写 Content-Length | OPEN（JDC 4.4 五项未审） |
| HC-05 | CL.0、H2.0 | PARTIAL | MODEL_EXPLANATION | `TSCand.dev_refuted`、`TSEval.Pair.cl0_pair_out` | 见证在模型中给出：nginx 模型前端接 cl0_all 偏差后端，后端把一条转发请求读成两条；机制与 CL.0 相同。只覆盖 CL.0，H2.0 没有接入 | — | 见 TDS47 的假设对照 |
| HC-07 | Expect / 100-continue | PARTIAL | GUARANTEE_ONLY | `TSCand.time_safe` | time_safe 只说明服务器不跳过最终响应时安全；中止复用与跳过内容的见证没有接入 | 若读出错位，则某次服务器动作是跳过内容 | OPEN（JDC 4.4 五项未审） |
| HC-10 | 客户端侧 desync | PARTIAL | GUARANTEE_ONLY | `TSCand.brw_safe` | brw_safe 只在 ms 不含 POST 等前提下给出安全保证；客户端侧走私的见证没有接入 | 若浏览器连接上读出错位，则后端对 POST 也忽略正文，或 fetch 越出允许范围 | OPEN（JDC 4.4 五项未审） |

结果：GUARANTEE_ONLY 6 类，MODEL_EXPLANATION 1 类。六类降为只有安全保证。这些是开发阶段的依据分类，不是 JDC 的评价等级，也不产生历史评分。

## 6. 解释依据链（TDS46）

### TR-HC05（HC-05）

解释目标：在模型中，后端忽略 Content-Length 时把一条转发请求读成两条。

| 步骤 | 依据 | 内容 |
|---|---|---|
| FACT | `TSEval.Pair.obj` | 后端是 cl0_all 偏差读方，前端至少写出 nginx 模型的全部写出 |
| MEMBER | `TSCand.SD_pair` | 成员 MDEV，安全谓词与 MPAIR 相同（CR-1） |
| MEMBER_THEOREM | `TSCand.dev_refuted` | 安全谓词在该配置下不成立 |
| SOURCE | `BodyDev.cl0_backend_smuggles` | 见证：转发一条，后端读出 POST /x 与 GET /evil |
| SOURCE | `Kettle.cl0_needs_a_deviation` | 为什么需要偏差：在该载荷上任何 RFC 读法都读完正文，不留字节 |
| OUTPUT | `TSEval.Pair.cl0_pair_out` | 评价输出：回答 true（可能发生），由 MDEV 给出 |

## 7. 模型假设与公开开发材料（TDS47）

材料只取仓库内已有的公开开发文档；本项目不在真实软件或环境中复现。

| 编号 | 依据链 | 假设 | 材料 | 状态 | 限制 |
|---|---|---|---|---|---|
| AS-1 | TR-HC05 | 后端忽略全部请求的 Content-Length（cl0_all） | `docs/kettle-mapping.md` | OVER_APPROXIMATES | 公开描述中的 CL.0 多只在部分端点或方法上忽略正文；BodyDev 另有 cl0_methods、cl0_paths，v0.2 的事实 F-CL0 只接受 cl0_all |
| AS-2 | TR-HC05 | 前端是 nginx 1.31.10 proxy 模块的请求方向模型（Pair.ngx_front） | `docs/pair-nginx-haproxy.md` | MODEL_ONLY | 模型读源码写成，由差分测试核对；本项目不在真实环境复现 |
| AS-3 | TR-HC05 | 载荷是 Kettle 的 CL.0 形状（Content-Length: 31，正文是一条完整请求） | `docs/kettle-mapping.md` | MATCHED | 只证明了这一个载荷；没有对一般载荷的刻画 |
| AS-4 | TR-HC05 | 一条连接，后端用 strict Profile 读 | `docs/pair-nginx-haproxy.md` | MODEL_ONLY | 连接复用、超时与多跳没有进入这一见证 |

状态：MATCHED 与公开描述相符；OVER_APPROXIMATES 比公开描述宽；MODEL_ONLY 只在模型内成立；UNCHECKED 未对照。

## 8. JDC 1.2 提交草案（TDS49）

`TD-SIGMA-0.2-DRAFT`，状态 DRAFT，层次 系统层。成员分属执行观察层（MT1、MTDB、MSD）、组件描述实例与系统层；整体按系统层提交，执行级接口由 EF-D1 给出。未写入 evidence/jd/candidates/registry.json；登记表由 JD 维护，正式提交在预审之后。

| 字段 | 内容 | 状态 |
|---|---|---|
| C1 | 12 个成员的 Profile 类型（TSCand.P）；定义闭包没有度量 | PARTIAL |
| C2 | EF-D1：执行记录与系统事实；EF-PAIR：前端写出类与后端事实。观察由提交方给出 | PARTIAL |
| C3 | 成员内 sys_i（TSCand.sys）；跨成员组合不定义 | PARTIAL |
| C4 | SD_Σ（TSCand.SDSig）；与 Q-CROSS、Q-END 的对应只有 MT1、MTDB、MSD、MTDA，见 v0.1 alignment | PARTIAL |
| C5 | EF-D1 在 D1 上；EF-PAIR 在 D1 之外的两跳系统；其余六个成员不在任何评价族 | PARTIAL |
| C6 | OPEN：事实 F-SYS、F-RFC、F-CL0 的取值来源与证据等级没有登记 | OPEN |
| C7 | OPEN：六个维度没有度量 | OPEN |
| C8 | 四种结果与五项输出（TSEval，output_fields）；ET-EXPLAIN 的适配程序没有 | PARTIAL |
| C9 | OPEN：五类独立性没有逐项审计 | OPEN |
| C10 | 成员的 missing、v0.1 报告第 10 节、本报告的限制；反例：TSCand.dev_refuted、JDCarrier.sd_verdict_not_end | PARTIAL |

| 复杂度 | 内容 |
|---|---|
| 描述 | OPEN |
| 观察 | OPEN |
| 组合 | OPEN |
| 域识别 | 适用关系只看事实是否给出（TSEval.D1.d1_blind）；识别事实本身的成本 OPEN |
| 判定 | EF-D1 中 MT1、MTDB 可计算，MSD 与 MTDA 的判断是命题；OPEN |
| 证明 | OPEN |

| 独立性 | 状态 | 依据 |
|---|---|---|
| 定义 | OPEN | TSCand 的定义闭包没有做目标、判定与案例标识的审计 |
| 参数 | OPEN | 非通用参数（ms、偏差、前端模型）的来源没有登记 |
| 研究域 | OPEN | EF-PAIR 是子域；它是否在知道被比较实现的行为后选定，没有登记 |
| 机制事实 | OPEN | F-CL0 依赖 nginx 模型与偏差参数，来源审计没有做 |
| 评价数据 | OPEN | 设计者接触过 docs/kettle-mapping.md 等公开开发材料，须逐项登记为既往接触 |

相对 v0.1 准入差距的变化：

| 项 | v0.1 | v0.2 | 说明 |
|---|---|---|---|
| C6 | OPEN | OPEN | 未改变 |
| C8 | NOT_STARTED | PARTIAL | 四种结果、事实驱动的适用关系与输出实例已有；ET-EXPLAIN 适配程序没有 |
| ET-VERDICT | PARTIAL | PARTIAL | EF-D1 可以接收 D1 执行记录并给出判断；去标识化记录的提交格式没有定义 |
| ET-EXPLAIN | NOT_STARTED | NOT_STARTED | 未改变：没有冻结的适配程序与参数规则 |
| FREEZE | NOT_STARTED | NOT_STARTED | 未改变 |

## 9. 进展评价与下一步（TDS50）

预审：NOT_READY。下一步：

- 为 F-REC、F-SYS、F-RFC、F-CL0 登记取值来源与证据等级（C6）。
- 按五类做独立性审计（C9）。
- 为 MBRW、MTIME、MH2 写出到共同问题的对应，使它们进入评价族。
- F-CL0 改为接受 cl0_methods、cl0_paths，收窄 AS-1。
- 为 GUARANTEE_ONLY 的类别接入已有见证，或按 JDC 4.4 审查逆否方向的条件。

LR-IV-A 的建议只登记，等 PR #575 合入后改为采用：

| 编号 | 内容 | 状态 |
|---|---|---|
| LE-21 | 八步检查用于实际发生的压缩，不作为构建候选的前置条件 | PENDING_MERGE |
| LE-22 | 允许未来事实所需信息保留在局部扩展 | PENDING_MERGE |
| LE-23 | 删除理论时须保持判断（LR-F33） | PENDING_MERGE |
| LE-24 | Strong 提升必须排除竞争解释被误删 | PENDING_MERGE |

## 10. 局限

- 只有六个成员进入评价族；MRFC、MPS、MBRW、MTIME、MH2、MRESP 还不能回答共同问题。
- 事实由提交方给出。v0.2 证明的是给定事实时回答为真，没有证明事实本身可以从独立材料获得，也没有登记它们的证据等级。
- MSD 与 MTDA 的判断是命题，不是可执行的判定；EF-D1 中只有 MT1、MTDB 可以直接计算。
- 唯一的模型解释（HC-05）建立在一个过宽的后端假设（AS-1）和只在模型内成立的前端（AS-2）上。

## 11. 复现

```sh
make check-td-sigma
dune build theories/TSEval.vo
```
