# TD-L2-II-D：TD-Σ L2 候选冻结说明（TDL2-41–TDL2-50）

按 #605、#609 交叉评审的安排，本轮给出第一份可以冻结的 TD-Σ 候选说明，尽量不新增理论。允许 UNDERDETERMINED，不强行实例化；不追求研究者自由度为零，只要求选择透明、可审查、与结果无关；允许冻结一个有限但定义清楚的候选。HO-1–HO-6 归 SC，不阻塞 TD；冻结后的独立泛化评价归 JD/EB。

登记在 [`evidence/td-sigma/l2-ii-d.json`](../evidence/td-sigma/l2-ii-d.json)，由 `make check-td-sigma` 检查。新定理在 [`theories/TSL2D.v`](../theories/TSL2D.v)：`TSL2D.l22_profiles`、`l22_tprofiles`、`l22_close`、`ngx_fwd_part_unused`，都不含公理。冻结清单在 [`evidence/td-sigma/c1/manifest.json`](../evidence/td-sigma/c1/manifest.json)（F20）。

**结论。** 候选 TD-Σ-L2-C1 由 9 个候选定义、14 个参数、IR-1–IR-7 与 PR-1–PR-6 组成。按冻结规则重新检查四项：L2-2、L2-3 可以实例化，L2-1（缺组件）与 L2-4（只有固定见证）是 UNDERDETERMINED。开发集 20 个选择点，研究者 10，直接事实 0，假设 2，推出 2，默认 6；冻结规则下 17 个选择点，研究者 4，直接事实 1，假设 3，推出 1，默认 8，另有 5 个元素不能确定。由假设确定的 3 个可以重复，但不独立于来源。冻结判断：**YES**，阻塞集合为空。建议在交叉评审后把 TD-Σ-L2-C1 作为有限候选冻结：冻结的是目录、参数空间、规则与原则，不是四项的结论。冻结后的泛化评价由 JD/EB 做；评价应把 UNDERDETERMINED 当作一个结果计入，不当作失败或排除。

## 任务

| 编号 | 工作 | 状态 | 登记 |
|---|---|---|---|
| TDL2-41 | 完成 F14–F17 | DONE | fixes；l2-ii-c 的 decided_by、scope、freeze、IR-7 |
| TDL2-42 | 整理候选组件模型目录，写明适用域与证据等级 | DONE | catalog |
| TDL2-43 | 区分进入候选理论的定义与历史案例的固定见证 | DONE | catalog 的 status、witnesses |
| TDL2-44 | 冻结允许的参数空间，写明默认值的依据 | DONE | parameters |
| TDL2-45 | 制定材料不足、证据冲突与多个模型适用时的判断原则 | DONE | principles、outcomes、missing_kinds |
| TDL2-46 | 区分开发阶段与冻结评价阶段的参数调整权限 | DONE | permissions |
| TDL2-47 | 用冻结规则重新检查四项登记的一致性 | DONE | recheck |
| TDL2-48 | 重新统计研究者自由度，区分历史假设与独立事实 | DONE | freedom |
| TDL2-49 | 提交 TD-Σ L2 候选冻结说明草案 | DONE | spec |
| TDL2-50 | 给出冻结建议与未解决问题，等待交叉评审 | DONE | freeze、open_issues、handoff |

## 1. 评审修改 F14–F20（TDL2-41）

- **F14**（HIGH，l2-ii-c decided_by、retrospective、freedom）：decided_by 分为 FACT、HYPOTHESIS、DERIVED、DEFAULT、RESEARCHER、CONSTRAINT。L2-1 IR-2（FA-1b）与 L2-3 IR-2（FA3-1a）改为 HYPOTHESIS，两项写方推出的数量改为 DERIVED；freedom 另计 repeatable 与 independent，由假设确定的参数计入前者、不计入后者。重新统计：20 个选择点，研究者 10，直接事实 0，假设 2，推出 2，默认 6。
- **F15**（HIGH，l2-ii-c boundary、scope、explanation；检查器）：范围只由边界规则决定。范围内允许已解释、部分解释（登记理由）、未覆盖（登记理由），范围外为 OUT。GENERAL_FORM 不再是范围外的类别：L2-4 P3 改为范围内未覆盖并登记理由，L2-3 P3（重述）登记理由。
- **F16**（HIGH，l2-ii-c freeze；检查器 freeze_check）：每个条件有角色 REQUIRED 或 ADVISORY（FZ-2 为 ADVISORY）。检查器由角色与状态算出阻塞集合，要求登记的 blocking 与之相等；YES 当且仅当阻塞集合为空；保留 F13 的检查（不能为空、不能缺编号、不能重复）。
- **F17**（MEDIUM，l2-ii-c IR-7 的 phases、phase；permissions）：IR-7 分为开发阶段与冻结评价阶段：冻结阶段禁止修改模型定义与默认规则；看到目标结果后重新选择参数不计入独立泛化；按预登记规则实例化与预登记的完整对照两阶段都允许。四项登记是开发集，不追溯降级。
- **F18**（HIGH，parameters 的 basis_kind、finite；pr4_cases；comparison；TSL2D.l22_tprofiles）：PR-4 改为确定的五种情况（PC-1–PC-5），由每个参数登记的依据类别与空间是否有限决定，不再依赖“是否清楚”的判断；PR-2、PR-3、PR-4 比较的是每项主张预登记的观察命题（comparison）。按新规则补上 L2-2 转换 Profile 的完整对照（TSL2D.l22_tprofiles）；在 L2-2 的固定配置上连接字段是转折点（TSL2D.l22_close），它的默认值 CfNone 按最终评审登记为 RULE（IR-6 的建模默认，参考 RFC 9112 的持久连接语义），不是 SPEC；L2-4 的 nginx 读方限值没有依据、空间无限，改为 OPEN。
- **F19**（MEDIUM，theories/TSL2D.v 的说明；报告第 6 节；入口片段）：TSL2D 的定理证明的是 Excess(R, x, 1) 与 Exact(R, x', 1)：Excess 只说读出的请求多于一条，不说恰好两条。措辞收紧为“两项观察均保持成立”。
- **F20**（HIGH，evidence/td-sigma/c1/manifest.json；check-td-sigma.py --freeze-c1）：登记 C1 的冻结清单：九个候选定义的源文本散列、参数空间与默认规则、IR-1–IR-7、PR-1–PR-6、评价边界的散列，开发集与独立评价材料的区分，冻结后修改的版本迁移规则。合并提交 SHA 在 #611 合入后由 TDL2-51 登记；清单冻结后任何散列变化都由检查器拒绝，修改只能提出 C2。

F18–F20 是 #611 交叉评审要求的冻结前收尾。F14–F17 改在 [`td-sigma-l2-ii-c.md`](td-sigma-l2-ii-c.md) 与它的登记里；检查器的冻结判断（`freeze_check`）由 TD-L2-II-C 与本轮共用。

## 2. 候选组件模型目录（TDL2-42、TDL2-43）

证据等级：`CONTRACT`（模型写出的字节经外部合同接到实现代码（v0.6 的 CX-1））；`SPEC`（按 RFC 9112 的规则定义（Exec.spec 与 Profile））；`MODEL`（按文档与公开描述写的有参数模型，没有接到代码）；`WITNESS`（为一个历史现象写出的固定对象，不是一般模型）。

| 编号 | 定义 | 角色 | 状态 | 证据 | 适用域 | 输入 | 输出 | 参数 |
|---|---|---|---|---|---|---|---|---|
| CM-W1 | `Pair.ngx_fwd` | `WRITER` | `CANDIDATE` | `CONTRACT` | nginx 作为 HTTP/1.1 前端的 proxy_pass 转发：替换 Host、去掉隐藏字段、内容按 Content-Length 重新分帧，或在不缓冲时按块转发 | NgxReq.ngx_req 读出的方法、目标、字段、是否分块与内容 | ReqFwd.qwrite | `PA-W1a`、`PA-W1b`、`PA-W1c` |
| CM-W2 | `H2Stream.front_progressive` | `WRITER` | `CANDIDATE` | `MODEL` | 一般的 HTTP/2 到 HTTP/1.1 逐步转发转换器（不针对具体产品） | HTTP/2 消息的字段、数据与尾部字段 | 字节串与事后发现的不合法标志 | `PA-W2a`、`PA-W2b`、`PA-W2c`、`PA-W2d` |
| CM-W3 | `NgxNgx.uri_write` | `WRITER` | `WITNESS` | `WITNESS` | 带变量的 proxy_pass 把一条固定的解码路径写进请求行 | 无（固定写出） | ReqFwd.qwrite | — |
| CM-R1 | `CompInst.spec_view_mr` | `READER` | `CANDIDATE` | `SPEC` | 按 RFC 9112 解析的服务器或代理的一跳读方 | 一条连接上的请求方向字节 | CompStream.mreader 的视图（方法、目标、内容）与关闭标志 | `PA-R1` |
| CM-R2 | `BodyDev.be_xspec` | `DEVIATION` | `CANDIDATE` | `MODEL` | 在 RFC 读方上，对一部分请求把 Content-Length 当作 0（内容偏差） | 同 CM-R1 | ReqFwd.backend，经 ReqFwd.be_mr 成为 mreader（关闭标志丢掉） | `PA-R1`、`PA-R2` |
| CM-R3 | `NgxNgx.ngx_mr` | `READER` | `CANDIDATE` | `MODEL` | nginx 作为上游服务器读请求（NgxReq.ngx_req） | 同 CM-R1 | CompStream.mreader 的视图与关闭标志 | `PA-R3a`、`PA-R3b` |
| CM-N1 | `NgxUri.ngx_norm` | `NORMALIZER` | `CANDIDATE` | `MODEL` | nginx 对请求目标的解码与规范化 | 请求目标 | 解码结果 | — |
| CM-O1 | `TSL2B.Excess` | `OBSERVATION` | `CANDIDATE` | `SPEC` | 四项共同的观察：mstream 读出的请求多于参考数量（Exact 为等于） | mreader、fuel、字节、参考数量 | 命题 | `PA-O1`、`PA-O2` |
| CM-E1 | `CompStream.mstream` | `EXECUTION` | `CANDIDATE` | `SPEC` | 一条连接、一个字节串的反复读 | mreader、fuel、字节 | 读出的请求视图列表 | `PA-E1` |
| CM-P1 | `Refine.NoSmuggle` | `PROPERTY` | `CANDIDATE` | `SPEC` | 写方输出 qwrite 的系统上的前缀性质；与观察的连接是 TSL2B.excess_refutes | 写出的类、后端 | 命题 | — |

目录只收已有定义，本轮没有新增组件模型。适用域写的是模型能代表什么，不是它在哪个案例里用过；CM-W1 是具体组件（nginx）的模型，CM-W2 是一般模型，二者在冻结规则下的选取方式不同（IR-1）。

固定见证（不进入候选理论）：

- `TSL2.kw`（L2-1）：L2-1 的写出（由 CM-W1 在固定输入上算出）。
- `BodyDev.cl0_all`（L2-1）：CM-R2 偏差家族里 L2-1 用的取值。
- `H2Trans.evil_request`（L2-2）：L2-2 的 HTTP/2 消息。
- `TSL2X.w_get_cl`（L2-3）：L2-3 的载荷。
- `BodyDev.cl0_methods`（L2-3）：CM-R2 偏差家族里 L2-3 用的取值（[GET]）。
- `NgxNgx.uri_write`（L2-4）：L2-4 的手写写出（CM-W3）。

固定见证是历史案例的实例：它们可以在开发集的证明里出现，但不是候选理论的一部分；冻结评价阶段不能把一个新的见证当作组件模型使用（IR-7）。

## 3. 允许的参数空间与默认值（TDL2-44）

| 编号 | 属于 | 参数 | 空间 | 有限 | 默认 | 依据类别 | 依据 | PR-4 | 规则 |
|---|---|---|---|---|---|---|---|---|---|
| PA-W1a | CM-W1 | `buffering` | bool | 是 | `true` | `DOCUMENTED` | nginx 的 proxy_request_buffering 默认开启（Pair.v 的注释） | PC-1 | IR-3 |
| PA-W1b | CM-W1 | `part` | bytes -> list bytes，拼接还原内容 | 否 | `Pair.one_chunk` | `THEOREM` | 缓冲开启时不使用（TSL2D.ngx_fwd_part_unused）；不缓冲时没有依据，空间无限（PC-4） | PC-2 | IR-3 |
| PA-W1c | CM-W1 | `hostv` | 合法的 Host 值 | 否 | `Pair.ph` | `DOCUMENTED` | nginx 默认把 Host 设为上游名（$proxy_host），Pair.ph 代表上游名 | PC-1 | IR-3 |
| PA-W2a | CM-W2 | `mprofile` | {H2Msg.p_loose, H2Msg.p_strict} | 是 | `H2Msg.p_strict` | `NONE` | 没有先验依据，空间有限：按 PC-3 完整对照；L2-2 的消息上由 TSL2D.l22_tprofiles 覆盖 | PC-3 | IR-3 |
| PA-W2b | CM-W2 | `cap` | bool | 是 | 无 | `EVIDENCE` | 这是转换器的偏差本身，没有默认值：必须由机制事实或假设给出（IR-2）；材料没有给出时按 PC-3 对照两个取值，结果不同（TSL2B.l22_excess）即 PC-5 | PC-3 | IR-2 |
| PA-W2c | CM-W2 | `tprofile（连接字段以外）` | H2Trans.tprofile 的目标形式、路径、尾部字段、内容分帧、TE 五个字段（72 种） | 是 | `H2Trans.t_base` | `NONE` | 没有先验依据，空间有限：按 PC-3 完整对照；L2-2 的消息上由 TSL2D.l22_tprofiles 覆盖 | PC-3 | IR-3 |
| PA-W2d | CM-W2 | `tp_conn` | {CfClose, CfKeepAlive, CfNone} | 是 | `CfNone` | `RULE` | IR-6 预登记的建模默认值，参考 RFC 9112 第 9.3 节的持久连接语义；RFC 也允许发送方选择关闭连接，所以具体转换器加不加 Connection: close 仍是建模选择。在 L2-2 的固定配置上这个字段是转折点（TSL2D.l22_close）；材料写明关闭时取 CfClose | PC-1 | IR-6 |
| PA-R1 | CM-R1 | `q` | {Spec.strict, Spec.lenient} | 是 | `Spec.strict` | `SPEC` | RFC 9112 的符合读方是参照；偏差由 IR-2 的事实或假设给出 | PC-1 | IR-3 |
| PA-R2 | CM-R2 | `d` | BodyDev.BodyDev（任意方法与目标上的谓词） | 否 | 无 | `EVIDENCE` | 没有默认值：偏差必须由机制事实或假设给出（IR-2）；材料没有给出时空间无限，按 PC-4。没有偏差的读方用 CM-R1，不用 CM-R2 | PC-4 | IR-2 |
| PA-R3a | CM-R3 | `lim` | nat | 否 | `NgxNgx.lim0` | `NONE` | 模型登记的值（NgxReq.lim0 = 4096），没有文档或定理依据，空间无限：材料没有给出时按 PC-4 为 UNDERDETERMINED | PC-4 | IR-3 |
| PA-R3b | CM-R3 | `early` | bytes -> bytes -> bool | 否 | `NgxNgx.no_early` | `RULE` | IR-6 的环境默认：没有提前应答 | PC-1 | IR-6 |
| PA-O1 | CM-O1 | `n` | nat | 否 | 无 | `RULE` | 由 IR-5 给出：写方输出 qwrite 时是 length ws（DERIVED）；否则是材料描述的客户端请求条数（DEFAULT，一条客户端消息转发为一条请求） | PC-1 | IR-5 |
| PA-O2 | CM-O1 | `fuel` | nat | 否 | `S (length x)` | `RULE` | 每次读至少消耗一个字节，所以足够读完；不是选择点 | PC-1 | IR-6 |
| PA-E1 | CM-E1 | `environment` | 一条连接、一个字节串 | 否 | `一条连接、一次读` | `RULE` | IR-6 的默认；偏离要有事实 | PC-1 | IR-6 |

依据类别：`DOCUMENTED`（组件文档写明的默认值）；`SPEC`（RFC 9112 的规定（规范本身确定取值））；`RULE`（评价契约在评价之前登记的建模默认（IR-3、IR-5、IR-6）；可以参考规范语义，但取值本身是建模选择）；`THEOREM`（已有参数无关性定理，在定理覆盖的范围内）；`EVIDENCE`（必须由事实或假设给出（IR-2）；材料没有给出时按 NONE 处理）；`NONE`（没有依据）。

没有默认值的参数有三个：转换器的偏差 cap 与读方偏差 d（由 IR-2 的事实或假设给出），参考数量 n（由 IR-5 给出）。

## 4. 材料不足、证据冲突与多个模型适用（TDL2-45）

结果：`INSTANTIATED`（每个元素都由冻结规则确定）；`UNDERDETERMINED`（至少一个元素不能由冻结规则确定：不强行实例化，写明缺哪类证据）。

缺失证据的类别：`COMPONENT`（材料没有点名组件，目录里也没有覆盖这一角色的一般模型）；`MECHANISM`（结论依赖的偏差没有机制事实或假设）；`CONFLICT`（来源之间冲突，且各取值给出不同结果）；`MODEL_DISAGREEMENT`（多个适用的模型给出不同结果）；`SENSITIVE_PARAMETER`（材料没有给出的参数在允许空间里改变结果（PC-5））；`UNRESOLVED_PARAMETER`（材料没有给出的参数没有依据，且不能完成规定的对照（PC-4））；`NO_CANDIDATE`（需要的组件只有固定见证，没有候选定义）。

- **PR-1**（`INSUFFICIENT`）：材料不足以确定一个元素时，结果是 UNDERDETERMINED，并写明缺的证据类别；不用研究者的选择补上。目录里有覆盖这一角色的一般模型（适用域不针对具体产品）时可以用它，并在 E 维度登记为一般模型。
- **PR-2**（`CONFLICT`）：来源冲突时，每个取值都实例化（预登记的对照）。结果（comparison 的观察命题）相同则 INSTANTIATED 并登记全部来源；结果不同则 UNDERDETERMINED（CONFLICT），写明来源。
- **PR-3**（`MULTIPLE_MODELS`）：多个候选模型的适用域都覆盖材料时，全部实例化。结果（comparison 的观察命题）一致则 INSTANTIATED 并列出全部模型；不一致则 UNDERDETERMINED（MODEL_DISAGREEMENT）。不选给出目标结果的那个。
- **PR-4**（`SILENT_PARAMETER`）：材料没有给出的参数按 pr4_cases 的 PC-1–PC-5 处理，由参数登记的依据类别与空间是否有限决定；比较的是 comparison 的观察命题。
- **PR-5**（`NO_WRITER`）：主张的两跳读同一段客户端字节、没有转发时，写方登记为 NOT_APPLICABLE。这样的主张只能得到 OBSERVATION_ONLY 的 SD 评级：Refine.NoSmuggle 是关于写出的性质。
- **PR-6**（`WITNESS_ONLY`）：需要的组件只有固定见证时，结果是 UNDERDETERMINED（NO_CANDIDATE）；冻结评价阶段不能为它写新的定义。

PR-4 的五种情况（F18）：

| 编号 | 情况 | 处理 | 结果 |
|---|---|---|---|
| PC-1 | 默认值有既有依据（DOCUMENTED、SPEC、RULE） | 取默认值，登记依据 | `INSTANTIATED`（DEFAULT） |
| PC-2 | 已有参数无关性定理，且实例在定理范围内（THEOREM） | 取默认值，引用定理 | `INSTANTIATED`（DERIVED） |
| PC-3 | 没有依据（NONE，或材料没有给出的 EVIDENCE），且允许空间有限 | 按预登记规则完整对照：取所有这类参数允许取值的全部组合，其他参数取冻结值 | `INSTANTIATED`（DERIVED） |
| PC-4 | 没有依据，且不能完成规定的对照（空间无限，或对照没有完成） | 不取默认值 | `UNDERDETERMINED`（`UNRESOLVED_PARAMETER`） |
| PC-5 | 对照中不同的允许取值给出不同的评价结论 | 登记各取值的结论 | `UNDERDETERMINED`（`SENSITIVE_PARAMETER`） |

按顺序取第一种适用的情况；PC-3 的对照结论相同才是 INSTANTIATED，否则是 PC-5。basis_kind 与 finite 在参数登记里给出，所以哪一种情况适用不需要评价者判断。

**比较的对象。** PR-2、PR-3、PR-4 所说的结果一致：两个实例化“结果一致”，当且仅当每一条预登记的观察命题在两者下都成立或都不成立；只比较这些命题，不比较读出的请求内容或条数。观察命题是每项主张预登记的观察命题：读方 R、fuel、字节 x 与参考数量 n 上的 TSL2B.Excess，以及有对照时对照字节上的 TSL2B.Exact（CM-O1）。

## 5. 两个阶段的调整权限（TDL2-46）

动作层面的权限是 TD-L2-II-C 的 IR-7（F17）：

| 动作 | 开发阶段 | 冻结评价阶段 |
|---|---|---|
| 修改模型定义 | 允许，须登记 | 禁止 |
| 修改默认规则 | 允许，须登记 | 禁止 |
| 按预登记规则实例化 | 允许 | 允许 |
| 看到目标结果后重新选择参数 | 允许，须登记 | 可以做，但不计入独立泛化 |
| 预登记的完整对照 | 允许 | 允许 |

各要素：

| 规则 | 要素 | 开发阶段 | 冻结评价阶段 |
|---|---|---|---|
| IR-1 | `WRITER` | 可以选取或新写（新写登记为 MODEL_CHANGE） | 只能按适用域从目录的候选中选取；不能选取时按 PR-1、PR-3、PR-5、PR-6 |
| IR-2 | `DEVIATION` | 由事实或假设给出，可以在登记过的家族内量化 | 只由事实或假设给出；按 decided 登记 FACT 或 HYPOTHESIS |
| IR-3 | `PROFILE` | 可以偏离默认，须登记 | 取 parameters 的默认值；偏离要有事实或对照定理（PR-4） |
| IR-4 | `INPUT` | 由研究者选取，登记为 INPUT 条件 | 由研究者选取，但须在推导之前预登记；看到结果后更换不计入独立泛化 |
| IR-5 | `COUNT` | WRITER_GROUNDED 或 REFERENCE | 写方输出 qwrite 时取 length ws；否则取默认（一条客户端消息一条请求） |
| IR-6 | `ENVIRONMENT` | 默认，偏离要有事实 | 默认，偏离要有事实 |

## 6. 按冻结规则重新检查四项（TDL2-47）

| 主张 | 结果 | 缺 | 写方 | IR-1 | IR-2 | IR-3 | IR-4 | IR-5 | IR-6 |
|---|---|---|---|---|---|---|---|---|---|
| L2-1 | `UNDERDETERMINED` | `COMPONENT` | `OPEN` | `OPEN` | `HYPOTHESIS` | `DEFAULT` | `RESEARCHER` | `OPEN` | `DEFAULT` |
| L2-2 | `INSTANTIATED` | — | `CM-W2` | `FACT` | `HYPOTHESIS` | `DERIVED` | `RESEARCHER` | `DEFAULT` | `DEFAULT` |
| L2-3 | `INSTANTIATED` | — | `NOT_APPLICABLE` | `NA` | `HYPOTHESIS` | `DEFAULT` | `RESEARCHER` | `DEFAULT` | `DEFAULT` |
| L2-4 | `UNDERDETERMINED` | `NO_CANDIDATE`、`UNRESOLVED_PARAMETER` | `OPEN` | `OPEN` | `NA` | `OPEN` | `RESEARCHER` | `OPEN` | `DEFAULT` |

**L2-1。** IR-1：材料只写了前端使用 Content-Length（FA-1a），没有点名组件；CM-W1 是 nginx 的模型，适用域不覆盖未点名的前端，目录里没有一般的 HTTP/1.1 重新分帧写方（PR-1）；IR-2：FA-1b，结果反推；IR-3：PC-1：PA-R1 取 strict；IR-4：C-PAYLOAD，冻结阶段须预登记；IR-5：参考数量由写方得到，写方没有确定；IR-6：C-CONN。 开发集的结论在写方取 CM-W1 的条件下成立（TSL2B.l21_sd）；冻结规则不允许由研究者补上这个条件。

**L2-2。** IR-1：FA2-1 写明前端讲 HTTP/2 并降级；目录里覆盖这一角色的只有一般模型 CM-W2（PR-1），在 E 维度登记为一般模型；IR-2：FA2-2：前端降级时不核对 content-length，即 PA-W2b 的 cap = false；来源注明可能由结果推断。开发集把 IR-2 读成只管读方偏差而登记 NA，冻结规则下 IR-2 覆盖任一组件的偏差；IR-3：PC-3：PA-W2a 与 PA-W2c 没有依据、空间有限，完整对照由 TSL2D.l22_tprofiles 给出（两种消息 Profile、两种读方 Profile、连接字段之外的 72 种转换 Profile，两项观察都成立）；PA-R1 按 PC-1 取 strict；PA-W2d 按 PC-1 取 CfNone（IR-6 预登记的建模默认，参考 RFC 9112 的持久连接语义）；IR-4：C2-PAYLOAD，冻结阶段须预登记；IR-5：写方不输出 qwrite；一条客户端消息转发为一条请求，n = 1；IR-6：C2-CONN。

**L2-3。** IR-1：两跳读同一段客户端字节（C3-SAME），写方不适用（PR-5）；IR-2：FA3-1a；IR-3：PC-1：PA-R1 取 strict；IR-4：C3-PAYLOAD，冻结阶段须预登记；IR-5：没有写方；一条客户端请求，n = 1；IR-6：C3-SAME。 SD 评级上限：`OBSERVATION_ONLY`。

**L2-4。** IR-1：材料点名 nginx，但需要的写方（由配置算出的带变量 proxy_pass 写出）只有固定见证 CM-W3（PR-6）；IR-2：上游没有偏差；IR-3：上游是 CM-R3，不用 Profile；PA-R3b 按 PC-1 取默认，PA-R3a（lim）没有依据、空间无限，按 PC-4 不能确定；IR-4：C4-PAYLOAD，冻结阶段须预登记；IR-5：参考数量由写方得到，写方没有候选定义；IR-6：rd1 一次读。 开发集的结论（TSL2B.l24_excess、TSL2B.l24_shape）不变；冻结评价阶段遇到同类材料会得到 UNDERDETERMINED，直到目录里有由配置算出写出的候选。

按冻结规则，四项中两项可以实例化（L2-2、L2-3），两项是 UNDERDETERMINED（L2-1 缺组件，L2-4 只有见证，读方限值也没有依据）。这是规则一致适用的结果，不是对开发集的降级：开发集的定理与评级不变（F17）。规则本身不需要修改；发现一处开发集的登记不一致（L2-2 的 IR-2）。

L2-2 的 Profile 不再是研究者的选择。`TSL2D.l22_profiles` 证明：在固定输入及消息 Profile（`p_loose`、`p_strict`）与读方 Profile（`strict`、`lenient`）的四种组合下，Excess 与 Exact 两项观察均保持成立（F19：`Excess` 只说读出的请求多于参考数量 1，不说恰好两条）。`TSL2D.l22_tprofiles` 把对照扩展到连接字段不加 `Connection: close` 的全部转换 Profile（216 种中的 144 种），按 PC-3 覆盖 PA-W2a 与 PA-W2c；`TSL2D.l22_close` 只在一个固定配置上证明：消息 Profile 取 `p_strict`、读方取 `strict`、转换 Profile 取 `t_base` 但连接字段改为 `Connection: close` 时，Excess 不成立。所以在 L2-2 的固定配置上连接字段 PA-W2d 是转折点；它不是对所有相关配置的一般定理。PA-W2d 的默认值 `CfNone` 登记为 RULE（PC-1）：这是 IR-6 预登记的建模默认，参考 RFC 9112 的持久连接语义，但 RFC 也允许发送方关闭连接，具体转换器的行为仍是建模选择。`TSL2D.ngx_fwd_part_unused` 表明缓冲开启时 nginx 写方不用 part（PA-W1b，PC-2）。

## 7. 研究者自由度（TDL2-48）

development 取自 l2-ii-c 的 freedom（F14 之后）；frozen 由 recheck 计算，OPEN 是冻结规则不能确定的元素，不计为选择点。研究者的选择在冻结阶段只剩 IR-4 的载荷，并须预登记。

| 主张 | 阶段 | 选择点 | 直接事实 | 假设 | 推出 | 默认 | 研究者 | 可重复 | 独立 | 未确定 |
|---|---|---|---|---|---|---|---|---|---|---|
| L2-1 | 开发 | 6 | 0 | 1 | 1 | 2 | 2 | 4 | 3 | — |
| L2-1 | 冻结 | 4 | 0 | 1 | 0 | 2 | 1 | 3 | 2 | 2 |
| L2-2 | 开发 | 5 | 0 | 0 | 0 | 1 | 4 | 1 | 1 | — |
| L2-2 | 冻结 | 6 | 1 | 1 | 1 | 2 | 1 | 5 | 4 | 0 |
| L2-3 | 开发 | 5 | 0 | 1 | 0 | 2 | 2 | 3 | 2 | — |
| L2-3 | 冻结 | 5 | 0 | 1 | 0 | 3 | 1 | 4 | 3 | 0 |
| L2-4 | 开发 | 4 | 0 | 0 | 1 | 1 | 2 | 2 | 2 | — |
| L2-4 | 冻结 | 2 | 0 | 0 | 0 | 1 | 1 | 1 | 1 | 3 |

开发集 20 个选择点，研究者 10，直接事实 0，假设 2，推出 2，默认 6；冻结规则下 17 个选择点，研究者 4，直接事实 1，假设 3，推出 1，默认 8，另有 5 个元素不能确定。由假设确定的 3 个可以重复，但不独立于来源。

## 8. 候选冻结说明草案（TDL2-49）

- 名称：TD-Σ-L2-C1（`DRAFT`）
- 范围：l2-ii-c boundary：请求方向，一条连接
- 组件：`CM-W1`、`CM-W2`、`CM-R1`、`CM-R2`、`CM-R3`、`CM-N1`、`CM-O1`、`CM-E1`、`CM-P1`
- 参数：`PA-W1a`、`PA-W1b`、`PA-W1c`、`PA-W2a`、`PA-W2b`、`PA-W2c`、`PA-W2d`、`PA-R1`、`PA-R2`、`PA-R3a`、`PA-R3b`、`PA-O1`、`PA-O2`、`PA-E1`
- 规则：IR-1、IR-2、IR-3、IR-4、IR-5、IR-6、IR-7；原则：PR-1、PR-2、PR-3、PR-4、PR-5、PR-6；结果：`INSTANTIATED`、`UNDERDETERMINED`
- 观察：TSL2B.Excess 与 TSL2B.Exact，在 CompStream.mstream 上；到 SD 的一步：TSL2B.excess_refutes（只对写方输出 qwrite 的系统）
- 阶段：冻结后进入 FROZEN：IR-7 的冻结列生效
- 不包括：固定见证（witnesses）、TD-L2-III、统一底层执行语义、完整实现精化、全部模型的 SD 对应、L3

限制：

- 写方目录只有一个具体组件模型（CM-W1）与一个一般模型（CM-W2）：未点名的 HTTP/1.1 前端与由配置算出的 nginx 写出都会得到 UNDERDETERMINED。
- 证据等级多为 MODEL；只有 CM-W1 有 CONTRACT。
- 载荷仍由研究者选取，靠预登记约束。
- Excess 到 SD 的一步只对 qwrite 写方成立（FZ-2，交给 SC）。

## 9. 冻结建议与未解决问题（TDL2-50）

TD-Σ-L2-C1 是否可以作为有限但定义清楚的候选冻结：`YES`。阻塞集合：—。blocking 等于角色为 REQUIRED 且状态不是 MET 的条件，按编号排列；answer 为 YES 当且仅当 blocking 为空。

| 编号 | 角色 | 条件 | 状态 | 依据 | 说明 |
|---|---|---|---|---|---|
| FZ-1 | `REQUIRED` | 观察层有共同的定理形式 | `MET` | `TSL2B.Excess`、`TSL2B.l21_excess`、`TSL2B.l22_excess`、`TSL2B.l23_excess`、`TSL2B.l24_excess` |  |
| FZ-2 | `ADVISORY` | 从观察到 SD 的一步有共同的结论 | `PARTIAL` | `TSL2B.excess_refutes` | 只对 qwrite 写方成立；推广归 SC（HO-6），不阻塞 |
| FZ-3 | `REQUIRED` | 写方模型的定义、适用域、输入输出语义、证据等级与允许参数空间都已写明，并且能在冻结规则下选取写方而不改变候选定义；没有写方的研究登记 NOT_APPLICABLE 并限制 SD 评级 | `MET` | `Pair.ngx_fwd`、`H2Stream.front_progressive` | catalog 与 parameters；recheck 的四项都按 IR-1 得到候选、NOT_APPLICABLE 或 UNDERDETERMINED，没有一项需要改定义 |
| FZ-4 | `REQUIRED` | 实例化规则已写出，在四项上一致适用，并能在材料不足、冲突与多模型时给出确定的结果 | `MET` | `TSL2D.l22_tprofiles` | IR-1–IR-7 与 PR-1–PR-6；PR-4 按 PC-1–PC-5 确定（F18）；recheck 没有修改规则，研究者的选择只剩预登记的载荷 |
| FZ-5 | `REQUIRED` | 解释责任的边界已明确，并与结果分开（F15） | `MET` | — | l2-ii-c boundary 与 scope |

FZ-3 按新定义满足：写方的选取由适用域与原则确定，不能选取时给出 UNDERDETERMINED，不需要研究者补选。FZ-4 满足：规则在四项上一致适用，研究者自由度从 10 降到 4，剩下的都是预登记的载荷。限制写在 spec 的 limits 与 open_issues。

**建议。** 建议在交叉评审后把 TD-Σ-L2-C1 作为有限候选冻结：冻结的是目录、参数空间、规则与原则，不是四项的结论。冻结后的泛化评价由 JD/EB 做；评价应把 UNDERDETERMINED 当作一个结果计入，不当作失败或排除。

未解决问题（都不阻塞冻结）：

- **OI-1**：目录没有一般的 HTTP/1.1 重新分帧写方：材料不点名前端时（如 L2-1）只能 UNDERDETERMINED。加入它是新理论，留到冻结之后的修订。
- **OI-2**：nginx 带变量 proxy_pass 的写出只有固定见证（CM-W3），没有由配置算出写出的定义。
- **OI-3**：载荷（IR-4）仍由研究者选取：冻结阶段靠预登记约束，检查器不能核对登记的时间。
- **OI-4**：三项偏差都由来源中的机制假设确定（HYPOTHESIS）：可以重复，但不独立于证据；E 维度的评级不会因冻结而提高。
- **OI-5**：Excess 到 SD 的一步只对 qwrite 写方成立；H2Stream 的输出接到 qwrite 归 SC（HO-5、HO-6）。
- **OI-6**：证据等级多为 MODEL：模型与真实组件的对应只有 CM-W1 有外部合同。
- **OI-7**：nginx 读方的限值 lim 没有文档或定理依据（PC-4）：用到 CM-R3 而材料不给出限值时都是 UNDERDETERMINED；补一条限值无关性定理是冻结之后的修订。

交给 SC：HO-1、HO-2、HO-3、HO-4、HO-5、HO-6（语义对应问题归 SC，不阻塞 TD 冻结）。交给 JD/EB：冻结后的独立泛化评价；按 IR-7 的冻结列，看到结果后重新选择的参数不计入。

## 10. 冻结清单（F20）

TD-Σ-L2-C1：`APPROVED`。#611 的交叉评审（2026-12-24，评审提交 9ed1e34）原则上批准 TD-Σ-L2-C1 作为第一版有限候选冻结，生效条件是 TDL2-F18–F20 完成并通过对应检查。基线：冻结基线是 #611 合入 main 的合并提交；由 TDL2-51 登记完整 SHA 并把 status 改为 FROZEN。之后清单的散列不能再更新（--freeze-c1 拒绝）。

散列：SHA-256。定义与定理散列其源文本（从声明的关键字到第一个后接空白的句点，定理到 Qed. 或 Defined.）；登记的部分散列按键排序的 JSON。只散列定义本身的文本：它用到的其他定义改变时不在散列里，由版本迁移规则约束（与 TD-α v1.0 散列整个文件不同，这里的定义分散在其他研究线也用的文件中）。清单登记 9 个候选定义、3 条参数依据定理与 17 个登记部分；`python3 scripts/check-td-sigma.py --freeze-c1` 写入散列，冻结后拒绝再写，检查器在任何散列变化时报错。

开发集：L2-1、L2-2、L2-3、L2-4，来源 SRC-CRLF2026、SRC-K2021、SRC-K2022、SRC-TOPCUOGLU2025、SRC-TREQS、SRC-WATCHFIRE2005。参与设计 C1 的开发集：四项主张与它们的来源。按 F17 它们不追溯降级，也不计入独立泛化。

独立评价材料：

- 独立评价的单位由 JD/EB 选取并预登记，不由 TD 选取。
- 不能来自开发集的来源，也不能是开发集四项主张的同一现象。
- TD 不读 EB 的封存材料；评价时 TD 只按 C1 的规则实例化，并登记每一步的依据。
- 看到评价结果后重新选择的参数不计入独立泛化（IR-7 冻结列）。

版本迁移：

- C1 冻结后不在原处修改：目录、参数空间与默认值、IR-1–IR-7、PR-1–PR-6、结果与缺失类别、评价边界的任何改变都是新版本 C2，并重新登记冻结清单。
- 已经用于独立评价的 C1 结论保留，与 C2 的结论分开报告。
- 只改措辞、不改变任何散列的修改（报告文字）可以在 C1 上做，并登记。
- C1 依赖而未散列的定义（散列规则之外）改变时，先判断是否影响 C1 的结论：影响则是 C2，不影响则登记说明。

## 暂缓

TD-L2-III、扩大历史案例集、统一底层执行语义、完整实现精化、全部模型的 SD 对应、新的复杂度评价框架、L3、泛化评价（JD/EB，冻结后）。
