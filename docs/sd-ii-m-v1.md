# SD-II-M：`DCore` 违反的独立安全意义（SD331–SD340，首轮整改稿）

**长期原则。** fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

**基线。** SD-II-L 已闭合（PR #660、#661）。`SKHist.DCore`（DCore v0.1）保持冻结基线及其全部定理。首轮评审（0ec4e20）有条件通过：批准 DCore v0.2 的整体结构作为候选，暂不冻结具体定义；本稿完成 SDII-F76–F81（第 10 节）。本阶段审查两个命题：

- **命题 A（是否过强）：** $\exists e,\ Legitimate(e)\land\neg DCore(e)$，`Legitimate` 由独立协议语义或预先指定的合法策略给出。
- **命题 B（违反是否有独立意义）：** $\forall e,\ WF(e)\land\neg Clause(e)\Rightarrow IndependentFact(e)$，逐条款证明。

Rocq 在 `theories/SMCore.v`，没有新公理，全部定理 Print Assumptions 闭合。登记在 `evidence/sd-ii-m/core.json`。

## 0. 结论

1. **五个条款都存在过度约束风险，已有抽象分离见证或策略、表示层面的论证；合法协议执行上的普遍误判结论尚未完整建立（SDII-F77）。** `Authorized` 只涉及策略声明，`Bind` 只涉及两层记录是否描述同一执行；`R1o` 与 `R7j` 的精确区间匹配拒绝一个按 RFC 条款应当允许的提前响应后关闭的抽象记录（`early_legit`）；`R3sem` 中按声明改变的部分是策略执行一致性（`gw_misdeclared`）。`early_legit` 足以证明两个候选严格分离，但它是抽象事件记录，没有机器证明它由完整合法的协议执行产生，留给 HF 的协议语义补齐。
2. **DCore v0.2 候选（评审批准结构）。** 结构候选 `SMCore.DCore02` = `R1p`（请求）∧ `R1p`（响应）∧ `R3keep` ∧ `R7p`；收紧的候选 `SMCore.DCore02t` 把 `R1p` 换成 `R1t`：读取非空，末次部分读取只在关闭标记为真时允许（SDII-F76）。执行域 `SMCore.Dom02` = `HIAdmit.Admissible` roles P ∧ `Bindp`（SDII-F79）。$DCore_{0.1}\Rightarrow DCore02$（`core_02`），$DCore_{0.1}\land NonEmptyReads(x_{sr})\land NonEmptyReads(x_{cr})\Rightarrow DCore02t$（`core_02t`；联合运行上读取非空由 `h1_nonempty` 给出），收紧候选推出结构候选（`core02t_02`），联合运行满足两者与 `Dom02`（`core02_h1`、`core02t_h1`、`dom02_h1`）。
3. **执行域没有排除目标违反（SDII-F78）。** 对任意事件记录，从事件记录取来源的视图记录满足 `Dom02`（`dom02_any`），所以四类事件事实在 `Dom02` 内都有成员（`facts_in_dom`）。
4. **命题 B 对保留的条款成立到结构事实（SDII-F80）。** `R1p` 不成立是四种区间事实之一，其中前三种是边界事实（`r1p_violation`）；`R7p` 不成立是三种情形之一，只有一种是已经发生的错误交付（`r7p_violation3`）。按评审裁决，DCore 承担结构异常与 HTTP 语义安全违反两层，不承担授权绕过等部署安全后果。
5. **历史对应保持（SD339、SDII-F81）。** 四项限定历史对应与 PH-42 的条件性对应在两个 v0.2 候选下都保持；其余 16 项逐项登记了依据（第 7 节）。证据等级没有变化：定义层 21/47、Kettle 16/24；限定历史对应 4、条件性 1。

| 条款 | 已知风险 | 命题 A | 命题 B | 建议 |
| --- | --- | --- | --- | --- |
| `R1o` | 精确消费要求可能强于独立安全要求 | 抽象分离见证：`early_legit`、`early_close` | 已证明（结构事实）：`r1p_violation`、`r1x_r1p` | 替换（`R1t`） |
| `Authorized` | 策略声明错误可能在没有实际异常行为时导致违反 | 策略层面的论证：`u2_unauth`、`bad_not_framed` | 无独立事实：`unauth_core` | 移入执行域前提（`Dom02`） |
| `R3sem` | 合法且无安全影响的语义差异可能被拒绝 | 策略层面的论证：`gw_misdeclared`、`sem_not_needed`、`http_pct_kept` | 按定义：`r3sem_char`、`r3keep_wire` | 替换（`R3keep`） |
| `Bind` | 观察记录不一致可能被误认为执行中的对象错位 | 表示层面的论证：`split_binding` | 无独立事实：`bindp_faithful` | 移入执行域前提（`Dom02`） |
| `R7j` | 精确区间匹配使正常的提前响应被判为归属错误 | 抽象分离见证：`early_legit` | 已证明（结构事实）：`r7p_violation3`、`r7j_r7p` | 替换（`R7p`） |

**命题 A 的实际证据（SDII-F77）。**

| 条款 | 已证明与未证明 |
| --- | --- |
| `R1o` | early_legit 是抽象事件记录：它区分 v0.1 与 v0.2，但没有机器证明它由一个完整合法的协议执行产生（WF 不验证报文语义、关闭或提前响应）；合法性依据是 RFC 9110 §10.1.1、RFC 9112 §9.6 的条款，留给 HF 的协议语义补齐 |
| `Authorized` | 证明的是：不合法的策略声明使正常传输违反 DCore；没有证明预先合法的策略产生错误判定 |
| `R3sem` | 获准修改的行为可以偏离声明（AsDeclared）；没有证明满足完整独立合法性要求的执行被拒绝；R3keep 的命题 A 没有找到 RFC 合法反例 |
| `Bind` | 两个形状一致的抽象记录可能不匹配；没有证明同一次忠实合法执行产生该错位 |
| `R7j` | 同一抽象记录；没有证明对应真实的合法终止与响应处理 |

## 1. 各条款保护的独立安全保证（SD331）

| 条款 | 保证 |
| --- | --- |
| `R1o` | 后端处理的每个请求恰由前端的一条报文的字节组成，从其起点开始，按次序一一对应（提交来源完整性） |
| `Authorized` | 无（只涉及策略声明） |
| `R3sem` | 没有组件被允许改变的方面，在后端报文与其来源之间相同（语义一致）；被允许的改变按声明进行（策略执行一致） |
| `Bind` | 两层记录描述同一执行（表示良构） |
| `R7j` | 每个响应交给它所回答的请求 |

评审裁决的层次：结构异常（区间、顺序、来源关系）与 HTTP 语义安全违反（独立的消息来源、语义及归属保证失效）由 DCore 承担；部署安全后果（授权绕过、信息泄露等）不由 DCore 承担；实现对应由 IV 负责。纯粹的观察记录错误或策略声明错误不升级为第二层。

## 2. `R1o`：精确消费、消费来源、提交来源与终止（SD332、SD333，SDII-F76）

- **协议精确消费**（`R1Exact`）：每次读取恰是一条写出。
- **消费来源完整性**（SD-II-F `ConsumptionOrigin`，PAIR 模型）：对正常关闭过强（`close_not_origin`），与联合执行没有桥接。
- **提交来源完整性**（`R1p`）：第 $j$ 个读取从第 $j$ 条写出的起点开始、不越出它，只有最后一个读取可以提前结束。$R1Exact\Rightarrow R1p$（`r1x_r1p`）。

**末次读取不等于合法终止。** `R1p` 只说最后一个被观察到的读取可以是前缀，没有说连接关闭了。区分如下：

| 情形 | 形式化 |
| --- | --- |
| 末次观察 | jexec 的最后一个读取；R1p 允许它是前缀，R1t 不允许（除非关闭标记） |
| 合法终止 | 提前的最终响应后关闭（RFC 9110 §10.1.1、RFC 9112 §9.6）：关闭标记 cs = true |
| 真正关闭 | jexec 没有关闭事件；关闭标记是外部观察，与 HS 的关闭、放弃事件的对应没有证明 |
| 剩余字节被放弃 | SD-II-F 在 HS 上证明：先放弃再关闭可达（SFDiscard.terminal_abandon），关闭后不再提交（SFDiscard.closed_no_commit），被放弃的字节此后不进入提交区间（SFDiscard.abandoned_stays） |
| fuel 耗尽或执行前缀 | 关闭标记为假：末次部分读取不被接受（early_close 的第二部分） |

`R1t` w r cl = `R1p` ∧ `NonEmptyReads` ∧（末次读取是严格前缀 ⇒ cl）。`early_close`：`early_legit` 的记录在后端关闭标记为真时满足 `DCore02t`，为假时不满足：没有关闭的部分读取可能只是更长执行的一个前缀。非空读取与 SD-II-F `consumption_iff` 的 `NonEmpty` 一致；联合运行上读取非空（`h1_nonempty`）。

**两个方向分别审查。** 请求方向：后端回答后关闭，剩余字节被放弃（cs），依据 RFC 9110 §10.1.1 与 RFC 9112 §9.6。响应方向：前端读到部分响应后关闭（cc）；部分响应不是完整响应，本轮只给出结构，不主张其合法性。关闭标记是外部观察，它与 HS 的关闭与放弃事件（`terminal_abandon`、`closed_no_commit`、`abandoned_stays`）的对应没有证明。

**命题 B（`r1p_violation`，SDII-F80）。** 写出不重复且互不重叠时，`R1p` 不成立推出四种区间事实之一：读取多于写出；某个读取不从对应报文的起点开始；某个读取越过对应报文的结尾；某个非最后读取提前结束。前三种是边界事实。第四种只是区间关系：剩余字节是否成为下一请求的开头，还需要相继消费、连续性与没有放弃字节等前提。

## 3. `Authorized`：策略可接纳性（SD334）

`unauth_core`：¬`Authorized` P 使任何执行都违反 `DCore`。`u2_unauth`：传输与归属都正确的联合运行 `u2`，在声明错误的策略 `t_bad` 下违反 `DCore`（`bad_not_framed`）。这证明了不合法的策略声明使正常传输违反 DCore，没有证明预先合法的策略产生错误判定。按裁决移入执行域前提；`Dom02` 采用比 `Authorized` 更强的 `HIAdmit.Admissible`（第 4 节）。

## 4. `R3sem`：语义一致、按声明改变与授权范围（SD335，SDII-F79）

`r3sem_char`：在 `Authorized` 且授予可判定时，`R3sem` ⇔ `R3keep` ∧ `AsDeclared`。`gw_misdeclared`：被授予路径的网关不按声明改写，`R3keep` 成立而 `R3sem` 不成立。`AsDeclared` 按裁决作为辅助的策略执行规约。

| 问题 | 回答 |
| --- | --- |
| Granted 表达任意修改权限还是特定转换权限 | HISem.step 的 granted 是方面集合上的修改权限，edit 是声明的转换；R3keep 只约束未授予的方面，AsDeclared 约束授予方面按 edit 改变 |
| Authorized 是否只表示声明与权限范围相容 | 是：Framed 只说声明的转换不改变未授予的方面 |
| 普通 Wire 步骤能否被任意赋予修改权限 | 在 HIAdmit.Admissible 下不能：Wire 的 role_basis 是 NoBasis，任何授予都被排除（HIAdmit.not_granted）；所以 Dom02 采用 Admissible 而不是 Authorized |
| Wire 步骤上 R3keep 是否与 R3sem 等价 | 是（r3keep_wire） |

`r3keep_wire`：`Admissible`（全部为 `Wire`）时 `R3keep` ⇔ `R3sem`。限制：Proxy、Gateway 步骤上授予方面的任意变化不受 R3keep 约束，只受辅助规约 AsDeclared 约束；这些步骤的语义合法性没有在 DCore 中表达。

**命题 A 对 `R3keep`。** SD-II-G 的见证（`sem_not_needed`、`http_pct_kept`）不是 RFC 合法执行（百分号编码的保留字符与其解码形式不等价）；没有找到 RFC 合法执行违反 `R3keep`，也没有证明不存在。

**命题 B 对 `R3keep`（SDII-F80）。** `R3keep` 不成立是 ¬∀ 形式；从中提取一个具体的不同方面需要经典逻辑，或在有限的方面集合上可判定，与 SD-II-I 对 `RespCoverL`、`CheckDuty` 的处理相同。

## 5. `Bind` 与执行域（SD336、SD337，SDII-F78）

`bindp_faithful`：视图层的来源取自事件层、并标记它处理的读取时，`Bindp` 按构造成立。`SJJoint.split_binding` 说明的是两个形状一致的抽象记录可能不匹配，没有证明同一次忠实合法执行产生该错位。`BindRep` 与按位置的 `Bindp` 移入执行域前提。

**执行域非空。** Dom02 不排除任何事件记录：对任意 x，从事件记录取来源的视图记录 e_ind 满足 Dom02（dom02_any）；所以四类事件事实在 Dom02 内都有成员（facts_in_dom）；联合运行满足 Dom02（dom02_h1）。e_ind 的来源取自 req_srcp，不预设来源正确：结构异常处 req_srcp 为 None，视图层该报文没有来源，Bindp 仍成立；这不是事后指定的视图关系。限制：视图层允许一条报文有多个来源或其他来源时，按位置的 Bindp 会拒绝该执行；本轮的视图层都是单来源。

## 6. `R7j` 与真实的响应归属错误（SD338，SDII-F80）

`R7j` 经由精确区间匹配追溯响应来源，`R7p` 按位置追溯，精确传输下与 `R7j` 一致（`r7j_r7p`）。`r7p_violation3`：`WF` 且两方向 `R1p` 时，`R7p` 不成立推出三者之一：响应不回答后端的任何读取（生产来源不存在）；前端没有把它分配给任何请求；前端把它分配给不是它所回答的请求。只有第三种是已经发生的错误交付。按位置的对应依据 RFC 9112 §9.3.2：服务器可以并行处理流水线请求，但必须按收到请求的次序发送响应。`inversion_r7p`：生产逆序直接违反 `R7p`，不需要传输前提；这是历史事件谓词到新定义违反的数学蕴含，PH-42 的历史事实仍是条件性。

## 7. 历史对应的回归与逐项登记（SD339，SDII-F81）

| 单元 | 事件谓词 | v0.1 定理 | v0.2 定理（`DCore02`、`DCore02t`） | 状态 |
| --- | --- | --- | --- | --- |
| PH-01 | `StartInside` | `ph01_core` | `ph01_02`、`ph01_02t` | 限定历史对应 |
| PH-09 | `TwoInOne` | `ph09_core` | `ph09_02`、`ph09_02t` | 限定历史对应 |
| PH-23 | `TwoInOne` | `ph09_core` | `ph09_02`、`ph09_02t` | 限定历史对应 |
| PH-40 | `OneOverTwo` | `ph40_core` | `ph40_02`、`ph40_02t` | 限定历史对应 |
| PH-42 | `Inversion` | `ph42_core` | `ph42_02`、`ph42_02t` | 条件性 |

$DCore_{0.1}\Rightarrow DCore_{0.2}$ 的逆否形式是 $\neg DCore_{0.2}\Rightarrow\neg DCore_{0.1}$，不推出 $\neg DCore_{0.1}\Rightarrow\neg DCore_{0.2}$；所以其余 16 项逐项登记依据，不新增 Rocq 定理。

PH-40 的 v0.1 条款与依据（`R7j`、`j_interim_as_final`）是 SD-II-K 的冻结记录；SD-II-L 已撤回该见证，生效依据是 `R1resp` 与 `ph40_core`（登记字段 `effective_basis`、`effective_clause`）。

| 单元 | v0.1 条款 | SD-II-L 等级 | v0.2 条款 | 前提 | 是否仍充分 | 证据等级变化 |
| --- | --- | --- | --- | --- | --- | --- |
| PH-01 | R1o | historical | R1t（请求） | 事件谓词 StartInside，由 ph01_core 推出 ¬DCore，v0.2 由 ph01_02t 推出 | 是（已证明） | 无 |
| PH-03 | R1o | definition | R1t（请求） | 已确认的违反（后端在前端认定的结尾之前结束请求，剩余字节成为下一条请求的开头）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-04 | R1o | definition | R1t（请求） | 已确认的违反（后端在前端认定的结尾之前结束请求，剩余字节成为下一条请求的开头）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-05 | R1o | definition | R1t（请求） | 已确认的违反（前端按 Content-Length 转发的内容被后端当作下一条请求的开头）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-06 | R1o | definition | R1t（请求） | 已确认的违反（后端把第二条请求的开头当作第一条请求的内容（多数情形先形成相互等待，借助提前响应才可利用））读作后端读取越过报文结尾（第三种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-07 | R1o | definition | R1t（请求） | 已确认的违反（后端在前端认定的结尾之前结束请求，剩余字节成为下一条请求的开头）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-08 | R1o | definition | R1t（请求） | 已确认的违反（后端超时后只读了半个请求就作出响应并保留连接，随后到达的后半部分被当作新请求）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-09 | R1o | historical | R1t（请求） | 事件谓词 TwoInOne，由 ph09_core 推出 ¬DCore，v0.2 由 ph09_02t 等推出 | 是（已证明） | 无 |
| PH-10 | R3s | definition | R3keep | HIAdmit.wire_differs 的前提含 Admissible roles P 与 Wire 步骤；在 Wire 上 R3keep ⇔ R3sem（r3keep_wire） | 是（定义层） | 无 |
| PH-18 | R1o | definition | R1t（请求） | 已确认的违反（未读的请求内容留在连接上，被当作下一条请求的开头）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-19 | R1o | definition | R1t（请求） | 已确认的违反（后端提前结束请求，剩余内容成为另一条请求的开头）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-20 | R1o | definition | R1t（请求） | 已确认的违反（后端提前结束请求，剩余内容成为另一条请求的开头）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-21 | R1o | definition | R1t（请求） | 已确认的违反（后端提前结束请求，剩余内容成为另一条请求的开头）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-23 | R1o | historical | R1t（请求） | 事件谓词 TwoInOne，由 ph09_core 推出 ¬DCore，v0.2 由 ph09_02t 等推出 | 是（已证明） | 无 |
| PH-24 | R3s | definition | R3keep | HIAdmit.wire_differs 的前提含 Admissible roles P 与 Wire 步骤；在 Wire 上 R3keep ⇔ R3sem（r3keep_wire） | 是（定义层） | 无 |
| PH-29 | R3s | definition | R3keep | HIAdmit.wire_differs 的前提含 Admissible roles P 与 Wire 步骤；在 Wire 上 R3keep ⇔ R3sem（r3keep_wire） | 是（定义层） | 无 |
| PH-30 | R3s | definition | R3keep | HIAdmit.wire_differs 的前提含 Admissible roles P 与 Wire 步骤；在 Wire 上 R3keep ⇔ R3sem（r3keep_wire） | 是（定义层） | 无 |
| PH-32 | R1o | definition | R1t（请求） | 已确认的违反（内容留在浏览器连接上，成为下一条请求的前缀）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-33 | R1o | definition | R1t（请求） | 已确认的违反（服务器超时响应后把稍后到达的剩余字节当作新请求）读作后端读取不从对应报文起点开始（第二种）；不依赖第四种（提前结束） | 是（定义层） | 无 |
| PH-40 | R7j | historical | R1t（响应） | SD-II-L：OneOverTwo，ph40_02t | 是（已证明） | 无 |
| PH-42 | R7j | conditional | R7p | SD-II-L：Inversion，ph42_02t 不需要传输前提 | 是（已证明，事实前提仍为条件性） | 无 |

PH-08、PH-33 的后端在部分读取后保留连接，读取不是最后一个，所以 `R1t` 的关闭标记不起作用，违反仍在。

## 8. DCore v0.2 候选（SD340）

$$DCore_{0.2}^{t}(x,cs,cc,e) = R1t(x_{cw},x_{sr},cs)\land R1t(x_{sw},x_{cr},cc)\land R3keep(e)\land R7p(x),\qquad Dom_{0.2} = Admissible\land Bindp$$

| v0.1 条款 | v0.2 处理 | 评审裁决 | 本稿 |
| --- | --- | --- | --- |
| R1o | R1p | 有条件批准，需要处理末次读取 | 结构候选保留 `R1p`，收紧候选用 `R1t` |
| Authorized | 移入策略可接纳性前提 | 批准 | `Dom02` 用 `Admissible` |
| R3sem | R3keep | 有条件批准，需要限制授权范围 | Wire 上等价；Proxy、Gateway 上的限制已登记 |
| R7j | R7p | 批准 | 三种情形分开 |
| BindRep | 移入执行域前提 | 批准 | — |
| BindObj | Bindp，移入执行域前提 | 有条件批准，需要验证执行域非空 | `dom02_any`、`facts_in_dom`、`dom02_h1` |
| AsDeclared | 辅助策略执行规约 | 批准 | — |

v0.1 保持冻结基线；v0.2 不冻结。

**仍未解决：**

- R1o、R7j、Authorized、Bind、R3sem 的命题 A 都只有抽象分离见证或策略、表示层面的论证；合法协议执行上的普遍误判结论尚未完整建立，留给 HF 的协议语义
- 关闭标记是外部观察；与 HS 的关闭、放弃事件（SFDiscard）的对应没有证明
- 响应方向的末次部分读取只给出结构，不主张合法性
- 命题 B 只到结构事实；r1p_violation 的第四种事实不单独推出剩余字节成为下一请求的开头
- R3keep 的命题 A 没有找到 RFC 合法反例，也没有证明不存在；Proxy、Gateway 步骤上授予方面的变化不受 R3keep 约束
- R1p、R7p 的按位置对应依赖 HTTP/1.1 一条连接上响应按请求次序发送（RFC 9112 §9.3.2）；服务器可以并行处理流水线请求
- 定义层 16 个单元在 v0.2 下的保持是逐项登记的定义层论证（units），没有逐项重证

## 9. 任务状态

| 编号 | 状态 | 说明 |
| --- | --- | --- |
| SD331 | DONE | 第 1 节 |
| SD332 | DONE | 第 2 节 |
| SD333 | DONE | 第 2 节 |
| SD334 | DONE | 第 3 节 |
| SD335 | DONE | 第 4 节 |
| SD336 | DONE | 第 5 节 |
| SD337 | DONE | 第 5 节 |
| SD338 | DONE | 第 6 节 |
| SD339 | DONE | 第 7 节 |
| SD340 | DONE | 第 8 节，评审已批准结构 |

另：按 #661 评审的非阻塞意见，`evidence/sd-ii-l/correspondence.json` 的 `consequences.note` 改为“尚未建立一般性的反方向可靠性”。

## 10. 整改记录（评审 0ec4e20）

| 编号 | 处理 |
| --- | --- |
| SDII-F76 | 区分末次观察、合法终止、真正关闭、放弃与执行前缀；新增 `R1t`（读取非空、关闭标记）、`DCore02t`、`early_close`、`h1_nonempty`、`core02t_h1`；两个方向分别审查；引用 SD-II-F 的 `terminal_abandon`、`closed_no_commit`、`abandoned_stays` 作为语义依据，桥接登记为未证明 |
| SDII-F77 | 命题 A 结论收紧为“存在过度约束风险，已有抽象分离见证或策略、表示层面的论证”；登记状态改为 `ABSTRACT_SEPARATION`、`POLICY_ARGUMENT`、`REPRESENTATION_ARGUMENT` |
| SDII-F78 | `dom02_any`、`facts_in_dom`、`dom02_h1`；`e_ind` 的来源取自事件记录，不预设来源正确 |
| SDII-F79 | `Dom02` 改用 `HIAdmit.Admissible`；`r3keep_wire`；回答授权范围的四个问题 |
| SDII-F80 | `r1p_violation` 的第四种事实不单独推出剩余字节成为下一请求开头；`r7p_violation3` 区分三种情形；RFC 9112 §9.3.2 的表述改为响应按请求次序发送；`R3keep` 见证提取需要经典逻辑或可判定性 |
| SDII-F81 | 21 项逐项登记 v0.1 条款与依据、v0.2 条款、前提是否仍充分、证据等级变化；检查程序核对单元与 SD-II-K、SD-II-L 一致 |
| SDII-F82 | 第 0 节区分 $DCore_{0.1}\Rightarrow DCore02$ 与 $DCore_{0.1}\land NonEmptyReads_{both}\Rightarrow DCore02t$ |
| SDII-F83 | PH-01 的 v0.2 依据改为 `ph01_02t`；PH-40 保留冻结的 v0.1 依据，增加 SD-II-L 生效依据字段；检查程序核对生效依据与 v0.2 定理名 |

## 11. SD340 最终裁决（评审 7e13108）

| 对象 | 定位 |
| --- | --- |
| `DCore02t` | DCore v0.2 主要候选 |
| `DCore02` | 结构性质及中间证明工具 |
| `DCore` v0.1 | 保留冻结基线 |
| `SH1` | HTTP 联合安全辅助规约 |
| `AsDeclared` | 策略执行正确性规约 |
| `R3int`、`R6c` | 检查与授权安全规约 |
| `Dom02` | 候选适用域要求 |

暂不发布 SD 2.0。`cs`、`cc` 是外部关闭标记，与实际放弃行为的对应交给 HF、HS 接入；`dom02_any` 的含义是对任意事件记录存在满足 `Dom02` 的视图记录，不保证独立取得的视图记录满足它，具体实现的观察与 `Bindp` 的对应由 IV 负责。下一阶段 SD-II-N（SD341–SD350）：候选稳定化与 HF、HS 接入。
