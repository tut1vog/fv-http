# SD-II-B：R3 的第一份规约与 R7 的基本规约（SD211–SD220）

SD-II-A 说明了需要保证什么。本轮写出 R3（消息语义完整性）与 R7（响应归属完整性）的第一份数学规约，落实为 Rocq 定义，并逐项应用于 54 个单元。它们是**候选规约，不是冻结的 SD 2.0 定义**。SD 1.0、EVAL、EB、TD、SC 的冻结数据没有修改；SD-II-A 的登记只改了 PH-42 的证据等级（评审批准，第 6 节）。

- 定义与证明：`theories/HISem.v`、`theories/HIResp.v`。
- 登记：`evidence/sd-ii-b/norms.json`（<!-- n:norms -->31<!-- /n --> 条规范条文，引文逐字核对过）、`evidence/sd-ii-b/applicability.json`（逐单元适用性）。
- 检查：`make check-sd-ii-b`。

**基线。** 本分支从 PR #620（SD-II-A，提交 `012d82d1`）分出，该 PR 尚未合入。判断由实施 agent 一人作出。PR #623 的交叉评审（2026-12-24）提出 SDII-F06–F10，整改见第 8 节。

## 0. 结论

1. **候选性质是 $R3^+$**：策略守住授权（`Authorized`），并且 R3 的三个条款成立：视图对应（`R3sem`）、决定用组件自己的视图（`R3int`）、决定保持有效（`R3dec`）。R3 本身不蕴含授权（`HISem.r3_not_authorized`）。
2. **策略固定在执行之外**：同一个策略对它的全部执行负责（`HISem.Safe`）。两个执行各有一个策略可以解释，却可以没有共同的策略（`HISem.policy_not_per_case`）。
3. **决定的保持有两个候选**：`R3dec_strict` 要求已通过的条件永久成立；`R3dec_live` 只要求仍被依赖的决定有效，并容许有权的组件重新检查。合法改写后重新检查只满足后者（`HISem.recheck_live_not_strict`）；改写后不再检查，两者都不满足（`HISem.sem_int_not_dec`）。建议以后者为主，前者保留作严格候选。
4. **`RequestIntegrity` 可以复用，但不够**：它的内容条款给出单跳的 `R3sem`（`HISem.sem_of_csi`），推不出任何一版决定的保持（`HISem.ri_not_r3`）。
5. **R6 是独立的**：只校验第一条请求、或删去检查记录时，$R3^+$ 仍可成立（`HISem.r3_not_gated`、`HISem.deleted_check`）。要求每条转发的报文都检查过（`Gated`）之后，下游每个被依赖的视图都有一个有效的决定（`HISem.gated_live`）。
6. **R7 有等价刻画**：客户端正确识别最终响应时，R7 成立当且仅当响应按请求次序发出（`HIResp.r7_iff_emits`），适用域见第 5 节。
7. **历史材料**：现有事实足以推出违反的 <!-- n:VIOLATED -->4<!-- /n --> 个（R6 <!-- n:R6.VIOLATED -->1<!-- /n -->，R7 <!-- n:R7.VIOLATED -->3<!-- /n -->）；给定语义参数后推出违反的 <!-- n:CONDITIONAL -->10<!-- /n --> 个，全部属于 R3；事实不足 <!-- n:OPEN -->14<!-- /n --> 个；正常对照 <!-- n:HOLDS -->4<!-- /n --> 个都被容许；<!-- n:OUTSIDE -->22<!-- /n --> 个不在这些要求的对象中。

## 1. 规范依据（SD211–SD213）

条文按作用分五类：必须保持、容许的等价、谁有权改变、没有合法的共同解释、依赖该语义的决定。完整引文在 `norms.json`。

### R3-T 请求目标

> 后续组件用来确定资源的目标（scheme、主机、路径、查询），在声明的步骤之后，与前一组件所理解的目标规范化后相同。

| 问题 | 依据 |
| --- | --- |
| 必须保持 | 路径与查询（NT-01），完全限定的主机名（NT-02） |
| 容许的等价 | RFC 3986 第 6 节的规范化（NT-07）；但保留字符与它的百分号编码不等价（NT-08），所以 `%3F` 与 `?` 不能等同 |
| 谁有权改变 | 绝对形式时由请求目标生成 Host（NT-03）；`:authority` 优先并生成 Host（NT-05、NT-06） |
| 没有共同解释 | 重复或无效的 Host 必须拒绝（NT-04）；无效的请求行不应自行修正（NT-10） |
| 依赖它的决定 | 缓存复用要求目标 URI 匹配（NT-09） |

### R3-F 字段语义

> 对每个字段名，后续组件看到的值的序列，在声明的步骤之后，与前一组件看到的规范化后相同；一方看到的字段，另一方不能看不到。

| 问题 | 依据 |
| --- | --- |
| 必须保持 | 同名字段值的次序（NF-01） |
| 容许的等价 | 不同名字段的次序（NF-02）、首尾空白（NF-03） |
| 谁有权改变 | 删除逐跳字段（NF-05）、把续行换成空格（NF-06）、合并 Cookie（NF-11） |
| 没有共同解释 | 值中的 CR、LF、NUL（NF-04），单独 CR（NB-04），含冒号的字段名（NF-07），畸形报文（NF-08） |

### R3-B 内容，及头部与内容的分界

> 后续组件当作内容的数据，在声明的步骤之后，与前一组件当作内容的数据相同；一方的头部数据不能成为另一方的内容，反之亦然。

内容是去掉分帧之后的数据（NB-01），所以改变传输编码不违反 R3-B。声明长度要与内容一致（NB-05）。分界不需要单独的条款：字段成为内容时，字段方面与内容方面同时不同。

## 2. 责任、改写与转换（SD214–SD216）

**HTTP 与应用的交界（SD214）。** 按 OQ-3 的裁决，应用一侧的解释函数是外部参数：它进入规范化函数 `nf`（例如按声明的媒体类型解析内容，NB-03），规约只要求 HTTP 组件的决定与后续组件使用同一解释。不形式化媒体类型、应用框架或业务逻辑。

**合法改写（SD215）。** 评审提出的四个问题：

| 问题 | 规约中的回答 |
| --- | --- |
| 哪些语义必须保持？ | 步骤没有被授权的全部方面（`Framed`） |
| 哪些可以合法改变？ | `nf` 等同的写法；`granted` 列出的方面，且只能改成 `edit` 给出的结果 |
| 谁有权改变？ | 声明该步骤的组件。权限来自协议（NT-03、NT-06、NF-04–06、NF-11）或部署时声明的策略（NB-02 的 transforming proxy） |
| 改变之后，较早的决定是否仍有效？ | 决定不读被授权改变的方面时有效（`HISem.r3_transport`）。否则失效，要由策略授权的组件重新检查同一目的，此后以新的决定为准（`HISem.r3_transport_live`） |

**跨协议转换（SD216）。** 转换是一个步骤，不需要另设要求：两边的字节载体不同，比较的是视图。必须是步骤一部分的有：Host 取自 `:authority`、删除逐跳字段、合并 Cookie。畸形的 HTTP/2 报文不得转发（NF-08、NF-09），所以把未校验的伪字段拼进请求行（NF-10）不能声明为合法步骤。

## 3. R3 的数学规约（SD217）

**策略 $P$**，对全部执行固定：

- 组件 $0,\dots,n$，方面 $x$ 与规范化函数 $\mathrm{nf}_x$（外部的解释契约也在其中）；
- 每个组件的步骤 $t_k=(\mathrm{edit}_k,\mathrm{granted}_k)$；
- 对每个检查目的 $q$：组件 $k$ 上的条件 $G_{q,k}$、它读的方面 $D_{q,k}$、谁有权重新检查 $\mathrm{renews}_q(k)$。

**执行 $E$** 只含事实：各组件取得的报文、来源关系 $\mathrm{src}_k(j,i)$、视图 $v_k(i)$、组件是否据报文行事 $\mathrm{used}_k(i)$、通过的检查 $\mathrm{chk}_k(i,u,q)$（在视图 $u$ 上）。

**步骤与授权。**

$$T_k(a,b)\iff\forall x,\ \mathrm{nf}_x(b)=\mathrm{nf}_x(\mathrm{edit}_k(a)),\qquad \mathrm{Authorized}(P)\iff\forall k<n,\ \forall x\notin\mathrm{granted}_k,\ \forall a,\ \mathrm{nf}_x(\mathrm{edit}_k(a))=\mathrm{nf}_x(a).$$

**R3 的条款。**

$$
\begin{aligned}
\textsf{R3sem}:\ & \forall k<n,\ \forall j<m_{k+1},\ (\exists i<m_k,\ \mathrm{src}_k(j,i))\ \land\ \forall i,\ \mathrm{src}_k(j,i)\Rightarrow T_k(v_k(i),v_{k+1}(j))\\
\textsf{R3int}:\ & \mathrm{chk}_k(i,u,q)\Rightarrow G_{q,k}(u)\land \mathrm{Reads}(G_{q,k},D_{q,k})\land\forall x\in D_{q,k},\ \mathrm{nf}_x(u)=\mathrm{nf}_x(v_k(i))\\
\textsf{R3dec\_strict}:\ & \mathrm{chk}_k(i,u,q)\Rightarrow\forall (m,j) \text{ 源自 } (k,i),\ G_{q,k}(v_m(j))\\
\textsf{R3dec\_live}:\ & \mathrm{chk}_k(i,u,q)\Rightarrow\forall (m,j) \text{ 源自 } (k,i),\ \mathrm{relied}_m(j)\Rightarrow G_{q,k}(v_m(j))\lor\mathrm{Superseded}
\end{aligned}
$$

$$R3^+(P,E)\iff\mathrm{Authorized}(P)\land R3(P,E),\qquad \mathrm{Safe}(P)\iff\mathrm{Authorized}(P)\land\forall E\in\mathrm{Exec}(P),\ R3(P,E).$$

Rocq 中 `R3`、`R3plus`、`Safe` 用严格版，`R3live`、`R3plus_live`、`Safe_live` 用有效版；严格版推出有效版（`strict_live`、`safe_live`）。R3-T、R3-F、R3-B 是 $x$ 分别取目标、各字段名、内容时的 `R3sem`。

**决定何时失效、何时被替代。**

| 问题 | 规约 |
| --- | --- |
| 仍被依赖（`relied`） | 组件据该视图行事，或把它转发了下去。被重新检查拒绝、没有使用也没有转发的报文不算（`recheck_rejected`） |
| 被替代（`Superseded`） | 在到达该视图的路上，更靠后的组件对**同一目的**又通过了一次检查 |
| 谁可以重新授权 | 策略中 $\mathrm{renews}_q$ 列出的组件；新条件 $G_{q,k'}$ 也由策略固定，执行不能自带一个更弱的条件 |
| 没有重新检查 | 原条件必须仍成立，否则违反（`recheck_missing`） |
| 删除检查记录 | 决定条款会变得容易满足，由 R6 的 `Gated` 排除（`deleted_check`） |

**主要定理**（`HISem`）：

| 定理 | 内容 |
| --- | --- |
| `r3_not_authorized` | R3 成立而步骤改变了未授权的方面 |
| `r3plus_keeps` | $R3^+$ 下，途中没有步骤获权改变的方面，在两端相同 |
| `policy_not_per_case` | 两个执行各满足某个策略的 $R3^+$，但没有一个步骤同时解释两者 |
| `allowed_determined` | 固定步骤、固定输入时，结果规范化后唯一。它只说这一点，不说明策略不随案例变化 |
| `r3_transport`、`r3_transport_live` | 守住授权、`R3sem`、`R3int` 成立，且每个决定所读的方面没有被获权改变（或已被重新检查），则 $R3^+$ 的严格版（有效版）成立 |
| `live_effective` | 有效版下，检查过的报文每个被依赖的视图都满足途中某次检查的条件 |
| `views_differ`、`int_needed`、`sem_int_not_dec` | 各条款不可省的反例 |
| `r3plus_holds`、`recheck_live_not_strict` | 正常行为的见证：不改写；改写后重新检查 |

**策略仍可能写得过宽**：把 `granted` 声明为全部方面，让 `nf` 等同一切，或让重新检查的条件恒真。规约不能自己排除它们，所以要求 `nf` 的每个等同引用一条 `PERMIT` 条文，`granted` 与 `renews` 的每一项引用 `AUTHORITY` 条文或写明的部署策略。

## 4. 与 `RequestIntegrity` 的差异（SD218）

| | `RequestIntegrity` | R3 |
| --- | --- | --- |
| 边界、唯一性 | 有（`HopSI`、`Exclusive`、`E2EExclusive`） | 没有，仍由 R1 给出 |
| 内容比较 | 原始提交与最终提交，策略 `Pol` 任意 | 逐组件，关系由声明的步骤决定 |
| 中间组件的视图 | 没有 | 有 |
| 步骤的授权 | 没有（`Pol` 任意） | `Authorized` |
| 安全决定 | 没有 | `R3int`、`R3dec`（两版） |

- **可以复用的**：一跳上 `Pol` 取允许的步骤时，`CommitSemIntegrity` 推出 `R3sem`（`sem_of_csi`）；`SDSemPolicy.Preserve` 在全部字段名上就是恒等步骤（`preserve_id`），有改写时由允许的步骤推出未授权字段上的 `Preserve`（`allowed_preserve`）。已有的 `Preserve` 类结果因此可以接入。
- **不能替代的**：`ri_not_r3` 给出一个执行，策略守住授权、`RequestIntegrity` 成立，而两版 `R3dec` 都不成立。
- R1 与 R3 应当一起要求；本轮没有把它们合成一个定义。

## 5. R7（SD219）

> 客户端把每个收到的响应归给一个它发出的请求，且正是该响应所回答的那个请求；中间响应不使请求完结。

客户端在一条连接上发出请求 $0,\dots,n-1$。每个响应记录它实际回答的请求（没有则为空）与是否为最终响应。归属算法 `assoc` 按 RFC 9112 §9.2：每个响应归给第一个尚未得到最终响应的请求（N7-01）。`R7` 要求每个响应都归给了请求，且与它实际回答的一致。

| 定理（`HIResp`） | 内容 |
| --- | --- |
| `r7_iff_emits` | 客户端正确识别最终响应时，R7 等价于响应按请求次序发出，每个最终响应之前可有任意多个 1xx（N7-02、N7-03） |
| `r7_interim`、`r7_pipelined` | 100 之后的最终响应、按序的流水线响应满足 R7 |
| `r7_swapped` | 请求一跳满足 `HopSI` 与 `Exclusive`，两个响应次序颠倒，R7 不成立 |
| `r7_split` | 出现对客户端没有发出的请求的响应，R7 不成立 |
| `r7_interim_as_final` | 同一串响应，客户端把 100 当作最终响应时 R7 不成立 |

**适用域。** `r7_iff_emits` 适用于一条没有请求标识的 HTTP/1.1 连接，请求数 $n$ 与次序预先给定，相当于假定请求都在第一个响应之前发出，到连接关闭或停止使用 HTTP 为止。响应可以是任意前缀，所以缺少响应不算违反。以下条件**没有表达**，登记在 `applicability.json` 的 `r7_domain`，由 SD229 的联合事件模型处理：

- 响应到达时，相应的请求是否已经发出；
- 哪些请求仍在等待；
- 连接关闭后，哪些等待义务终止；
- 协议切换（101、CONNECT）后，响应关联何时停止。

R7 以完整的响应为单位；多路复用连接按流标识归属，本轮没有写。

## 6. 逐单元适用性（SD220）

| 结果 | 含义 |
| --- | --- |
| `VIOLATED` | 已有事实及固定参数足以推出违反 |
| `CONDITIONAL` | 缺的是语义参数：给定后推出违反 |
| `OPEN` | 缺的是事实，无法判断 |

语义参数：`P-NF-T`、`P-NF-F`、`P-NF-B` 是目标、字段、内容的规范化实例，`P-STEP` 是组件声明的转换策略，`P-INTERP` 是外部的解释函数。它们还没有实例化，所以 R3 的历史判定没有一个是 `VIOLATED`。

这些都是定义层面的判断，不是复现，也不是形式化确认；不能与 SD-II-A 的定义层覆盖相加，PH-09、PH-23 等有重叠。只涉及 R1 或在范围外的单元不列出。

<!-- sd-ii-b-units:begin -->

| 单元 | 要求与条款 | 方面 | 结果 | 理由 |
| --- | --- | --- | --- | --- |
| PH-09 | R7：`Right` | R7 | `VIOLATED` | 后端对客户端没有发出的请求作出响应，其后的响应错位（r7_split） |
| PH-10 | R3：`R3sem` | R3-F | `CONDITIONAL` | 后端的字段表含有前端没有看到的字段，不是前端声明的步骤的结果（给定：P-NF-F、P-STEP） |
| PH-11 | R6：`Gated` | R3-T | `VIOLATED` | 白名单是来源陈述的检查，只用于第一条请求（F-048）；第二条的 Host 不在其中而到达后端（F-049）。R3 的各条款都可以成立 |
| PH-12 | R6：`Gated` | R3-T | `OPEN` | 路由决定沿用第一条请求；后果与后端是否据 Host 作决定未知（缺：后果） |
| PH-13 | R3：`R3sem` | R3-T | `CONDITIONAL` | 两方对主机的理解不同；缓存键的决定依赖主机（给定：P-NF-T、P-STEP） |
| PH-14 | R3：`R3sem` | R3-T | `CONDITIONAL` | %3F 与 ? 不等价，nf 不能把两个视图等同（给定：P-NF-T、P-STEP） |
| PH-15 | R3：`R3sem` | R3-T | `CONDITIONAL` | 去掉 @ 不是 HTTP 容许的等价，也不是代理声明的步骤；访问规则在后端的视图上不成立（给定：P-NF-T、P-STEP） |
| PH-16 | R3：`R3sem` | R3-T | `CONDITIONAL` | 缓存与后端的路径不同（给定：P-NF-T、P-STEP） |
| PH-17 | R3：`R3sem` | R3-B | `CONDITIONAL` | 两方对内容的解释不同；解释函数是外部参数（OQ-3），nf 取声明的媒体类型下的解释（给定：P-INTERP、P-STEP） |
| PH-23 | R7：`Right` | R7 | `VIOLATED` | 同 PH-09 |
| PH-24 | R3：`R3sem` | R3-F、R3-B | `CONDITIONAL` | 前端视图中的字段在后端视图中成为内容（给定：P-NF-F、P-NF-B、P-STEP） |
| PH-25 | R3：`R3sem` | R3-T | `OPEN` | 重复 :path 本身是畸形的；没有已确认的违反（缺：两方各取哪个值及后果） |
| PH-26 | R3：`R3sem` | R3-T | `OPEN` | 规范给出唯一的取值（:authority）；没有已确认的违反（缺：两方各取哪个值及后果） |
| PH-27 | R3：`R3int` | R3-T | `OPEN` | 来源确认 URL 由未校验的 :scheme 拼接而成，可以覆盖路径；没有说组件先按另一种读法作过安全检查，所以得不到 chk 记录（缺：是否存在按 :path 或另一读法作出的检查） |
| PH-28 | R3：`R3sem` | R3-F | `OPEN` | 含冒号的字段名是畸形的；没有已确认的违反（缺：下游读出的字段表及后果） |
| PH-29 | R3：`R3sem` | R3-T | `CONDITIONAL` | 前端对 :path 应用规则，后端的目标是注入的路径（给定：P-NF-T、P-STEP） |
| PH-30 | R3：`R3sem` | R3-F | `CONDITIONAL` | 前端的独立字段在后端成为另一字段的一部分（给定：P-NF-F、P-STEP） |
| PH-31 | R3：`R3sem` | R3-T、R3-F | `OPEN` | 源站返回错误的原因未知，不能确定转换后的语义是否不同（缺：源站出错的原因） |
| PH-38 | R3：`R3sem` | R3-B | `OPEN` | 应用读到的内容与声明的消息语义是否不同没有确定（缺：应用实际读到的字节） |
| PH-39 | R7：`Right` | R7 | `OPEN` | 交给客户端的是下一个响应的片段。R7 以完整的响应为单位，片段先是响应一跳的边界违反（R1）（缺：响应一跳的 R1 实例） |
| PH-40 | R7：`Right` | R7 | `OPEN` | 前端把 100 当作最终响应，随后的响应被当作它的内容，同样先是边界违反；若它继续按响应读取，则是 r7_interim_as_final（缺：响应一跳的 R1 实例） |
| PH-41 | R7：`Right` | R7 | `OPEN` | 违反事实是推测（缺：执行证据） |
| PH-42 | R7：`Right` | R7 | `VIOLATED` | 响应次序与请求次序不同（r7_swapped）。确认限于抽象执行层 |
| PH-43 | R7：`Right` | R7 | `OPEN` | 下游是否把剩余内容当作响应没有确认（缺：下游实际读取） |
| PH-44 | R7：`Right` | R7 | `OPEN` | 后果没有确认（缺：后果） |
| PH-46 | R3：`R3sem` | R3-F | `OPEN` | 响应方向的字段表；没有确认接收方的视图（缺：接收方读出的字段表） |
| PH-49 | CONTROL | R7 | `HOLDS` | 流水线：响应按次序时 R7 成立（r7_pipelined）；R3 逐条比较，不看到达时机 |
| PH-50 | CONTROL | — | `HOLDS` | 提前响应不改变任何视图，也不改变响应次序；规约没有时间条件 |
| PH-51 | CONTROL | R7 | `HOLDS` | 关闭只使读到的报文与响应更少；R3 只约束读到的报文，Emits 容许任意前缀 |
| PH-52 | CONTROL | R3-F | `HOLDS` | 改写须由策略声明并授权。改写后重新检查的，R3dec_live 容许（recheck_live_not_strict），R3dec_strict 不容许 |
| PH-53 | R3：`R3sem` | R3-T | `CONDITIONAL` | 缓存与应用对资源身份的理解不同；应用的路由函数是外部参数（OQ-3）（给定：P-INTERP、P-NF-T、P-STEP） |
| PH-54 | R3：`R3sem` | R3-T | `OPEN` | 规范给出唯一的取值（请求目标）；没有已确认的违反（缺：两方各取哪个值及后果） |

<!-- sd-ii-b-units:end -->

由此看到四点：

- **没有历史单元单独需要决定的保持。** 评审裁决保留它：前两条推不出它（`sem_int_not_dec`），它保护的是已作出的安全决定。
- **PH-27 改为 `OPEN`。** 来源确认了 URL 拼接的问题，但没有说存在一次按另一读法作出的检查，得不到 `R3int` 所需的记录。
- **PH-39、PH-40 不能由 R7 单独识别。** 错交的是响应的片段，先要有响应一跳的 R1。
- **PH-42 已升级为 `CONFIRMED`，限于抽象执行层**（评审批准）。`r7_swapped` 把请求一跳与响应序列并列陈述，没有联合执行；SD-II-A 的 14 个缺口现为 2 个确认、12 个候选。

## 7. 局限与下一步

- `nf` 还没有完整的 HTTP 实例：`HISem.rnf` 只对方法、整个请求目标、逐字段名的值与内容给出规范化，没有拆分主机、路径与查询，也没有 RFC 3986 的等价。
- 见证都在很小的抽象模型上，没有接到字节级的读写模型；没有证明任何实现满足 R3 或 R7。
- 决定条款只处理通过的检查，不处理「应当检查而没有检查」，那是 R6 的 `Gated`。
- `used` 与检查记录是执行的事实，要由具体模型给出；抽象模型不能检验它们记录得是否如实。
- R3 的响应方向、R7 的多路复用与跨跳组合没有写。
- 下一步是 SD-II-C（SD221–SD230，评审已批准启动）：固定的 HTTP 语义策略，R3-T、R3-F、R3-B 的实例并接入现有请求类型，响应一跳的 R1，请求响应联合事件模型。优先复用 HF 的语义，不另写一套规范。

## 8. 交叉评审的整改（SDII-F06–F10）

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| SDII-F06（P0） | R3 不要求步骤守住授权，报告与 Rocq 不一致 | 增加 `Authorized` 与 `R3plus`；证明 R3 不蕴含授权、`R3plus` 保持未授权的方面、正常见证仍成立 |
| SDII-F07（P0） | 步骤是执行的成员，`allowed_determined` 不能说明策略不随案例变化 | `nf`、步骤、授权、检查条件与重新检查的权限都移入 `policy`；`Safe` 对同一策略的全部执行量化；`policy_not_per_case` 说明两者的差别 |
| SDII-F08（P0） | `R3dec` 拒绝合法的重新检查 | 分为 `R3dec_strict` 与 `R3dec_live`，写明依赖、替代与重新授权的条件；正常对照 `recheck_live_not_strict`；删除记录由 `Gated` 排除 |
| SDII-F09（P1） | 部分历史判定依赖未实例化的参数 | 增加 `CONDITIONAL`；R3 的 10 个单元改为条件性判断，PH-27 改为 `OPEN` |
| SDII-F10（P1） | R7 没有写明连接状态与终止边界 | 写明 `r7_iff_emits` 的适用域，登记四项未表达的条件（第 5 节） |

两个 Rocq 文件同时由 `SDR3.v`、`SDR7.v` 改名为 `HISem.v`、`HIResp.v`：`SD*.v` 属于冻结的 SD 1.0 审计范围，候选定义不应进入其中。
