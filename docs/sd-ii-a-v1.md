# SD-II-A：历史覆盖审查（SD201–SD210）

SD-II（HTTP Semantic Integrity）要找一个安全性质 $S$，使得在明确的研究域 $\mathcal D$ 内 $S(E)\Rightarrow\neg\mathrm{SemanticDesync}(E)$，并尽量满足反方向。SD-II-A 是第一阶段，只回答一个问题：**我们究竟需要保证什么**。本轮逐项审查 EVAL 冻结基准的 54 个评价单元，登记每个单元的独立安全要求、SD 1.0 的覆盖状态与未覆盖原因，再归纳安全要求的维度。没有构造候选定义，没有新增 Rocq 定理，没有修改 SD 1.0、EVAL、EB 或 TD 的任何冻结数据。

数据在 `evidence/sd-ii/`：`coverage.json`（逐单元登记）、`requirements.json`（安全要求、已有性质、正常行为的自由度、观察局限）、`dependencies.json`（跨分支依赖）。检查程序是 `scripts/check-sd-ii.py`，回归测试是 `scripts/test_check_sd_ii.py`（`make check-sd-ii`）。

**基线。** main `4c9eda2`；基准 `eval-benchmark-v1`（`evidence/eval/benchmark.json`，散列与 `evidence/eval/freeze.json` 一致，检查程序核对）；SD v1.0 冻结。引用了三个尚未合入的 PR 中的定理：SC-II（#612，`SCCount`、`SCSub`）、SC-III（#616，`SCChar`、`SCDev`、`SCRead`、`SCInt`、`SCCore`）与 HS-IV-C3-B（#619，`HSObl`）。这些模块登记在 `coverage.json` 的 `pending` 中；检查程序在模块文件存在时核对名字，所以它们合入后检查自动变严。

**编码者与独立性。** 全部判断由实施 agent 一人作出，读过 EVAL 的标签与 EB 的两份编码，没有第二人复核。`eval` 字段与 `facts.confirmed` 由程序从冻结基准抽取并核对，其余是研究判断。

## 0. 结论：六个问题的回答

| 问题 | 回答 |
| --- | --- |
| 1. SD 1.0 已经能够覆盖多少历史现象？ | 研究范围内 <!-- n:main -->47<!-- /n --> 个现象中，严格意义的 `COVERED` 是 <!-- n:st.COVERED -->0<!-- /n --> 个；在写明的附加条件下能识别的 `CONDITIONAL` <!-- n:st.CONDITIONAL -->17<!-- /n --> 个，能识别部分违反事实的 `PARTIAL` <!-- n:st.PARTIAL -->2<!-- /n --> 个 |
| 2. 哪些现象已经确认存在安全定义缺口？ | `GAP` <!-- n:st.GAP -->14<!-- /n --> 个，其中 <!-- n:gap.R3 -->12<!-- /n --> 个在请求语义（目标、字段、头部与内容的分界）上，PH-11 在请求上下文上，PH-42 在响应归属上。这些缺口都是 SD 1.0 的**定义范围**之外的违反，不是 SD 1.0 写错 |
| 3. 哪些现象暂时无法裁决？ | `UNDETERMINED` <!-- n:st.UNDETERMINED -->14<!-- /n --> 个：没有已确认的安全后果（PH-12、25、26、28、54），单方解析器公告（PH-34–37），响应方向缺执行证据（PH-41、43、44、46），服务器到应用的接口（PH-38） |
| 4. `RequestIntegrity` 能否填补已确认的缺口？ | **部分能。** 12 个 R3 缺口在原则上可以由它的 `CommitSemIntegrity` 子句表达，条件是内容观察与策略包含相应的语义；现有 PAIR 实例的内容是 `qw_view`（不含头字段），所以字段类缺口不在已证实例之内。它不能填补 PH-11（R6）与 PH-42（R7） |
| 5. 是否确实需要新增安全性质？ | **R6、R7 需要；R3 不一定需要新的数学定义，但需要新的实例与策略。** R7 是响应方向的要求，请求方向的任何定义都不表达它；R6 的违反发生在两方解析完全一致时，`RequestIntegrity` 不比较中间节点的决定依据。两者的历史依据都只有一到两个现象 |
| 6. 下一阶段应当优先研究哪些安全要求？ | 先 R3（缺口最多、依据最强、已有定义最接近），其次 R7，R6 依据最弱放在最后；R5 与送达完整性不进入下一阶段（第 7 节） |

另外三条结论：

- **SC-III 的严格区别（SD 1.0 只允许最后一次读取提前结束）在历史材料中只对应合法关闭 PH-51。** 没有一个现象报告这一差别造成了安全后果，所以「边界完整」与「完整读取」的数学区别本轮不升级为安全要求（`requirements.json` 的 OQ-1）。
- **七个初始维度保留四个。** R1（边界，吸收 R2 来源）、R3（语义，吸收 R4 转换，端到端）、R6（请求上下文独立性）、R7（响应归属）；R5 生命周期降为原因维度（第 7 节）。
- **HS 评审移交的两项观察局限已纳入**（第 8 节）：每个 `CONDITIONAL` 都相对一个显式的观察约定给出，已读取未提交的内容不在 SD 1.0 的观察中。

## 1. SD201：研究范围

继承 `docs/research-goals.md` 的研究范围，按 SD-II 的目标扩大到语义问题：HTTP 协议设计导致的语义问题、规范限定不足导致的语义问题、实现偏离 HTTP 语义导致的问题、组件组合与协议转换产生的语义问题。排除只由通用程序错误产生、与 HTTP 语义无关的问题；判断依据是现象成立所需的条件。没有一处以「SD 1.0 或 Profile v3 无法表达」作为排除理由。

**PH-45–48 的复审。** EVAL 以入选标准（两个组件或同一组件在不同时刻的处理差异）排除了这四个现象。SD201 不沿用这一标准，逐个按现象成立的条件重审：

| 单元 | EVAL | SD-II | 理由 |
| --- | --- | --- | --- |
| PH-45 Expect 使服务器泄露内存 | out | **维持排除** | 现象只有在越界读取内存时才出现，是程序级未定义行为；Expect 只是触发路径 |
| PH-46 响应头注入 | out | **重新纳入** | 服务器写出的响应结构与它的本意不符（CR、LF 进入字段值，违反 RFC 9110 §5.5），写方本意与接收方解析之间的不一致正是 SD 载体的形态；它也是 PH-44 的根源。后果没有确认，登记为 `UNDETERMINED` |
| PH-47 负数长度使服务器循环 | out | **维持排除** | 后果是单个组件的可用性，参与方之间没有对同一报文的不同解释。若以后把可用性纳入安全要求，需要重审 |
| PH-48 转换后的请求使代理失去响应 | out | **维持排除** | 同 PH-47 |

**HTTP 与应用交界的案例**单独登记（`scope_review.boundary_case`，<!-- n:boundary -->4<!-- /n --> 个），留在研究范围内，范围的最终裁决交给 SD-II-B（OQ-3）：

| 单元 | 交界在哪里 |
| --- | --- |
| PH-17 | 内容的媒体类型（multipart、XML、JSON）由各自的规范定义，RFC 9110 把内容的解释交给媒体类型 |
| PH-27 | URL 由应用用 `:scheme` 拼接 |
| PH-38 | 服务器到应用的交付接口不是 HTTP 连接（EB-II-C2 的两名编码者都判为 D1 之外） |
| PH-53 | 路径参数由应用的路由规则解释（EB-II-C2 两人都判为 D1 之外） |

EB 的 D1 只含一条 HTTP/1.1 连接上的报文边界，所以「在 D1 之外」与「在 SD-II 的范围之内」不矛盾。

## 2. SD202：完整历史清单

54 个单元全部继承，编号、标题、来源、主张与外部判断逐字取自冻结基准，检查程序核对。每个单元的 `cross_refs` 由程序从已有登记抽取：EVAL round-4b 的 SD 对象与判定、round-5 的条件推导、TD-Σ 的历史类（HC-xx）与 L2 主张、EB-II-A/B 的单元与 EB-II-C2 的条目、EV 的对照。一个历史现象只计一次，无论它有几个模型。未决的单元照常留在分母中。

下表的最后一列由检查程序与 `coverage.json` 核对。「EVAL 对象」是 round-4b 的对象状态：`encoded` 表示对象按现象的公开描述写出（把结果写进了对象），`derived` 表示只有载体。

| 单元 | 现象 | 安全要求 | EVAL 对象 | TD-Σ | EB | 未覆盖原因 | SD 1.0 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| PH-01 | CL.TE：前端按 Content-Length、后端按 chunked | R1 | encoded | HC-01 | — | G4、G5 | `CONDITIONAL` |
| PH-02 | TE.CL：前端按 chunked、后端不按 chunked | R1 | encoded | HC-01 | ITEM-16 | G4、G5 | `CONDITIONAL` |
| PH-03 | CL.CL：两方从 Content-Length 得出不同长度 | R1 | none | HC-01 | — | G4、G5 | `CONDITIONAL` |
| PH-04 | TE.TE：两方都按 chunked，块边界不同 | R1 | none | HC-01 | — | G4、G5 | `CONDITIONAL` |
| PH-05 | CL.0：前端按 Content-Length、后端忽略请求内容 | R1 | derived | HC-05、L2-1 | — | G4、G5 | `CONDITIONAL` |
| PH-06 | 0.CL：前端认为没有请求内容、后端按 Content-Length 等待 | R1 | encoded | HC-06、L2-3 | ITEM-02 | G4、G5 | `CONDITIONAL` |
| PH-07 | 头部块结束位置不同 | R1 | none | HC-02 | — | G4、G5 | `CONDITIONAL` |
| PH-08 | 超时后把剩余内容当作新请求（服务器侧） | R1、R5 | encoded | HC-09 | ITEM-13 | G1、G4、G5 | `CONDITIONAL` |
| PH-09 | 请求拆分：上游的一个请求在下游成为两个完整请求（H1） | R1、R7 | none | HC-OUT、L2-4 | — | G4、G5 | `CONDITIONAL` |
| PH-10 | 字段对前端不可见、对后端可见（H1） | R3 | none | HC-02 | — | G3 | `GAP` |
| PH-11 | 只对连接上的第一个请求做 Host 校验 | R6 | none | HC-09 | — | G1、G3 | `GAP` |
| PH-12 | 按连接上第一个请求的 Host 路由 | R6 | none | HC-09 | — | G4 | `UNDETERMINED` |
| PH-13 | 重复 Host 字段取首个或末个 | R3 | none | HC-02 | — | G3 | `GAP` |
| PH-14 | 路径分隔符的识别不同（编码的问号） | R3 | none | HC-OUT | — | G3 | `GAP` |
| PH-15 | 路径规范化不同导致访问控制绕过 | R3 | none | HC-OUT | — | G1、G3 | `GAP` |
| PH-16 | 缓存键与后端路径不同导致错误响应被缓存 | R3 | none | HC-OUT | — | G3 | `GAP` |
| PH-17 | 防火墙与应用对请求内容格式的解析不同 | R3 | none | HC-OUT | — | G1、G3 | `GAP` |
| PH-18 | 缓存命中时不读完请求内容 | R1、R5 | derived | HC-05 | — | G4、G5 | `CONDITIONAL` |
| PH-19 | H2.CL：前端按 HTTP/2 帧长度、后端按 Content-Length | R1 | encoded | HC-04、L2-2 | ITEM-11 | G4、G5 | `CONDITIONAL` |
| PH-20 | H2.TE：前端按 HTTP/2 帧长度、后端按 chunked | R1 | none | HC-04 | — | G4、G5 | `CONDITIONAL` |
| PH-21 | H2.0：前端按 HTTP/2 帧长度、后端忽略请求内容 | R1 | encoded | HC-05 | — | G4、G5 | `CONDITIONAL` |
| PH-22 | 降级生成的请求声明的长度大于实际内容 | R1 | none | HC-04 | — | G4、G5 | `CONDITIONAL` |
| PH-23 | 请求拆分：上游的一个请求在下游成为两个完整请求（H2 降级） | R1、R7 | encoded | HC-04 | — | G4、G5 | `CONDITIONAL` |
| PH-24 | 降级后内容起点不同 | R3 | none | HC-04 | — | G3 | `GAP` |
| PH-25 | 重复的 :path 伪字段 | R3 | none | HC-04 | — | G4 | `UNDETERMINED` |
| PH-26 | :authority 与 host 同时出现 | R3 | none | HC-04 | — | G4 | `UNDETERMINED` |
| PH-27 | :scheme 被用于拼接 URL | R3 | none | HC-04 | — | G1、G3 | `GAP` |
| PH-28 | 降级时含冒号的字段名被拆开 | R3 | none | HC-04 | ITEM-09 | G4 | `UNDETERMINED` |
| PH-29 | :method 中的空格注入请求行 | R3 | none | HC-04 | — | G3 | `GAP` |
| PH-30 | 以空格开头的字段名在降级后成为续行 | R3 | none | HC-04 | — | G3 | `GAP` |
| PH-31 | 降级后的请求在源站出错，错误响应被缓存 | R3 | none | HC-04 | — | G3 | `GAP` |
| PH-32 | 客户端侧 desync：服务器忽略浏览器请求的 Content-Length | R1 | encoded | HC-10 | — | G4、G5 | `CONDITIONAL` |
| PH-33 | 客户端侧暂停 desync（借助延迟数据包） | R1、R5 | encoded | HC-10 | — | G1、G4、G5 | `CONDITIONAL` |
| PH-34 | Node.js llhttp 的 Transfer-Encoding 解析与校验缺陷 | R1 | none | HC-01 | — | G4、G5 | `UNDETERMINED` |
| PH-35 | Node.js llhttp 的多行 Transfer-Encoding 处理缺陷 | R1 | none | HC-01 | ITEM-07 | G4、G5 | `UNDETERMINED` |
| PH-36 | Node.js llhttp 接受不以 CRLF 结束的行 | R1 | none | HC-02 | — | G4、G5 | `UNDETERMINED` |
| PH-37 | Node.js 作为代理时续行使 Transfer-Encoding 被当作 chunked 并转发非法值 | R1 | none | HC-01 | ITEM-14 | G4 | `UNDETERMINED` |
| PH-38 | 服务器的 Content-Length 与应用实际读取的内容不一致 | R1、R3 | none | HC-03 | ITEM-12 | G1、G2、G4 | `UNDETERMINED` |
| PH-39 | 前端按 HEAD 响应的 Content-Length 读取不存在的内容 | R1、R7 | none | HC-03 | ITEM-01 | G2、G3、G4 | `PARTIAL` |
| PH-40 | 前端把 100 Continue 当作最终响应 | R1、R7 | none | HC-07 | — | G2、G3、G4 | `PARTIAL` |
| PH-41 | 前端读取越过响应结尾并转发多余字节 | R1、R7 | none | HC-03 | ITEM-10 | G2、G4 | `UNDETERMINED` |
| PH-42 | 流水线请求的响应次序被打乱 | R7 | none | HC-03 | — | G3 | `GAP` |
| PH-43 | 网关转发应用响应时不按其分帧 | R1、R7 | none | HC-03 | ITEM-05 | G2、G4 | `UNDETERMINED` |
| PH-44 | 反向 desync：注入的 Content-Length 使一个响应被读作两个 | R1、R7 | none | HC-03 | — | G2、G4 | `UNDETERMINED` |
| PH-45 | Expect 使服务器在响应中泄露内存内容 | — | — | — | — | — | `OUT_OF_SCOPE` |
| PH-46 | 响应头注入 | R1、R3 | — | — | — | G2、G4 | `UNDETERMINED` |
| PH-47 | 负数长度使单个服务器陷入循环 | — | — | — | — | — | `OUT_OF_SCOPE` |
| PH-48 | 转换后的请求使代理失去响应 | — | — | — | — | — | `OUT_OF_SCOPE` |
| PH-49 | 对照：流水线请求与走私的表象相同 | — | encoded | — | ITEM-03 | — | `CONTROL` |
| PH-50 | 对照：服务器提前响应但仍读取内容 | — | none | — | ITEM-06 | — | `CONTROL` |
| PH-51 | 对照：服务器在出错或响应后关闭连接 | — | encoded | — | ITEM-08 | — | `CONTROL` |
| PH-52 | 对照：前端改写有歧义的请求后转发 | — | none | — | ITEM-04 | — | `CONTROL` |
| PH-53 | 路径参数的识别不同（缓存欺骗） | R3 | none | HC-OUT | ITEM-15 | G1、G3 | `GAP` |
| PH-54 | 绝对形式请求目标与 Host 字段的取舍不同 | R3 | none | HC-OUT | — | G4 | `UNDETERMINED` |

## 3. SD203：逐案例的独立安全要求

每个单元在 `coverage.json` 的 `facts` 中回答五个问题：参与的组件（`components`）、应当保持一致的 HTTP 语义（`semantics`）、来源确认的违反事实（`violation`，事实编号在 `confirmed`）、安全意义（`significance`）、仍然未知的事实（`unknown`）。

**独立性。** `confirmed` 只能是基准外部判断中**直接陈述**某一维的事实；检查程序要求它恰好等于基准为该单元已判定的各维所引用的事实，所以任何安全要求都不能由候选 SD 的判定反推。SD 1.0 的状态是在要求写定之后登记的。

按违反落在哪种语义上归组：

| 组 | 单元 | 应当一致的语义 | 来源确认的违反 |
| --- | --- | --- | --- |
| 请求边界 | PH-01–09、18–23、32、33 | 每条请求的起止 | 剩余字节成为下一条请求的开头，或后续请求被当作内容（boundary 维为 yes） |
| 请求语义 | PH-10、13–17、24–31、53、54 | 目标、字段表、头部与内容的分界、内容 | 缓存投毒、访问控制与认证绕过、内部字段被改写或回显、过滤器漏检（consequence 维为 yes） |
| 请求上下文 | PH-11、12 | 每条请求自己的 Host | 访问内部站点（PH-11） |
| 响应 | PH-39–44、46 | 响应的起止、中间与最终响应、响应与请求的对应 | 客户端收到其他请求的响应（association 维为 yes） |
| 单方公告 | PH-34–37 | 分帧 | 维护方称「可能导致请求走私」，没有给出形态 |
| 交界 | PH-17、27、38、53 | 见第 1 节 | — |

## 4. SD204–SD205：SD 1.0 的覆盖与未覆盖原因

### 4.1 共用的论证

每个判断都绑定定理、定义、事实或 `coverage.json` 的 `arguments` 中登记的论证；没有一个判断只凭案例名称。论证如下。

| 论证 | 内容 | 依据 |
| --- | --- | --- |
| A-CARRIER | SD 1.0 的判定只是一跳上写方与读方报文的锚点与足迹的函数；报文范围相同的两个执行判定相同，与字段、目标、内容的解释无关 | 定义：`SDAudit.BoundaryViolation`、`SDTrans.HopSI`、`SDGeneric.StructIntegrity`、`SDGeneric.Exclusive`。已有见证：`SCPair.sd10_not_pair`（`be_relabel` 分帧完全正确而报告另一个方法）、`SDConsolidate.corruption_strict` |
| A-EARLY | 「下游先结束，剩余字节成为下一条请求的开头」在载体上是 Hidden，即 ¬`HopSI` | `DAExternal.core_readings`（排中律为假设、要求 `WellAnchored`） |
| A-LATE | 「下游较晚结束，把后续请求当作内容」在载体上是 Overread，即 ¬`HopSI` | 同上 |
| A-SPLIT | 上游本意的一条请求被读成两条时，第二条的起点在写方报文内部；若写方报文按字节流切成两条，SD 1.0 不报违例。结论取决于观察映射 | `SDControls.p_split`、`SCL2.sc04_violation` |
| A-RESP | SD 的载体与方向无关，但冻结的 SD 1.0 只在请求方向有实例；归属不在载体中 | `TSCand.SD_resp`、`RPairs.rpair_gen` |
| A-CLOSE | SD 1.0 在 π 上只允许最后一次读取提前结束；提前关闭时 SD 1.0 成立而 Q-END 为真 | `SCChar.sd10_aligned`（#616）、`JDCarrier.sd_verdict_not_end` |
| A-OBS | 判定是相对观察映射的判定；只在提交上取读方报文的观察看不到已读取未提交的字节 | `HSObs.keep_yes_observation_artifact`、`HSObl.hs_abnormal_end`（#619） |
| A-EVIDENCE | `COVERED` 要求忠实表示与充分依据；EVAL 的 JudgedRepresentation 为 0、对象都是 encoded，EB-II 的充分性主张没有一项复核，所以没有单元能登记为 `COVERED` | `docs/eval-final.md`、`docs/eb-ii-c2-v1.md` |

### 4.2 状态的分布

| 状态 | 数目 | 单元 |
| --- | --- | --- |
| `COVERED` | <!-- n:st.COVERED -->0<!-- /n --> | — |
| `CONDITIONAL` | <!-- n:st.CONDITIONAL -->17<!-- /n --> | PH-01–09、18–23、32、33 |
| `PARTIAL` | <!-- n:st.PARTIAL -->2<!-- /n --> | PH-39、40 |
| `GAP` | <!-- n:st.GAP -->14<!-- /n --> | PH-10、11、13–17、24、27、29–31、42、53 |
| `UNDETERMINED` | <!-- n:st.UNDETERMINED -->14<!-- /n --> | PH-12、25、26、28、34–38、41、43、44、46、54 |
| `OUT_OF_SCOPE` | <!-- n:st.OUT_OF_SCOPE -->3<!-- /n --> | PH-45、47、48 |
| `CONTROL` | <!-- n:st.CONTROL -->4<!-- /n --> | PH-49–52 |

**为什么没有 `COVERED`。** 分帧类现象的违反事实（剩余字节成为下一条请求）与 SD 1.0 的违例在定义上一一对应（A-EARLY、A-LATE），所以缺的不是定义，而是两件证据：一个由机制事实推出、不是按结果写出的对象（EVAL 的 X-ENCODED），以及经过复核的前提充分性（EB-II 中为 0）。这些单元因此登记为 `CONDITIONAL`，条件写在 `conditions` 中：

| 条件 | 内容 |
| --- | --- |
| C-MAP | 写方报文取上游本意发出的报文，读方报文取下游在同一连接上的提交（`HSDomain.pi` 的约定） |
| C-COMMIT | 下游确实把剩余字节作为请求提交。没有提交时 SD 1.0 成立，而这正是合法关闭（PH-51） |
| C-ANCHOR | 写方报文起点互异（`core_readings` 的前提） |
| C-TIME | 写方报文取完整的请求，不取超时时已到达的部分（PH-08、33） |
| C-BROWSER | 这一跳是浏览器到服务器的连接（PH-32、33） |
| C-CONV | 这一跳是转换后的 HTTP/1.1 连接，写方报文是前端为每条 HTTP/2 请求本意写出的报文（PH-19–23） |
| C-RESP | 把载体实例化到响应一跳（PH-39、40） |

其中 PH-05 最接近 `COVERED`：L2-1 的固定输入上，SD 1.0 违例当且仅当后端跳过 POST /x 的内容（`SCL2.sc01_iff`，对任意偏差成立）。缺的是把来源的一般陈述接到这个输入上的证据。

**生命周期类现象。** PH-06、08、18、33 的原因是生命周期事件（提前响应、超时后保留连接、缓存命中时跳过读取）。SD 1.0 不判断这些事件本身，但它们造成的边界违反由 SD 1.0 识别。这是本轮把 R5 降为原因维度的主要依据之一（第 7 节）。

### 4.3 `GAP` 与 G3 的独立论证

G3 只在有独立论证时登记（检查程序要求 `g3.argument` 与一条 ARG 依据），`GAP` 还要求一项已确认的违反。本轮 14 个 `GAP` 的论证都是同一个结构：

1. 来源直接陈述了一个具有安全意义的违反（缓存投毒、访问控制绕过等，`facts.confirmed`）；
2. 这一违反落在报文边界之外的语义上，来源的事实不要求两方的报文范围有任何差异；
3. SD 1.0 的判定只看报文范围（A-CARRIER），模型中已有边界正确而内容错误的见证（`sd10_not_pair`、`corruption_strict`）；EV 的两项解释性判断（CTL-DA78-5：边界一致、Host 理解不同；CTL-DA78-10：分帧一致、只有字段规范化不同）也判为不是 `BoundaryViolation`。

所以存在与全部已知事实相容、SD 1.0 成立而违反照样发生的执行。这些 G3 的 `kind` 都是 `SCOPE`：SD 1.0 是请求边界的定义，这些违反本来就不在它的对象中。**本轮没有发现 SD 1.0 在它自己的对象（请求边界）上的缺陷。**

最强的一例是 **PH-24**：来源直接说两方都只看到一条请求（数目维为 no），而前端插入的内部字段落入后端读取的内容。这是历史材料中唯一直接陈述「数目一致」而后果成立的请求方向案例，正是 `corruption_strict` 的历史对应。

PH-42 的论证不同：请求与响应的边界都可以一致，违反在于 RFC 9112 §9.3.2 要求的响应顺序，不在请求方向的任何定义中。

几个形态相同但后果没有确认的单元（PH-12 对 PH-11，PH-25、26、28 对 PH-29、30，PH-54 对 PH-13）登记为 `UNDETERMINED`，在 `argument` 中注明是 `GAP` 候选。按要求，没有已确认后果就不判 `GAP`。

### 4.4 未覆盖原因

一个单元可以有多个原因（主分母中的计数）：

| 原因 | 单元数 | 主要来源 |
| --- | --- | --- |
| G1 HTTP 形式化语义不足 | <!-- n:cause.G1 -->8<!-- /n --> | 时间（PH-08、33）、连接上下文（PH-11）、目标规范化（PH-15）、媒体类型与应用接口（PH-17、27、38、53） |
| G2 Profile 表达能力不足 | <!-- n:cause.G2 -->7<!-- /n --> | 响应方向 6 个：MRESP 的谓词在全部 Profile 上成立（`LRSigma.constant_members`），不区分历史现象；另有服务器到应用的接口（PH-38） |
| G3 SD 安全定义不足 | <!-- n:cause.G3 -->16<!-- /n --> | 14 个 `GAP` 与 PARTIAL 的归属部分；全部是 `SCOPE` |
| G4 历史证据不足 | <!-- n:cause.G4 -->33<!-- /n --> | 按构造写出的对象、未复核的充分性、没有确认的后果 |
| G5 形式化证明尚未完成 | <!-- n:cause.G5 -->20<!-- /n --> | 没有由机制事实推出的对象 |

## 5. SD206：已有增强性质

`requirements.json` 的 `properties` 登记 <!-- n:props -->17<!-- /n --> 项，每项写明已经保证的要求、适用的执行域与仍未保证的要求。要点：

| 性质 | 保证 | 适用域 | 不保证 |
| --- | --- | --- | --- |
| `HopSI` | R1：读方报文有写方归属（与 Q-CROSS 对应） | 任意载体的一跳 | 唯一性、R3、R6、R7 |
| `Exclusive` | R1：读方起点互异 | 同上 | 历史材料中没有只违反它的现象 |
| SD 1.0 | R1（请求方向） | H1、H2、H3 跳与有限链 | R3（`corruption_strict`）、R6、R7、响应方向、送达完整性 |
| `RequestIntegrity` | R1 + 单射来源 + R3（按策略） | 请求方向、有写方参考报文：PAIR 上等于 SD 1.0 ∧ `SD_pair`（`SCInt.pair_ri_iff`），MH2 单向（`SCCore.sdh2_ri`） | R6、R7、响应方向；R3 的覆盖取决于内容观察与策略 |
| `SD_pair` | R3（方法、目标、正文的前缀） | PAIR | 一般空间上的 R1、头字段 |
| `NoExcess`、`SrcBy` | R1 的计数影子 | 有写方参考数的成员 | 只用于否定 |
| `CommitSemIntegrity` | R3（按策略） | 链 | 数量（`SCCore.csi_not_count`）；要与唯一性条款一起用 |
| `ChainIntegrityFull` | R1、R3、生命周期 | 三跳链 | R6、R7 |
| Q-END、`SD_t1` | 两方结束位置相同 | D1 | 把合法关闭判为不同 |
| TD-Σ 成员谓词 | R1（各成员的系统形状） | 见各成员 | R3（`SD_pair` 之外）、R6、R7 |
| `SD_resp`、`no_response_splitting_through_proxy` | 响应方向的 R1 | 经序列化闸门的代理 | R7 |
| `RPairs.rpair_gen` | R7 | 请求方向配对成立的组合 | — |
| `CacheKey.KeySound` | R3-T 在缓存上的形式 | 一个缓存与源站 | 其他组件 |
| `TwoHop.two_hop_no_hv`、`pair_hosts` | R3-F、R3-T | HTTP/1.1 两跳、重新序列化的前端 | 降级 |
| `DowngradeAgree.route_agree_h2` | R3（转换时路由一致） | 按 RFC 翻译 | 不合规的翻译器 |
| `ESFinal.es_final` | 生命周期、至多一次交付 | 合同记录下 | R3、R6 |

**`RequestIntegrity` 是 R1 与 R3 已有的最好的组合，但不是 SD 2.0 的现成答案。** 它对 12 个 R3 缺口的覆盖取决于两个选择：内容观察取什么（PAIR 的 `qw_view` 不含头字段，所以 PH-10、13、30 不在已证实例内；MH2 的 `req_sim` 含头字段），以及策略怎样容许合法规范化（F-NORM）。它在定义上表达不了 R6 与 R7。

## 6. SD207：正常行为对照

`requirements.json` 的 `controls` 登记 <!-- n:freedoms -->7<!-- /n --> 项自由度，区分已有来源支持的与本轮提出、尚待确认的：

| 自由度 | 对照 | 来源 | 候选要求不得禁止的 |
| --- | --- | --- | --- |
| F-PIPE 合法流水线 | PH-49 | F-031，RFC 9112 §9.3.2（F-RFC-07），EV CTL-02 | R1 按报文比较、不按到达时机；R7 要求顺序，不要求一问一答 |
| F-EARLY 提前响应 | PH-50 | F-068，RFC 9112 §9.3（F-RFC-01） | 只要随后读完内容或关闭，「先响应」本身不是违反 |
| F-CLOSE 合法关闭 | PH-51 | F-069、F-166、F-167，F-RFC-01，F-RFC-08，EV CTL-01、CTL-03 | SD 1.0 允许最后一次读取提前结束，必须保留；Q-END 会把它判为不同 |
| F-NORM 合法规范化 | PH-52 | F-RFC-03、F-RFC-02，EV CTL-04、CTL-05 | R3 按声明的策略比较，不要求逐字节相同；规范化保持与字段语义保持互不蕴含（`SDConsolidate.norm_not_sem`），策略要写明取哪一种 |
| F-CONV 合法协议转换 | — | RFC 9113 第 8 节；具体翻译规则是本轮提出的 | R3 以原始提交的语义为参照，不以字节为参照 |
| F-INTERIM 中间与最终响应 | — | RFC 9110 §15.2；「1xx 之后一个最终响应不违反 R7」是本轮提出的 | R7 按最终响应计数 |
| F-REJECT 拒绝与终止 | — | F-RFC-04、F-RFC-05，EV CTL-06、CTL-07 | 拒绝不产生读方报文，被拒绝的请求不需要语义一致 |

四个历史对照都只是开发材料（EVAL 的 RQ-09 规模要求没有满足），不能单独作为下一个候选的检验材料。

## 7. SD208：安全要求的汇总

| 维度 | 处置 | 依据 |
| --- | --- | --- |
| **R1 消息边界完整性（含来源）** | 保留 | <!-- n:req.R1 -->28<!-- /n --> 个单元；来源自己的失步定义（F-000：两方对每条报文在哪里结束达成一致）与 RFC 9112 §11.2。请求方向由 SD 1.0 定义，响应方向没有冻结实例 |
| R2 消息来源完整性 | **并入 R1** | 历史材料中数目维为 yes 的请求方向现象都同时 boundary 维为 yes；数量由边界推出（`SCChar.three_dims`），SD 1.0 就是字节级的单射来源（`SCChar.sd10_srcby`）。端到端的重复提交没有历史案例（OQ-2） |
| **R3 消息语义完整性（端到端）** | 保留 | <!-- n:req.R3 -->18<!-- /n --> 个单元，其中 12 个 `GAP`；分三个方面：R3-T 目标、R3-F 字段表、R3-B 头部与内容的分界及内容 |
| R4 协议转换完整性 | **并入 R3** | PH-19–31 的每个转换现象都是转换后一跳上的 R1 违反，或相对原始提交的 R3 违反；没有一个需要「转换」作为独立的违反种类。保留的是参照点：R3 以原始提交为准 |
| R5 消息生命周期完整性 | **降为原因维度** | 生命周期事件都是原因，危害全部经由 R1 或 R7 实现；正常行为要求生命周期的自由度（F-EARLY、F-CLOSE）。数学上的独立（`SDCore.ci3_not_life`）不构成安全依据 |
| **R6 请求上下文独立性** | 保留（依据弱） | 中间节点对一条请求的安全决定只依据这条请求自己的语义。只有 PH-11 一个已确认现象、一个来源家族，规范中没有直接条文；保留它是因为两方对每条请求的解析可以完全一致，违反在于决定依据了哪一条请求，不能归入 R3 |
| **R7 响应归属完整性** | 保留 | 第 i 个最终响应属于第 i 个请求；PH-42 在边界一致时违反归属（RFC 9112 §9.3.2），是独立依据 |

开放问题（`requirements.json` 的 `open`）：送达完整性（OQ-1）、端到端重复提交（OQ-2）、R3 是否延伸到媒体类型与应用接口（OQ-3）、已读取未提交内容的归属（OQ-4）。前两项与第四项没有历史依据，不进入下一阶段的定义设计，只作为候选定义不得意外排除的情形记录。

## 8. HS 评审移交的观察局限

研究负责人在 #619 的评审中把两项机器证明支持的观察局限交给 SD-II。本轮把它们登记为 `requirements.json` 的 `observation_limits`，并在论证 A-OBS 中引用。

| 编号 | 来源 | 局限 | 对 SD-II-A 的影响 |
| --- | --- | --- | --- |
| OL-1 | #613（已合入） | 按上一条提交的终点重建下一条的起点（`kpi`）时，同一执行被判为 ¬`HopSI`；用执行自己的足迹（`opi`）观察，它满足 `HopSI` 与 `Exclusive`（`HSObs.keep_yes_observation_artifact`）。放弃的字节被消费却不归入任何读方报文（`HSObs.skip_unclaimed`） | 判定依赖观察映射，所以 17 个 `CONDITIONAL` 都带 C-MAP，观察约定写成判定的一部分；消费、归属与完整是三件事 |
| OL-2 | #619（未合入） | 一个规范执行读取并解析了请求头部，却没有提交，读方观察为空；它满足 SD 1.0 的无走私性质，但这不保证已读取内容的完整归属（`HSObl.hs_abnormal_end`） | PH-08、33 中超时时已读的半个请求，PH-18 中命中时已读的头部，都处在这个位置。本轮能识别这些现象，是因为剩余字节随后被提交（C-COMMIT），不是因为观察到了未提交的部分 |

**合法终止必须区分。** 两项局限中被丢弃或未提交的字节，在 PH-51（出错或响应后关闭）、F-REJECT（拒绝并关闭）中完全合法。所以新定义不能要求每条已读请求都被处理，也不能把「有字节未归属」直接当作违反；要求的形式只能是「已读内容要么属于某条提交，要么随连接终止一起丢弃」一类（OQ-4），而历史材料中还没有一个现象需要它。这一项登记为依赖 D-SD-04，并与 HF 的 §9.3 跨事件语义（D-HF-07）一起处理。

## 9. SD209：跨分支依赖

`dependencies.json` 登记 <!-- n:deps -->21<!-- /n --> 项具体依赖，都不阻塞本轮：

| 交付对象 | 依赖 |
| --- | --- |
| HF | 请求目标的形式语义（D-HF-01）；字段表、头部与内容分界、HTTP/2 到 HTTP/1.1 的字段映射（D-HF-02）；连接上下文（D-HF-03）；响应方向（D-HF-04）；时间（D-HF-05）；服务器到应用的接口与媒体类型（D-HF-06）；RFC 9112 §9.3 的跨事件语义（D-HF-07） |
| HS | 合规参与者之间是否可能出现 R3 违反（D-HS-01）；送达完整性与合法关闭的界线（D-HS-02）；响应归属的 NO 问题（D-HS-03） |
| TD | 响应方向成员不能区分历史现象（D-TD-01）；单方公告需要第二个接收方（D-TD-02）；由机制事实推出的分帧对象（D-TD-03） |
| SC | `RequestIntegrity` 在 MBRW、MTIME 上的实例（D-SC-01）；含字段表的内容观察与已有实例的关系（D-SC-02）；R6 能否由已有性质表达（D-SC-03）；R7 与 R1 的关系（D-SC-04） |
| SD-II | R3 的统一定义（D-SD-01）；R6（D-SD-02）；R7（D-SD-03）；观察局限（D-SD-04） |

## 10. SD210：首轮研究结论

1. **SD 1.0 已经能覆盖多少？** 严格意义 0 个。17 个分帧类现象在写明的条件下由 SD 1.0 的定义直接识别，缺的是忠实表示与证据复核，不是定义；2 个响应方向现象的边界部分在把载体实例化到响应一跳后可以识别。
2. **哪些确认存在定义缺口？** 14 个 `GAP`，全部是 SD 1.0 定义范围之外的违反：12 个请求语义（R3），1 个请求上下文（R6，PH-11），1 个响应归属（R7，PH-42）。没有一个是 SD 1.0 在请求边界上的缺陷。
3. **哪些暂时无法裁决？** 14 个 `UNDETERMINED`，原因见 4.4；其中 5 个是形态与 `GAP` 相同但后果没有确认的候选。
4. **`RequestIntegrity` 能否填补？** 对 R3 部分能，条件是选对内容观察与策略（D-SC-02、D-SD-01）；对 R6、R7 不能。
5. **是否需要新增安全性质？** R7 需要，R6 很可能需要但依据弱；R3 首先要研究的是 `RequestIntegrity` 的策略与实例是否足够，不预设需要新的数学定义。本轮不主张 SD 2.0 必须存在，也不主张它的形式。
6. **下一阶段的优先级。** SD-II-B 先为 R3 提取独立的规范依据（RFC 9110 第 5、7 节，RFC 9112 §3.2，RFC 9113 第 8 节，RFC 9111 的缓存键），区分目标、字段、内容三个方面，并写出它必须容许的规范化（F-NORM、F-CONV）；其次 R7（RFC 9112 §9.3.2、RFC 9110 §15.2）；R6 先找第二个来源家族，再决定是否保留。同时请研究负责人裁决 OQ-3 的范围问题。

## 11. 本轮没有做的事与局限

- 没有构造候选定义，没有新增 Rocq 定理；没有修改 SD 1.0、EVAL、EB、TD 或 SC 的任何冻结数据。
- 没有新增历史案例，没有读原文；`facts` 中的事实都是 EVAL 已经提取的，EB 中「原文没有读到」的问题照样存在。
- 判断由一人作出，没有第二人复核；`GAP` 的论证是定义层面的，没有为每个单元构造具体的模型执行。
- 没有在真实软件或环境中复现任何行为。

## 汇总块

<!-- sd-ii-summary:begin -->

由 `scripts/check-sd-ii.py --write-summary` 从 `evidence/sd-ii/` 生成，CI 检查一致。

| 项 | 数目 |
| --- | --- |
| 评价单元 | 54 |
| 研究范围内的历史现象 | 47 |
| 复审后改变范围 | 1 |
| HTTP 与应用交界的案例 | 4 |
| COVERED | 0 |
| CONDITIONAL | 17 |
| PARTIAL | 2 |
| GAP | 14 |
| UNDETERMINED | 14 |
| OUT_OF_SCOPE | 3 |
| CONTROL | 4 |
| G1（未覆盖原因，可多选） | 8 |
| G2（未覆盖原因，可多选） | 7 |
| G3（未覆盖原因，可多选） | 16 |
| G4（未覆盖原因，可多选） | 33 |
| G5（未覆盖原因，可多选） | 20 |
| 保留的安全要求 | 4 |
| 登记的已有性质 | 17 |
| 正常行为的自由度 | 7 |
| 跨分支依赖 | 21 |

<!-- sd-ii-summary:end -->
