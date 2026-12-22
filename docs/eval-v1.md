# EVAL-I 报告：历史研究基准的建立与冻结（EVAL01–EVAL10）

阶段 EVAL-I，2026-12-22。协议见 [`eval-protocol.md`](eval-protocol.md)（v1，已于提交 `465437e` 先行合并并冻结）。数据在 `evidence/eval/`，由 `make check-eval` 检查。

**本阶段不评分。** 下文的所有数字都是基准本身的规模与构成，不是 fv-http 的成绩。成绩单的七项指标全部是「待评价」，要等研究负责人审查本基准之后，从 EVAL-II 起才开始评。

## 结论概要

- **EQ1 的回答：可以，但有三处已知的依赖需要审查。** 基准的分母 D = 46 个现象，来自 27 份 A 层来源的逐节处置（615 个小节，每节都有处置记录）。另有 4 个对照、4 个范围外现象，不进主分母。收录与否由来源的章节决定，「fv-http 没有对应模型」不是排除理由。三处依赖：
  - 来源家族：19 个现象只出自 PortSwigger 系列；
  - 先验接触：46 个现象中 42 个属于执行者读过 fv-http 对应文档的类别；
  - 引文核对：9 份来源只经摘要工具读取，它们的 59 段引文没有逐字比对。
- **事实与解释分开。** 269 条事实全部由来源原文的引文支持，陈述里不出现 fv-http 的定义名或判定词（检查脚本拒绝）。来源可以取得正文的 18 份，其 211 段引文已经由脚本逐字比对原文，0 处不符。
- **已有成果只建索引，不评分。** 62 条已有定理按 Rocq 源码中的实际陈述登记（陈述散列由 CI 核对），54 个现象各有一条索引。索引只说明「有哪些已有定理与该现象有关、哪些文档声称它们相关」，不说明这些定理能解释该现象。
- **冻结。** 协议先于基准合并（`465437e`），来源、主张、事实与现象在本 PR 中按哈希冻结。之后改动分母只能形成新的基准版本，两个版本的成绩须并列公布。

## 1. 交付物与任务对应

| 任务 | 交付物 | 状态 |
| --- | --- | --- |
| EVAL01 评价协议 | `docs/eval-protocol.md` 第 1、2 节 | 冻结（PR #482） |
| EVAL02 历史研究目录 | `evidence/eval/sources.json` | 冻结（本 PR） |
| EVAL03 评价单位 | 协议第 3 节；`evidence/eval/claims.json`、`benchmark.json` | 冻结 |
| EVAL04 独立事实基准 | `evidence/eval/evidence.json` | 冻结 |
| EVAL05 解释等级 | 协议第 5 节，`evidence/eval/rubric.json` | 冻结（PR #482） |
| EVAL06 独立性检查 | 协议第 6 节（IC1–IC8） | 冻结（PR #482） |
| EVAL07 证据充分性 | 协议第 7 节；六个证据槽位由脚本计算充分性 | 冻结 |
| EVAL08 既有成果索引 | `evidence/eval/prior-results.json` | 登记（不冻结；陈述散列失效时须重新核对） |
| EVAL09 机器可读基准 | `evidence/eval/schema.json`、`scripts/check-eval.py`、`scripts/test_check_eval.py` | 冻结 |
| EVAL10 基准冻结 | 本报告、`evidence/eval/freeze.json` | 本 PR |

## 2. 来源目录（EVAL02）

| 层 | 读取方式 | 数目 | 引文核对 |
| --- | --- | --- | --- |
| A | HTML 全文（PortSwigger 五篇、Node.js 两份公告、Cloudflare Pingora） | 8 | 脚本逐字比对 |
| A | PDF 全文（FRAMESHIFTER、HTTP Garden、HDHunter、WAFFLED、Topcuoglu 等 2025） | 5 | 脚本逐字比对 |
| A | CVE 记录（cvelistV5 的 JSON） | 5 | 脚本逐字比对 |
| A | 只经摘要工具读取（Watchfire 2005、T-Reqs、Gudifu、Klein 2020、Untangle、Hindawi 2022、CWE-444、CAPEC-33、CAPEC-273） | 9 | **未逐字比对** |
| B | 只登记书目（R5，归功的一层出处） | 11 | 不适用 |

- 六个固定检索式的结果、被拒绝的 7 个检索结果及理由都登记在 `sources.json`。
- A 层来源共 615 个正文小节：110 节含现象，43 节只含一般主张，462 节按七类理由排除。排除最多的是背景、方法与统计。每个 `X-CASE` 都指明它是哪个现象的又一个实例。
- **已知遗漏**，不在任何协议途径中，所以没有收录：
  - `docs/kettle-mapping.md` 只引用、没有作为研究对象的 gixy `httpsplitting`、0ang3el *websocket-smuggle*、Pingora 2026 年的 Upgrade 走私说明、Traefik CVE-2026-71324；
  - HTTP/3 方向的 H3Act；
  - 以上来源引用的、超过一层的出处。

  这些遗漏如果收进来，会形成新的基准版本。

**全文取得后的更正。** 原先只经摘要工具读取的 6 份来源，在网络放行后取得了全文，逐字核对时发现摘要工具的定位并不可靠：

- Topcuoglu 等 2025：9 条事实原来标在 §6.3.x 的三个案例研究下，实际出自 §2.3 的攻击介绍。按原文重新抽取 §6.3.1–§6.3.3 后，多出两个此前没有的现象：路径参数的识别不同（PH-53）、绝对形式请求目标与 Host 字段的取舍不同（PH-54）。
- FRAMESHIFTER：一条事实属于 §7.5 而不是 §6.1.10，§6.1.10 与 §3.2 改用各自原文的引文。
- WAFFLED：§4.3 的结果事实原来引的是 §5.4 的方法定义，已改为 §4.3 自己的句子。
- Cloudflare Pingora：一条事实原来标错了小节。
- HTTP Garden：一处引文改为 PDF 中的实际拼写。
- 两份来源的作者表补全。

这说明其余 9 份摘要来源的定位与引文同样可能有错，是本基准最大的已知数据风险（第 7 节）。

## 3. 评价单位与去重（EVAL03）

| 单位 | 数目 |
| --- | --- |
| 主张（现象 131、一般 21、经验 16、概率 8、建议 4） | 180 |
| 事实（机制 141、背景 64、结果 64） | 269 |
| 现象（主分母 46、对照 4、范围外 4） | 54 |
| 案例（具体产品上的实例，不进分母） | 18 |

- 现象按五元键去重：方向、链路形态、上游读法、下游读法、结果。同一研究的不同表述、同一机制的不同触发方式（例如混淆的 `Transfer-Encoding`、经 CRLF 注入的 `Transfer-Encoding`）合并为一个现象，不提高覆盖率。合并 15 次、拆分 6 次，每次都在 `benchmark.json` 的 `merge_log` 里写明理由。
- 一般主张（例如「走私是一台服务器看到一个请求、另一台看到两个」）不进主分母，EVAL-V 单独评价。
- 案例只记录「某产品出现过某现象」，不另立现象。

## 4. 独立事实基准（EVAL04、EVAL07）

- 每条事实带来源、小节定位、原文引文、中文陈述和角色（机制、结果、背景），并标注它填充六个证据槽位中的哪几个：触发、拓扑、读法、结果、连接、后果。
- 充分性由脚本从槽位计算，不由评价者判断。主分母中 SUFFICIENT 23、PARTIAL 17、INSUFFICIENT 6。证据不足的现象保留在分母中，以后评价时它们的未达到原因记为 `E-FACT`，与理论本身的不足分开统计。
- **来源标签。** 每个现象与对照带一个来源自己给出的判断，判断依据写在 `benchmark.json` 的说明里：
  - `boundary`：来源说明两方对报文在哪里结束或报文个数判断不同；
  - `not_boundary`：来源说明两方一致，或连接已关闭；
  - `undetermined`：其他情形。

  标签只用来源的话，不用 SD 的定义。标签确定的现象与对照共 33 个，是「SD 与独立标准一致率」的候选分母。
- RFC 9110/9112、实现源码与修复提交、测试记录不是研究或公告，不进目录。以后评价时，它们可以作为 I 类（独立）前提依据（协议第 6.1 节）。

## 5. 既有成果索引（EVAL08）

`prior-results.json` 登记了 62 条定理。登记依据是源码中去掉注释、压缩空白后的陈述，不是文档摘要或定理名。

| 形状 | 数目 | 说明 |
| --- | --- | --- |
| 全称 | 6 | 对所有 profile 或所有输入成立，只有良构类前提 |
| 条件 | 19 | 全称，但带实质性前提；多数安全定理的前提恰好排除了攻击所需的情形 |
| 存在 | 2 | 存在一个例子，例子里的偏差是作为输入给出的 |
| 固定见证 | 35 | 在固定字节或固定抽象配置上的计算 |

主分母 46 个现象的索引情况（**不是评分**）：

- 23 个关联到至少一条全称或条件定理；
- 10 个只关联到固定见证；
- 13 个没有找到任何已有成果；
- 15 个没有任何既有文档声称覆盖它。

登记时注意到的三点，留给 EVAL-II 核对：

- `SDControls.ctl_p_*` 是作者按公开类别写出的抽象配置，再用 `classify` 计算判定。这是分类，不是从来源推出的结论；按协议，这类依据最多支持 L1。
- `Kettle.cl0_needs_a_deviation`、`zero_cl_second_request` 对所有 RFC profile 成立，但只在一段固定载荷上，登记为 `fixed_instance`，不能当作全称定理使用。
- `BodyDev`、`Browser`、`Expect` 中的攻击见证都把偏差（例如 `cl0_all`、`skip_x`）作为输入给出。它们说明「有这个偏差就会走私」，不说明某个实现为什么有这个偏差。

## 6. 验收问题的自查

| 问题 | 现状 |
| --- | --- |
| 分母是否独立于现有理论 | 收录由来源章节决定，每节有处置；排除理由限于七类，不包括「没有模型」「无法形式化」；分母由脚本从 `benchmark.json` 计算 |
| 同一研究的重复是否抬高覆盖率 | 五元键去重，合并与拆分都有记录；来源家族分层单列，PortSwigger 单一来源的现象 19 个 |
| 分类是否被当作推导 | 协议规定分类最多 L1，循环论证最多 L2；索引中逐条标出固定见证与抽象配置 |
| 定理是否按实际陈述核对 | 陈述散列登记在 `prior-results.json`，源码变化时 CI 报错 |
| UNKNOWN 是否保留并说明原因 | 本阶段不评分；证据不足的现象留在分母，原因代码 `E-*`、`M-SCOPE`、`T-*` 分列，四部分之和恒等于 D |
| 协议是否先于评分冻结 | 协议提交 `465437e` 先合并，`freeze.json` 记录它，脚本核对它是当前历史的祖先、且其中不含基准文件 |
| 是否修改冻结的候选定义 | 没有修改 Profile 3.0、SD v1.0 或任何定理；`baseline.json` 记录被评价对象的指纹 |

## 7. 局限

1. **评价者不独立。** 协议、抽取与以后的评价由同一个 Agent 完成，它事先读过 fv-http 的映射文档。主分母中 42 个现象属于已接触类别，只有 4 个是留出的。外部审阅：`NOT_PERFORMED`。
2. **9 份来源只经摘要工具读取。** 它们的 59 段引文与小节定位没有逐字比对。第 2 节的更正说明这类读取会把引文放错小节，甚至漏掉现象。PDF 托管在代理拒绝的主机上（swsprec.com、par.nsf.gov、i.blackhat.com、ndss-symposium.org、mitre.org）。
3. **对 PortSwigger 系列的依赖。** 19 个现象只有 PortSwigger 一个来源家族，8 个两者都有。
4. **B 层只登记书目。** 11 份被归功的出处（例如 Regilero 2016、Klein 2004、Bobrov、H2C smuggling）的正文没有读取，它们可能含有未收录的现象。
5. **已知遗漏**见第 2 节。
6. **槽位标注与去重键由同一执行者判断。** 脚本检查结构，不检查判断本身。

## 8. 需要研究负责人决定的事项

- **L4 的依据规则是否保留。** 协议要求 L4 的每条 Profile 属性前提都有 I 类依据：标准文本、现象来源之外的独立来源，或有实现对应证据的源码模型。同一来源对单个组件机制的陈述属于 S 类，只算「条件推导」，与 L4 分开公布，不计入主指标。多数现象的组件行为只有发现者自己描述过，所以这条规则可能让主指标很低。是否保留须在评分开始前决定；改规则须新建协议版本。
- **是否补读 9 份摘要来源的全文。** 这需要放行第 7 节列出的主机，或由研究负责人提供 PDF。补读后如果定位或现象有变，就形成基准 v2，与 v1 并列公布。
- **是否把已知遗漏收进基准 v2。**

## 9. 汇总（脚本生成）

<!-- eval-summary:begin -->
基准版本 `eval-benchmark-v1`（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。

| 项 | 数目 |
| --- | --- |
| A 层来源（取得正文 / 取不到） | 27 / 0 |
| B 层来源（只登记书目） | 11 |
| 主张 / 事实 / 案例 | 180 / 269 / 18 |
| **主分母 D（现象）** | **46** |
| 对照 / 范围外 | 4 / 4 |
| 来源标签确定的现象与对照（一致率的候选分母） | 33 |
| 一般主张（另计） | 21 |

**主分母的分层**

| 分层 | 分布 |
| --- | --- |
| 方向 | request 40、response 6 |
| 链路形态 | 不限链路 4、浏览器 → 服务器 3、H1 前端 → H1 后端 24、H2 前端 → H1 后端 10、单一组件 5 |
| 来源家族 | PortSwigger only 19、both 8、others only 19 |
| 先验接触 | held_out 4、prior_use 42 |
| 来源侧充分性 | INSUFFICIENT 6、PARTIAL 17、SUFFICIENT 23 |

**现象清单**

| 编号 | 现象 | 方向 | 链路 | 来源数 | 来源侧充分性 | 来源标签 |
| --- | --- | --- | --- | --- | --- | --- |
| PH-01 | CL.TE：前端按 Content-Length、后端按 chunked | request | H1 前端 → H1 后端 | 7 | SUFFICIENT | boundary |
| PH-02 | TE.CL：前端按 chunked、后端不按 chunked | request | H1 前端 → H1 后端 | 5 | PARTIAL | boundary |
| PH-03 | CL.CL：两方从 Content-Length 得出不同长度 | request | H1 前端 → H1 后端 | 6 | SUFFICIENT | boundary |
| PH-04 | TE.TE：两方都按 chunked，块边界不同 | request | H1 前端 → H1 后端 | 2 | SUFFICIENT | boundary |
| PH-05 | CL.0：前端按 Content-Length、后端忽略请求内容 | request | H1 前端 → H1 后端 | 5 | SUFFICIENT | boundary |
| PH-06 | 0.CL：前端认为没有请求内容、后端按 Content-Length 等待 | request | H1 前端 → H1 后端 | 4 | SUFFICIENT | boundary |
| PH-07 | 头部块结束位置不同 | request | H1 前端 → H1 后端 | 2 | SUFFICIENT | boundary |
| PH-08 | 超时后把剩余内容当作新请求（服务器侧） | request | H1 前端 → H1 后端 | 2 | PARTIAL | boundary |
| PH-09 | 请求拆分：上游的一个请求在下游成为两个完整请求（H1） | request | H1 前端 → H1 后端 | 1 | SUFFICIENT | boundary |
| PH-10 | 字段对前端不可见、对后端可见（H1） | request | H1 前端 → H1 后端 | 2 | SUFFICIENT | boundary |
| PH-11 | 只对连接上的第一个请求做 Host 校验 | request | H1 前端 → H1 后端 | 1 | SUFFICIENT | boundary |
| PH-12 | 按连接上第一个请求的 Host 路由 | request | H1 前端 → H1 后端 | 1 | PARTIAL | boundary |
| PH-13 | 重复 Host 字段取首个或末个 | request | H1 前端 → H1 后端 | 1 | SUFFICIENT | undetermined |
| PH-14 | 路径分隔符的识别不同（编码的问号） | request | H1 前端 → H1 后端 | 1 | SUFFICIENT | undetermined |
| PH-15 | 路径规范化不同导致访问控制绕过 | request | H1 前端 → H1 后端 | 1 | PARTIAL | undetermined |
| PH-16 | 缓存键与后端路径不同导致错误响应被缓存 | request | H1 前端 → H1 后端 | 2 | SUFFICIENT | undetermined |
| PH-17 | 防火墙与应用对请求内容格式的解析不同 | request | H1 前端 → H1 后端 | 1 | SUFFICIENT | undetermined |
| PH-18 | 缓存命中时不读完请求内容 | request | 不限链路 | 2 | PARTIAL | boundary |
| PH-19 | H2.CL：前端按 HTTP/2 帧长度、后端按 Content-Length | request | H2 前端 → H1 后端 | 1 | SUFFICIENT | boundary |
| PH-20 | H2.TE：前端按 HTTP/2 帧长度、后端按 chunked | request | H2 前端 → H1 后端 | 2 | SUFFICIENT | boundary |
| PH-21 | H2.0：前端按 HTTP/2 帧长度、后端忽略请求内容 | request | H2 前端 → H1 后端 | 2 | SUFFICIENT | boundary |
| PH-22 | 降级生成的请求声明的长度大于实际内容 | request | H2 前端 → H1 后端 | 1 | PARTIAL | boundary |
| PH-23 | 请求拆分：上游的一个请求在下游成为两个完整请求（H2 降级） | request | H2 前端 → H1 后端 | 2 | PARTIAL | boundary |
| PH-24 | 降级后内容起点不同 | request | H2 前端 → H1 后端 | 1 | SUFFICIENT | boundary |
| PH-25 | 重复的 :path 伪字段 | request | 不限链路 | 1 | INSUFFICIENT | undetermined |
| PH-26 | :authority 与 host 同时出现 | request | 不限链路 | 1 | INSUFFICIENT | undetermined |
| PH-27 | :scheme 被用于拼接 URL | request | 单一组件 | 1 | PARTIAL | undetermined |
| PH-28 | 降级时含冒号的字段名被拆开 | request | H2 前端 → H1 后端 | 1 | PARTIAL | boundary |
| PH-29 | :method 中的空格注入请求行 | request | H2 前端 → H1 后端 | 1 | SUFFICIENT | undetermined |
| PH-30 | 以空格开头的字段名在降级后成为续行 | request | H2 前端 → H1 后端 | 1 | SUFFICIENT | boundary |
| PH-31 | 降级后的请求在源站出错，错误响应被缓存 | request | H2 前端 → H1 后端 | 1 | PARTIAL | undetermined |
| PH-32 | 客户端侧 desync：服务器忽略浏览器请求的 Content-Length | request | 浏览器 → 服务器 | 1 | SUFFICIENT | boundary |
| PH-33 | 客户端侧暂停 desync（借助延迟数据包） | request | 浏览器 → 服务器 | 1 | SUFFICIENT | boundary |
| PH-34 | Node.js llhttp 的 Transfer-Encoding 解析与校验缺陷 | request | 单一组件 | 2 | INSUFFICIENT | undetermined |
| PH-35 | Node.js llhttp 的多行 Transfer-Encoding 处理缺陷 | request | 单一组件 | 3 | INSUFFICIENT | undetermined |
| PH-36 | Node.js llhttp 接受不以 CRLF 结束的行 | request | 单一组件 | 4 | INSUFFICIENT | undetermined |
| PH-37 | Node.js 作为代理时续行使 Transfer-Encoding 被当作 chunked 并转发非法值 | request | H1 前端 → H1 后端 | 1 | PARTIAL | undetermined |
| PH-38 | 服务器的 Content-Length 与应用实际读取的内容不一致 | request | 单一组件 | 1 | PARTIAL | undetermined |
| PH-39 | 前端按 HEAD 响应的 Content-Length 读取不存在的内容 | response | H1 前端 → H1 后端 | 2 | SUFFICIENT | boundary |
| PH-40 | 前端把 100 Continue 当作最终响应 | response | H1 前端 → H1 后端 | 2 | SUFFICIENT | boundary |
| PH-41 | 前端读取越过响应结尾并转发多余字节 | response | H1 前端 → H1 后端 | 1 | PARTIAL | boundary |
| PH-42 | 流水线请求的响应次序被打乱 | response | H1 前端 → H1 后端 | 1 | PARTIAL | boundary |
| PH-43 | 网关转发应用响应时不按其分帧 | response | 不限链路 | 1 | PARTIAL | boundary |
| PH-44 | 反向 desync：注入的 Content-Length 使一个响应被读作两个 | response | 浏览器 → 服务器 | 1 | PARTIAL | boundary |
| PH-45（范围外） | Expect 使服务器在响应中泄露内存内容 | response | 单一组件 | 1 | INSUFFICIENT | undetermined |
| PH-46（范围外） | 响应头注入 | response | 单一组件 | 1 | INSUFFICIENT | undetermined |
| PH-47（范围外） | 负数长度使单个服务器陷入循环 | request | 单一组件 | 1 | INSUFFICIENT | undetermined |
| PH-48（范围外） | 转换后的请求使代理失去响应 | request | 单一组件 | 1 | INSUFFICIENT | undetermined |
| PH-49（对照） | 对照：流水线请求与走私的表象相同 | request | H1 前端 → H1 后端 | 2 | PARTIAL | not_boundary |
| PH-50（对照） | 对照：服务器提前响应但仍读取内容 | request | 浏览器 → 服务器 | 1 | PARTIAL | not_boundary |
| PH-51（对照） | 对照：服务器在出错或响应后关闭连接 | request | 不限链路 | 2 | PARTIAL | not_boundary |
| PH-52（对照） | 对照：前端改写有歧义的请求后转发 | request | H1 前端 → H1 后端 | 1 | PARTIAL | not_boundary |
| PH-53 | 路径参数的识别不同（缓存欺骗） | request | H1 前端 → H1 后端 | 1 | PARTIAL | undetermined |
| PH-54 | 绝对形式请求目标与 Host 字段的取舍不同 | request | H1 前端 → H1 后端 | 1 | INSUFFICIENT | undetermined |

**成绩单**

| 核心指标 | 当前结果 | 分母 |
| --- | --- | --- |
| 历史研究分类覆盖率 | 待评价 | 46 |
| Profile 表达覆盖率 | 待评价 | 46 |
| **Profile 独立推导覆盖率**（主指标） | 待评价 | 46 |
| SD 与独立标准一致率 | 待评价 | 不超过 33 |
| 普遍定理覆盖率 | 待评价 | 46 |
| 外部证据不足比例 | 待评价 | 46 |
| 理论本身不足比例 | 待评价 | 46 |
<!-- eval-summary:end -->
