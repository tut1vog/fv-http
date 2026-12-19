# 外部定义边界与规范充分性：第八阶段（DA71–DA80）

这一阶段处理 DA70 留下的四项 O2 义务，并对 DA 分支做一次阶段收敛。约束如下：

- SD v1.0 冻结接口不变；不扩展任何实现模型。
- 文献没有提到某种现象，不等于文献排除了它。
- 某个片段有独立见证，不等于它与其他片段互斥。
- 自然语言解释不写成机器验证的定理。
- 不假设各来源讨论的是同一个对象。
- O2 中的部分义务允许永久保留为外部义务。

每条陈述标一个类别：**[文献]** 来源原文，**[解释]** 规范解释，**[定理]** Rocq 已证，**[判断]** 研究者判断。证据等级沿用 DA69：M 数学，C 条件对应，I 人工解释，U 未知。

| 文件 | 内容 |
| --- | --- |
| `theories/DAExternal.v`（增补） | DA74 `bv_iff_readings`、`hidden_overread_at`、`unowned_cases`、`readings_overlap`；DA75 `core_readings`、`ext_readings` |
| `docs/da-external-v1.md`（修正） | 「三者互相独立的片段」改为「可单独出现，不互斥」；O2.3 指向本文第 3 节 |

## 1. DA71：补齐 W1、A1、A5

三份全文均在 2026-12-19 查阅。

| 编号 | 文献 | 位置 | 要点 |
| --- | --- | --- | --- |
| W1 | Linhart、Klein、Heled、Orrin，*HTTP Request Smuggling*，Watchfire，2005（正文 21 页，章节未编号） | Executive summary、Introduction、「HRS techniques」 | **[文献]** 引言称之为「a new hacking technique that targets HTTP devices」，适用于「whenever HTTP requests originating from a client pass through more than one entity that parses them」。攻击者发出的请求使「the two attacked devices to see different sets of requests」。主要例子是两个冲突的 Content-Length；也包括头部续行、冒号前空格等语法差异。后果包括缓存投毒、防火墙/IPS 规避、请求劫持、凭据劫持、XSS。多数例子使用 keep-alive，但没有写成普遍要求 |
| A1 | Jabiyev、Sprecher、Onarlioglu、Kirda，*T-Reqs*，CCS 2021（作者提供的全文） | 摘要、§2.2、§5.1–§5.3 | **[文献]** 摘要：「HTTP Request Smuggling (HRS) is an attack that exploits the HTTP processing discrepancies between two servers」。§2.2：「the entry and exitpoints disagree on the bounds of the message」。§5.1：「We specifically look for mismatches between parsed message body lengths」。§5.3：「We ensure that the connection between the two servers is persistent, as HRS requires this」。确认方法：在同一连接上发送走私请求和普通请求，看后者是否收到 exitpoint 的错误响应 |
| A5 | Jabiyev、Gavazzi、Onarlioglu、Kirda，*Gudifu*（作者提供的全文）。PDF 本身没有标会议与年份；NSF 记录为 ACM、Padua，与用户给出的 RAID 2024 一致 | §1、§3.5、§6、§6.3 | **[文献]** §6.3（转述）：攻击者能「smuggle an additional request through the reverse proxy」进入代理到上游的连接。判据主要是分帧差异：两台服务器转发的体长度或 Content-Length 不同；头部解析差异只有在影响分帧时才有意义。§1 把走私和缓存投毒一起称为 discrepancy attacks，§6 把访问控制绕过、CPDoS、走私列为不同场景。连接复用是实验设置，不是定义要求 |

更新后的定义要素矩阵如下（只列变化的行；其余行见 v1 第 3 节）：

| 来源 | E1 两方 | E2 解释不同 | E3 落在边界 | E4 请求个数或分组不同 | E5 连接复用 | E6 只限解析差异 | E7 需要攻击者或危害 | E8 方向 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| W1 | ✓ | ✓ | 主要是分帧；头部语法差异也计入，前提是它造成请求集合不同 | ✓ | U（多数例子使用，没有写成要求） | ✓ | ✓ | 请求 |
| A1 | ✓（两台服务器） | ✓ | ✓（bounds、体长度） | ✓（由确认步骤检验） | ✓（§5.3 明确要求） | ✓ | ✓ | 请求 |
| A5 | ✓ | ✓ | ✓（分帧为主） | ✓（additional request） | U（只是实验设置） | ✓ | ✓ | 请求 |

**[判断]** 补齐之后，A1 是收集到的来源中对边界最明确的一个：差异就是体长度不一致，确认标准是多出一个请求。这直接对应 `Hidden`。

## 2. DA72：定义层次复核

| 来源 | 主层次 | 次层次 | 说明 |
| --- | --- | --- | --- |
| R1（RFC 9112 §11.2） | 现象 | 机制（protocol parsing） | 「隐藏额外请求」描述的是现象，同时点明成因 |
| C1（CWE-444） | 弱点 | — | 描述产品性质：解释不一致 |
| C2（CAPEC-33） | 攻击模式 | 机制、后果 | 攻击者、前提、后果 |
| W1 | 攻击（技术） | 现象（different sets of requests） | — |
| K1、K2 | 现象 | 后果 | where each message ends；prefix |
| K3 | 现象 | — | 明确与解析差异（机制）脱钩 |
| A1 | 攻击 | 现象（bounds）、机制（processing discrepancies） | 操作性判据是体长度不一致 |
| A2 | 机制（转换异常） | 后果（走私是其一） | — |
| A3 | 现象（请求流解释的实质差异） | 机制 | 「substantially」没有定义 |
| A4 | 后果族（discrepancy attack） | 机制（framing confusion） | 走私是其中一类 |
| A5 | 攻击族 | 机制（分帧差异） | — |

SD v1.0 处在**现象层**：它只比较发送的请求结构与读出的请求结构，不要求某种成因、攻击者或后果。**[判断]** 建议把这一定位写进项目的正式声明（见第 10 节）。

## 3. DA73：收窄 O2.3

v1 中的 O2.3 写的是：「除 `DupRead` 外，在至少两方、连接复用的条件下，S 属于 L_RFC 与 L_Kettle」。这个说法过强。两方、连接复用加上抽象的边界违反，推不出各来源定义中的全部语义要素。

现在 O2.3 降为**开放的解释性命题**，按来源分别列出：从一个 S 的实例（`Hidden` 或 `Overread`）推出它属于该来源的 L，还需要哪些附加条件。

| 命题 | 来源 | 除「两方、连接复用」之外还需要的条件 | 状态 |
| --- | --- | --- | --- |
| O2.3-R1 | RFC 9112 §11.2 | ① 违反由接收方之间的协议解析差异造成；② 多出的请求藏在发送方当作一个请求的字节里，即 `Hidden` 的起点落在某个发送请求的足迹内部；③ `Overread` 是否属于「隐藏额外请求」，原文没有说 | 开放（I/U） |
| O2.3-W1 | Watchfire 2005 | ① 输入由攻击者构造；② 两个设备看到的请求集合不同，这一点 `Hidden` 和 `Overread` 都满足 | 开放（I） |
| O2.3-K | Kettle 2019/2025 | ① 边界不一致使字节被归入另一个请求：`Hidden` 与 `Overread` 都满足；② 2019 年的版本还要求后果作用于下一个请求（prefix）；2025 年的版本不要求解析差异 | 开放（I） |
| O2.3-K2 | Kettle 2022 | 写方是浏览器，并且浏览器复用了连接 | 开放（I） |
| O2.3-A1 | T-Reqs | ① 体长度不一致；② 在同一持久连接上，下一个请求的响应可以观察到这种不一致 | 开放（C/I）：① 对应 `Hidden` 与 `Overread`，② 是可观察性条件，SD 不涉及 |
| O2.3-A4 | Topcuoglu 2025 | ① 至少两台服务器，并且不是单台服务器的 bug；② 产生危害 | 开放（I） |
| O2.3-A5 | Gudifu | 多出的请求经过反向代理进入上游连接 | 开放（I）：对应 `Hidden` |
| O2.3-C | CWE-444、CAPEC-33 | 有中间方；输入是畸形报文；CAPEC 还要求攻击者 | 开放（I） |

注意：表中「需要」是指从 S 推到 L 时要补的条件，而不是说文献明确排除缺少这些条件的情形。文献没有讨论的情形，记作 U。

## 4. DA74：三种读法的逻辑关系

| 性质 | 结论 | 定理 | 等级 |
| --- | --- | --- | --- |
| 穷尽 | 在 `WellAnchored` 与排中律（作为前提）下：`BoundaryViolation` ⇔ `Hidden` ∨ `Overread` ∨ `DupRead` | `bv_iff_readings`（由 `bv_readings`、`hidden_bv`、`overread_bv`、`dupread_bv` 组成） | M |
| 可单独出现 | 每一种都可以在另两种不出现时出现 | `hidden_only`、`overread_only`、`dupread_only` | M |
| 一跳上不互斥 | 同一跳上三种可以同时出现 | `readings_overlap` | M |
| 同一读方报文上互斥 | 同一个读出的请求不可能既是 `Hidden` 又是 `Overread` | `hidden_overread_at` | M |
| 同一读方报文上穷尽 | 一个没有归属的读出请求，必是两者之一 | `unowned_cases` | M |

所以准确的说法是：三种读法是 `BoundaryViolation` 的**穷尽、可单独出现、但不互斥**的三个片段；在单个读出的请求上，`Hidden` 与 `Overread` 构成划分。

证据需要分三层，彼此不能代替：

1. 上表的数学分解：M 级。
2. 某个来源的定义可以读作 `Hidden` 或 `Overread`：C 级（第 3 节）。
3. 这种读法完整代表作者原意：需要外部论证，本仓库无法给出（第 8 节）。

需要说明的一点：`bv_readings` 的证明本质上是把 SD 定义取否定后展开。它说明三种读法在数学上覆盖了 SD，但不说明文献中的概念必然具有同样的结构。三种读法的定义不调用 SD 谓词，但沿用了 SD 的载体表示（起点加足迹），所以独立性是有限的。**[判断]**

## 5. DA75：SD 的核心与扩展

SD v1.0 不作任何修改。文档层面把 `BoundaryViolation` 的两个子句分开说明：

| 概念 | 数学性质 | 等价的读法 | 定位 |
| --- | --- | --- | --- |
| 文献核心候选 | ¬`HopSI` | `Hidden` ∨ `Overread`（`core_readings`，需 `WellAnchored` 与排中律） | 请求来源与边界的违反；与 R1、K1–K3、A1、A5 有条件对应（C 级），仍待外部确认 |
| 身份唯一性扩展 | ¬`Exclusive` | `DupRead`（`ext_readings`，需排中律） | SD 主动引入的安全要求，见第 6 节 |
| SD v1.0 完整定义 | `BoundaryViolation` = 两者析取 | `bv_iff_readings` | 广义的请求结构安全性质 |

今后的报告里，「SD 判定为走私」应理解为「文献核心候选 ∪ 身份唯一性扩展」；只有前者有外部文献的条件对应。

## 6. DA76：`Exclusive` 的规范依据

**[判断]** 结论：`Exclusive` 作为身份唯一性原则是合理的，并且有内部理论支持；但它的依据是规范性的，不来自所收集的文献。所以保留它，并在文档中标为扩展。

内部依据（均为 **[定理]**）：

- **独立原则推出它。** DA03 的授权唯一性（`AuthUnique`、令牌形式 `TokenUnique`）是在不使用 SD 定义的条件下提出的；`dtoken_iff` 说明 `DToken` ⇔ `HopSI` ∧ `Exclusive`。DA04–DA06 的逐单元授权、事件匹配、资源消费，在相应前提下都推出 `Exclusive`（`dunit_excl`、`matched_excl`、`resource_excl`）。也就是说，从几条互相独立的原则出发，都会得到唯一性。
- **多路复用中不可缺少。** `unit_split`：同一个流被当作两个请求交付，单元互不相交、声明也诚实，但在令牌原则下不安全。没有唯一性，这种情形无法排除。`TokLinear` 是 `MSafe` 的三个独立组成部分之一（`msafe_three`）。
- **在 H1 上是空要求。** 良构 H1 读方自动满足 `Exclusive`（`h1_exclusive`）。它只约束多路复用载体，不会给 H1 增加额外的判定。

需要区分的相邻性质：

- ES 分支的 `LogicalAMO`（逻辑请求至多提交一次）是跨尝试、跨连接的性质。`i_dup` 满足 SD 边界，却违反 `LogicalAMO`（ES58）。`Exclusive` 只约束一跳之内，所以两者不同。
- 文献没有把 `DupRead` 称为走私，但也没有讨论它。所以这里不能说文献排除了它，只能说缺少外部支持。

## 7. DA77：CWE-444 与内容完整性

CWE-444 描述的是中间方对请求（或响应）的解释与端点不一致，范围包括同边界下的字段差异。SD 中与之相关的定义有：

| SD 定义 | 含义 | 关系 |
| --- | --- | --- |
| `BoundaryViolation` | 边界与身份 | 只覆盖 CWE-444 中影响边界的部分 |
| `CommitSemIntegrity` | 每个最终提交有唯一来源，并满足内容策略 | 覆盖同边界下的内容差异 |
| `RequestIntegrity` | `HopSI` ∧ `Exclusive` ∧ `E2EExclusive` ∧ `CommitSemIntegrity`（`ri_general`） | 边界与内容的合取 |

已有定理：

- `boundary_not_integrity`：`BoundaryViolation` ⇒ ¬`RequestIntegrity`；
- `corruption_strict`：边界与来源全部成立，只有内容失败。

可以支持的对应（C/I 级）：在请求方向上，把 CWE-444 的「解释不一致」读作「边界不同，或提交内容违反既定内容保持策略」，那么 L_CWE ⊆ ¬`RequestIntegrity`。

`corruption_strict` 只说明**存在**边界完整而内容完整性失败的情形；它不说明同边界的每一种字段差异都违反 `RequestIntegrity`，因为内容策略可以允许一些差异（例如规范化）。所以准确的说法是：对于违反既定内容保持策略的字段差异，边界完整性本身不足以保证请求内容完整性。哪些差异违反策略，由内容策略决定（O11）。

这个对应的限制：

- 内容保证是规范化层级的，不是一般字段语义（`norm_not_sem`、`sem_not_norm`，即 O11）。CWE 所说的「解释」可能比规范化更细。
- 响应方向在 SD v1.0 中没有实例化。
- CWE 要求中间方和畸形输入；`RequestIntegrity` 是端到端性质，两者的讨论对象不同。
- 反方向（每个 ¬`RequestIntegrity` 是否都属于 CWE-444）是 U。例如单独违反 `E2EExclusive` 的情形，CWE 的文字没有涉及。

## 8. DA78：外部充分性的独立审阅规范

目的：让第三方在不看 SD 判定的前提下，按各来源的定义对一组情形分类，再与 SD 的判定比较。

**材料**

- 本文和 v1 的来源清单与原文摘录，以及原文链接。
- 一组用中性语言描述的抽象情形，见下表。不提供 SD 术语，也不提供 SD 判定。
- 每个来源一张标注表：情形 × {属于、不属于、无法判断}。

**情形（评审时只提供左两列）**

| # | 情形 | SD 判定（不提供给评审者） |
| --- | --- | --- |
| 1 | 前端按一个长度转发，后端按另一个长度读，后端多读出一个请求 | `Hidden` |
| 2 | 后端读一个请求时，吞进了下一个客户请求的开头 | `Overread` |
| 3 | 前端停发内容后复用连接，后端把下一个请求当作内容 | `Overread` 或 `Hidden`，取决于后续字节 |
| 4 | 浏览器复用连接，服务器没有读完内容就作答 | U：没有记录后续接收时无法判断；只有记录到服务器把剩余内容读成一个请求时才是 `Hidden` |
| 5 | 边界一致，前端与后端对 Host 的取值理解不同 | 不是 `BoundaryViolation`；违反内容完整性 |
| 6 | 一个多路复用流被接收方当作两个请求交付 | `DupRead` |
| 7 | 只有一台服务器，它把合规客户发来的一个请求读成两个 | `Hidden` |
| 8 | 代理在重试时把同一个逻辑请求通过新连接再发一次 | 各跳都不违反；违反 ES 的 `LogicalAMO` |
| 9 | 应用回显的头部中带 CRLF，响应被拆成两个 | 不是 `BoundaryViolation`（写方注入） |
| 10 | 前后端分帧一致，只有字段规范化不同 | 不是 `BoundaryViolation` |

**判据**

- 每个来源至少由两名评审者独立标注。
- 独立保留每名评审者的原始标注，不合并、不覆盖。
- 评审者一致时，采用共同结论，再与 SD 判定比较，结果分为四类：一致、SD 过宽、SD 过窄、无法判断。
- 评审者不一致时，记录争议，该来源与情形记为 U，不与 SD 判定比较。
- 评审者之间的一致性单独用 Krippendorff's α 报告，不参与上面的结论。

**争议处理**

- 不采用多数表决：任何不一致都按上面的规则记为争议与 U。
- 引用原文无法决定时，可以记录「需作者澄清」，但不以此推迟结论。
- 所有不一致和 U 都写入报告，不删去。

**输出**

- 每个来源一张「S 与 L_X」的比较表，以及每个结论的证据等级。

本仓库只提供材料与规范，审阅本身是外部义务（O2-r）。整个过程不涉及任何真实环境中的复现。

## 9. DA79：O2.1–O2.4 重评

| 编号 | 陈述 | 证据等级 | 适用范围 | 未验证的假设 |
| --- | --- | --- | --- | --- |
| O2.1 | `Hidden` 与 `Overread` 都是 `BoundaryViolation` | 数学部分 M（`hidden_bv`；`overread_bv` 需 `WellAnchored`）；与 R1、K1–K3、A1、A5 的对应为 C | 任意载体 | 读法代表作者原意；R1 是否包含 `Overread` 为 U |
| O2.2 | `BoundaryViolation` ⇔ `Hidden` ∨ `Overread` ∨ `DupRead` | M（`bv_iff_readings`） | `WellAnchored`；排中律作为前提 | 无（纯数学） |
| O2.3 | 从 S 到各来源 L 的包含 | 已降为开放的解释性命题（第 3 节），I/U | 分来源 | 每个来源的附加条件是否完备 |
| O2.4 | 对于违反既定内容保持策略的字段差异，边界完整性本身不足以保证请求内容完整性 | 部分成立：存在性由 M 给出（`corruption_strict`；另有 `boundary_not_integrity`）；与 CWE-444 的对应为 C/I | 请求方向；只针对违反策略的差异 | 哪些字段差异违反策略由内容策略决定，与 O11 关联；同边界的差异不都违反 `RequestIntegrity` |

## 10. DA80：阶段总结

### 可以公开主张的结论

1. 请求走私的核心结构现象，可以用请求来源、边界归属和身份唯一性进行协议无关的形式化。SD v1.0 为这些原则提供了统一的数学表示（DA01–DA60，[定理]）。
2. SD v1.0 刻画的是**现象层**，不刻画机制、弱点或后果（第 2 节，[判断]）。
3. `BoundaryViolation` 恰好分解为 `Hidden`、`Overread`、`DupRead` 三个穷尽、可单独出现、但不互斥的片段（第 4 节，M）。
4. 其中 ¬`HopSI`（`Hidden` ∨ `Overread`）与 RFC 9112 §11.2、PortSwigger 2019/2022/2025、T-Reqs、Gudifu 的定义有条件对应（C）。
5. ¬`Exclusive`（`DupRead`）是 SD 主动引入的身份唯一性扩展，有多条独立原则的内部支持，但没有外部文献支持（第 6 节）。
6. CWE-444 的范围比边界更宽；对于违反既定内容保持策略的字段差异，边界完整性本身不足以保证请求内容完整性（第 7 节；存在性 M，对应 C/I，策略范围见 O11）。

### 不能主张的结论

- SD v1.0 彻底形式化了所有现实中的请求走私。
- SD 的判定集合与任何一个外部定义完全相等。
- 文献排除了 `DupRead`，或者文献认可了 `DupRead`。
- 三种读法代表了文献作者的原意（需要第 8 节的外部审阅）。
- 任何关于真实实现的结论（本阶段没有任何实现测试）。

### 四类陈述

| 类别 | 内容 |
| --- | --- |
| 定理 | `bv_iff_readings`、`core_readings`、`ext_readings`、`hidden_overread_at`、`unowned_cases`、`readings_overlap`，以及 v1 中的各条 |
| 模型假设 | 读法建立在载体记录（起点加足迹）上；`Overread` 与 `core_readings` 需要 `WellAnchored` |
| 规范选择 | 保留 `Exclusive`，作为身份唯一性扩展；SD 处在现象层 |
| 外部义务 | O2-r：按第 8 节的规范做专家审阅（可能永久保留为外部义务）；O2.3 的各分来源命题；O2-c：采用 CWE 定义时的内容语义（与 O11 相关） |

### DA 分支的状态

**[判断]** 建议在 DA80 后暂时闭合 DA 分支，不再增加替代定义和内部等价证明。剩余义务分别登记：

| 义务 | 归属 |
| --- | --- |
| O2-r 专家审阅 | 外部 |
| O-e H2 实际来源 | 暂缓 |
| O-d 可达历史在 `mhist` 中的像 | 暂缓 |
| O-a′ H1 可表示历史的反向可达性 | ES 分支（已于 ES v9 分层解决，见下方阶段闭合表） |

### 阶段闭合（2026-12-19）

DA01–DA80 阶段闭合，DA 分支进入维护状态，不再开启 DA81。DA 分支阶段闭合与 O2 全部闭合是两个不同的判断。剩余义务：

| 编号 | 状态 |
| --- | --- |
| O2.1 | 有条件成立，C 级 |
| O2.2 | 已证明，闭合 |
| O2.3 | 开放，按来源保留 |
| O2.4 | 部分成立，与 O11 关联 |
| O2-r | 开放，外部审阅 |
| O-a′ | 主问题分层解决（ES v9）：H_RFC ⊊ HContract = ExactRep ⊊ H1Rep（`ESReachWitness.rfc_exactrep`、`ESReachWitness.rfc_strict`、`ESReach.contract_layer`、`ESReachWitness.exact_strict`）。HContract 对满足合同的实例取存在量化；对单个固定的合同实例 I，一般只有 H_I ⊆ ExactRep（`ESReach.exec_exactrep`）。余项留在 ES：RFC 参考模型可达集合的精确刻画、无合同实例并集的完整刻画、“不写空请求”前提与 `AccAll` 的最弱形式 |
| O-d | 开放，延后 |
| O-e | 开放，延后 |

以后只有三种情况会重新开启 DA：出现新的定义争议，收到外部审阅反馈，或其他分支发现某条基本假设不成立。
