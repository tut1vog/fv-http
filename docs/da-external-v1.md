# 外部概念充分性：第七阶段（DA61–DA70）

前六个阶段研究的是 SD v1.0 与独立数学表示之间的关系，属于内部充分性。这一阶段回到 DA 分支最初的问题：SD v1.0 定义的请求走私（记为 S），与独立文献使用的请求走私概念（记为 L），是什么逻辑关系。

本阶段遵守以下约束：

- 只审计公开定义、概念关系和已有理论结果，不做任何实现测试。
- 独立分类不使用 `Owns`、`Exclusive`、`BoundaryViolation` 等 SD 定义，也不把 `kettle-mapping.md` 的覆盖结论当作标注依据。
- 不强行构造统一的外部定义，按来源分别比较：L_RFC、L_CWE、L_CAPEC、L_Kettle、L_Academic。
- 无法确定的格子一律标 **Unknown**。

| 文件 | 内容 |
| --- | --- |
| `theories/DAExternal.v` | DA66–DA67 的形式部分：用 SD 载体记录（不用 SD 谓词）陈述三种文献读法 `Hidden`、`Overread`、`DupRead`，并证明它们与 `BoundaryViolation` 的关系 |

每条陈述标一个类别：

- **[文献]**：来源原文所说，给出出处；
- **[解释]**：对自然语言定义的读法，属于规范解释；
- **[定理]**：Rocq 已证；
- **[判断]**：研究者判断，未经机器检查。

## 1. DA61：SD175 O2 与现有映射的审计

O2 的原文是：「定义 ↔ 现实走私类别：定义覆盖现实中被称为走私的现象。」它的状态是外部义务，未完成（见 `smuggling-core-v1.md` 第 5 节）。

| 已有材料 | 它证明了什么 | 它不能证明什么 | 证据性质 |
| --- | --- | --- | --- |
| `kettle-mapping.md` | 对 Kettle 2019–2025 的十类攻击，在模型中找到对应的决策点、偏差、定理或见证 | ① 攻击类别取自单一来源；② 映射由本项目完成，没有独立标注；③ 只比较 H1 分帧（K3、`stream`），没有比较 SD 谓词本身；④ 完全不涉及 S ⊆ L | **覆盖证据**：说明模型表达能力足够，不是概念充分性 |
| `h1_msg_boundary`（O1） | 良构 H1 跳上 `MsgViolation` ⇔ `BoundaryViolation` | K3 本身是否就是文献中的走私 | **[定理]**，属于内部一致性 |
| DA01–DA60 | 替代定义、事件表示、H1/H2/H3 载体的充分性 | 外部概念 | **[定理]**，属于内部充分性 |

结论 **[判断]**：O2 目前没有任何外部充分性证据。已有材料只是覆盖证据加内部定理。本阶段从零开始建立外部证据。

## 2. DA62：独立文献来源清单

所有条目在 2026-12-19 查阅。正文只引用短句；能取到原文的地方，引号内是原文，其余是转述，均已标明。

| 编号 | 来源 | 版本、日期 | 位置 | 原文要点 |
| --- | --- | --- | --- | --- |
| R1 | RFC 9112（HTTP/1.1，STD 99） | 2022-06 | §11.2 Request Smuggling | 原文：「Request smuggling is a technique that exploits differences in protocol parsing among various recipients」。后半句转述：把额外请求藏在一个看似无害的请求里 |
| R1′ | 同上 | 同上 | §6.3 第 3 项 | 同时出现 Transfer-Encoding 与 Content-Length 的报文「might indicate an attempt to perform request smuggling」，应作为错误处理 |
| R1″ | 同上 | 同上 | §11.1 Response Splitting | 转述：在回显的头部中注入 CRLF，使一个响应看起来像两个。RFC 把它与 §11.2 分开列出 |
| C1 | CWE-444，Inconsistent Interpretation of HTTP Requests | 内容历史的最近一条是 CWE 5.0（2026-10-28）；页面标题带「(5.1)」 | Description、Alternate Terms、Relationships | 「The product acts as an intermediary HTTP agent (such as a proxy or firewall) in the data flow」，但对畸形报文的解释与端点不一致。别名：HTTP Request Smuggling、HTTP Response Smuggling、HTTP Smuggling。父项：CWE-436 Interpretation Conflict |
| C2 | CAPEC-33，HTTP Request Smuggling | 页面标 Version 3.9；内容历史最近一条为 3.8（2022-09-29） | Description、Prerequisites | 「An adversary abuses the flexibility and discrepancies in the parsing and interpretation of HTTP Request messages」。前提：存在中间代理，两方解析不同，使用 HTTP/1.1 的 keep-alive、流水线或 chunked |
| W1 | Linhart、Klein、Heled、Orrin，*HTTP Request Smuggling*（Watchfire 白皮书） | 2005-06；公告见 Bugtraq，Ory Segal，2005-06-06 | 摘要（取自公告，白皮书全文未取到） | 「taking advantage of the discrepancies in parsing when one or more HTTP devices/entities」位于数据流中；目的是让「the two attacked entities to see two different sets of requests」 |
| K1 | J. Kettle，*HTTP Desync Attacks: Request Smuggling Reborn*，PortSwigger | 2019-08-07 | Core concepts | 「it's crucial that the back-end agrees with the front-end about where each message ends」；被走私的部分称为「prefix」，会加在下一个用户请求的开头 |
| K2 | J. Kettle，*Browser-Powered Desync Attacks* | 2022-08-10 | client-side desync 一节 | 转述：desync 也可以发生在浏览器与单台服务器之间（client-side desync），不需要前后端架构 |
| K3 | J. Kettle，*HTTP/1.1 must die: the desync endgame* | 2025-08-06（2025-10-17 更新） | 引言、「lies」列表 | 「the boundaries between individual HTTP requests are very weak」。作者把「An HTTP/1.1 desync can only be caused by a parser discrepancy」列为错误说法；并区分解析差异（发现）与可利用的 desync |
| A1 | Jabiyev、Sprecher、Onarlioglu、Kirda，*T-Reqs: HTTP Request Smuggling with Differential Fuzzing*，ACM CCS 2021 | 2021-11，pp. 1805–1820 | 只取到题录，摘要与正文未取到 | 定义要素记为 **Unknown** |
| A2 | Jabiyev 等，*FRAMESHIFTER: Security Implications of HTTP/2-to-HTTP/1 Conversion Anomalies*，USENIX Security 2022 | 2022-08，pp. 1061–1075 | 摘要 | 协议转换异常导致的攻击包括 request blackholing、拒绝服务、query-of-death 和请求走私；走私只是其中一种后果 |
| A3 | Kallus、Anantharaman、Locasto、Smith，*The HTTP Garden*，arXiv:2405.17737v1 | 2024-05-28 | §1、§2.5、§5.5 | 「HTTP request smuggling occurs when an HTTP transducer's interpretation of an incoming request stream differs substantially」；常见成因是消息体解析的差异。另外区分 meaningful 与 durable discrepancy，RFC 允许的差异不计入 |
| A4 | Topcuoglu、Onarlioglu、Sprecher、Kirda，*HTTP Request Synchronization Defeats Discrepancy Attacks*，arXiv:2510.09952v1 | 2025-10-11 | §2.3、§3、§4 | 转述：discrepancy attack 指多台服务器对同一请求处理不同所造成的危害，单台服务器自身的 bug 不算；走私属于其中的「request framing confusion」；防御的不变式是各跳的体长度与敏感字段（path、Host）相同 |
| A5 | *Gudifu: Guided Differential Fuzzing for HTTP Request Parsing Discrepancies*，ACM（Padua） | 页面未给出年份和作者 | 摘要 | 「minor HTTP parsing discrepancies between them can lead to various severe attacks」，并把缓存投毒与请求走私并列为两类攻击 |

二手资料只用来找原始出处，不作为依据。Wikipedia 页面引用的也是 W1、C1 和 PortSwigger 的教程。

## 3. DA63：定义要素

各要素的含义如下：

- E1：至少两个 HTTP 处理方；
- E2：两方对同一输入的解释不同；
- E3：差异落在报文边界或分帧上（而不是任意字段）；
- E4：两方看到的请求在个数或分组上不同；
- E5：连接被复用（keep-alive 或流水线）；
- E6：成因限于解析差异；
- E7：需要攻击者或造成危害；
- E8：覆盖的方向。

表中 ✓ 表示是，✗ 表示否，**U** 表示原文不足以判断（Unknown）。

| 来源 | E1 | E2 | E3 | E4 | E5 | E6 | E7 | E8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| R1 | ✓（various recipients） | ✓ | U（§6.3 指向分帧，§11.2 本身没有限定） | ✓（隐藏额外请求） | U | ✓（protocol parsing） | U（后半句原文未逐字核实） | 请求 |
| C1 | ✓（必有中间方） | ✓ | ✗（任何不一致的解释都算） | U | U | ✓（畸形报文的解释） | ✓（后果：绕过、隐藏活动） | 请求与响应 |
| C2 | ✓ | ✓ | U（通常是 CL/TE，也包括请求行参数） | ✓（未授权请求到达后端） | ✓（前提条件） | ✓ | ✓（攻击模式） | 请求 |
| W1 | ✓ | ✓ | U | ✓（two different sets of requests） | U | ✓ | ✓（attack technique） | 请求 |
| K1 | ✓（前后端） | ✓ | ✓（where each message ends） | ✓（prefix） | ✓（socket poisoned） | U | ✓ | 请求 |
| K2 | ✓（浏览器与服务器即可） | ✓ | ✓ | ✓ | ✓（浏览器复用连接） | U | ✓ | 请求 |
| K3 | ✓ | ✓ | ✓（boundaries） | ✓ | ✓ | **✗**（明确说不限于解析差异） | ✗（区分发现与利用） | 请求 |
| A1 | U | U | U | U | U | U | U | U |
| A2 | ✓ | ✓（转换异常） | U | U | U | ✓ | ✓ | 请求 |
| A3 | ✓（transducer 与后端） | ✓ | U（「substantially」没有定义） | U | ✓（request stream） | ✓ | ✗（区分可利用与不可利用） | 请求 |
| A4 | ✓（单服务器 bug 不算） | ✓ | ✓（framing confusion） | ✓（一个请求读成两个） | U | ✗（不要求某一方有 bug） | ✓（harmful outcome） | 请求 |
| A5 | ✓ | ✓ | U | U | U | ✓ | ✓ | 请求 |

**[判断]** 各来源的公共核心是 E1 ∧ E2，即至少两方对同一输入的解释不同。只有 K1、K2、K3、A4 明确把差异落在边界上（E3）；R1、W1、C2 用「额外请求」「不同的请求集合」表达（E4），没有说明是边界造成的。

## 4. DA64：独立分类标准

分类按来源描述的**对象层次**划分，不引用任何 SD 谓词：

| 层次 | 含义 | 来源 |
| --- | --- | --- |
| 弱点 | 产品中会导致问题的性质（解释不一致） | C1 |
| 攻击模式 | 攻击者、前提与后果 | C2、W1 |
| 现象 | 一条连接上发送方与接收方看到的请求结构不同 | R1（§11.2）、K1、K2、K3、A3 |
| 攻击族的一员 | 解析差异攻击中，与分帧有关的那一类 | A2、A4、A5 |
| 未知 | — | A1 |

在每个层次下，「是否算请求走私」的判据（**[解释]**，均为自然语言判据）：

- **L_RFC**：存在一个接收方看到了发送方没有作为请求发出的请求（隐藏的额外请求），原因是两方解析不同。
- **L_CWE**：作为中间方的产品对畸形报文的解释与端点不一致（不论在边界还是字段上）。
- **L_CAPEC**：攻击者利用解析差异，使未授权请求到达后端；前提是存在中间方，并且连接被复用。
- **L_Kettle**：前端与后端（或浏览器与服务器）对报文在哪里结束意见不一致，导致字节被归入别的请求。成因不限于解析差异（K3）。
- **L_Academic**：没有统一定义。A3 指请求流的解释有实质差异；A4 指多服务器间的分帧混淆；A2、A5 只把走私列为解析或转换差异的一种后果。

**[判断]** 这些集合并不一致。L_CWE 最宽（字段解释差异也算，还包括响应方向）；L_CAPEC 和 W1 是攻击层次，要求有攻击者；L_Kettle 和 A4 落在边界上，但 K3 不要求解析差异，A4 则要求至少两台服务器。这种分歧本身就是一项结论：**「请求走私」在文献中不是一个概念，而是一族概念。**

## 5. DA65：机制、现象与后果

| 层面 | 内容 | 出现在哪些来源 |
| --- | --- | --- |
| 机制（成因） | 解析差异（TE/CL 等）、协议转换异常、超时与 Expect 等非解析原因 | C1、C2、W1、A2、A3、A5；非解析原因见 K3 |
| 现象 | 同一连接上，请求的个数或分组在两方之间不同 | R1、W1、K1、K2、K3、A4 |
| 后果 | 绕过访问控制、缓存投毒、劫持他人请求、响应队列投毒 | C1、C2、K1、A2、A5 |

SD v1.0 的 `BoundaryViolation` 只在现象层定义：读方报文与写方报文的结构关系。它对机制不作要求（不要求解析差异），对后果也不作要求（不要求攻击者或危害）。**[判断]**

## 6. DA66：必要性，L ⊆ S？

问题是：一个来源认定为走私的情形，是否一定是 SD 的 `BoundaryViolation`？

形式部分（`DAExternal.v`）用载体记录陈述三种读法，不用 SD 谓词：

| 读法 | 含义 | 对应的文献 | 与 SD 的关系 |
| --- | --- | --- | --- |
| `Hidden` | 有一个读出的请求，起点不是任何发出请求的起点 | R1「隐藏额外请求」、W1「不同的请求集合」、K1 的 prefix | **[定理]** `hidden_bv`：一定是 `BoundaryViolation` |
| `Overread` | 读出的请求从某个发出请求的起点开始，但吞进了它以外的字节 | K1：吞掉下一个用户请求的那一侧 | **[定理]** `overread_bv`：发出的请求起点互不相同（`WellAnchored`）时，一定是 `BoundaryViolation`；`overread_needs_wa`：没有这个条件时不一定 |
| `DupRead` | 两个不同位置的读出请求具有相同起点（不要求这个起点对应任何发出请求；EV-FINAL 更正措辞） | 没有来源这样描述 | **[定理]** `dupread_bv`：一定是 `BoundaryViolation` |

各来源的结论：

| 来源 | L ⊆ S？ | 条件与例外 | 证据等级 |
| --- | --- | --- | --- |
| R1 | 是 | 条件是把「额外请求」读作 `Hidden`（**[解释]**），之后由 `hidden_bv` 给出 | C |
| W1 | 有条件 | 「不同的请求集合」如果只是同边界下内容不同，就不是 `BoundaryViolation`。这部分属于内容完整性，见 `SDConsolidate.corruption_strict` | C（边界读法）/ U（内容读法） |
| C1 | **否** | 只在字段上的解释差异（边界相同）属于 L_CWE，但不在 S 中，在 SD 中属于 `RequestIntegrity` 的内容部分（`corruption_strict`）。响应方向：SD 载体可以表示，但 v1.0 没有实例化 | C（反例由定理给出，归类由解释给出） |
| C2 | 有条件 | 「未授权请求到达后端」读作 `Hidden` 时成立；请求行参数的差异属于内容 | C / U |
| K1 | 是 | prefix 是 `Hidden`，吞掉的请求是 `Overread` | C |
| K2 | 是 | 写方是浏览器，读方是服务器，同样落在 `Hidden`（模型见 `Browser.csd_smuggles`） | C |
| K3 | 是 | 非解析成因（Expect、超时、早响应）造成的仍是边界不一致（模型见 `ExpectTiming`、`ConnState.pause_desync`）。SD 不要求成因，所以 K3 去掉「必须是解析差异」这一点，与 S 的方向一致 | C |
| A1 | U | 定义未取到 | U |
| A2 | 只对走私这一后果成立 | blackholing、拒绝服务等不是走私，也不在 S 中 | I |
| A3 | U | 「substantially」未定义；如果只指体长度差异，就落在 `Hidden` 或 `Overread` | U / C |
| A4 | 是 | framing confusion 读作 `Hidden` | C |
| A5 | U | 只有摘要 | U |

## 7. DA67：充分性，S ⊆ L？

问题是：每个 `BoundaryViolation` 是否都会被各来源认定为走私？

**[定理]** `bv_readings`：在排中律（作为前提，不是公理）下，每个 `BoundaryViolation` 都属于 `Hidden`、`Overread`、`DupRead` 之一。`hidden_only`、`overread_only`、`dupread_only` 说明三者都可以单独出现；在 `dupread_only` 中 `HopSI` 成立。三者不互斥，不是严格分区（DA74 修正，见 `da-external-v2.md`）。

于是 S 分成三块，逐块与各来源比较：

| S 的片段 | 是否属于各来源的 L | 说明 |
| --- | --- | --- |
| `Hidden`、`Overread`，并且至少两方、连接复用 | 属于 R1、K1、K2、K3、A4 **[解释]** | 这是文献的核心情形 |
| `DupRead`（即 `Exclusive` 子句） | **没有任何来源这样描述** **[判断]** | 这是 SD 的规范选择，超出所收集的文献。在良构 H1 读方上这一块为空（`SDConsolidate.h1_exclusive`），只会出现在多路复用载体上，例如同一个流被提交两次 |
| 单方情形：写方本身就是客户端，读方单方面读错 | 属于 K2（前提是浏览器复用连接）；被 C1、C2、A4 排除（它们要求中间方或多台服务器；A4 明确说单台服务器的 bug 不算）**[判断]** | SD 的一跳不区分写方是解析器还是原始发送方 |
| 无攻击者、无危害的违反 | 属于 K3、A3 的「差异」或「desync」层次；不属于 C2、W1 的攻击层次 **[判断]** | SD 不要求可利用性 |

结论：

- S ⊆ L_Kettle（取 K3 的 desync 层次）**[解释]**：成立，但 `DupRead` 片段例外。
- S ⊆ L_RFC **[解释]**：成立，但 `DupRead` 与单方情形例外（RFC 写的是「various recipients」）。
- S ⊄ L_CAPEC、S ⊄ L_A4：单方情形和无攻击者的违反都不在其中。
- S 与 L_CWE 互不包含：L_CWE 多出字段差异，S 多出 `DupRead`。

## 8. DA68：相邻概念的边界

| 概念 | 文献中的定位 | 与走私的关系（文献） | SD 中的对应 | 判断 |
| --- | --- | --- | --- | --- |
| 一般解析差异 | A3、A5、K3 | 超集：不是每个差异都能造成走私（A3 区分 meaningful 与 durable；K3 区分发现与利用） | 不对应任何单一谓词；只有影响边界的差异才进入 S | 一致 |
| 同边界下的字段差异（Host、V-H/H-V） | C1 算作走私；K3 把它当作探测 desync 的步骤 | 有分歧 | 内容完整性：`Preserve`、`CommitSemIntegrity`（`corruption_strict`）；H1 两跳中的情形见 `TwoHop.two_hop_no_hv` | SD 与 K3 一致，与 C1 不一致 |
| 响应拆分 | R1 §11.1，与 §11.2 分开列出 | 不同概念：写方注入 | 写方自己产生多余报文，读方并无不一致，所以不是 `BoundaryViolation` | 一致 |
| 响应走私、响应队列投毒 | C1 别名；K1 列为后果 | 同族 | SD 载体可以表示，v1.0 没有实例化；响应方向的定理见 `RSer.no_response_splitting_through_proxy` | 可表示，未实例化 |
| 缓存投毒、CPDoS | A3、A5 | 可以由走私造成，也可以不经走私发生 | 后果层，不在 S 中 | 一致 |
| H2 转换异常（blackholing、DoS） | A2 | 同一机制的其他后果 | 不在 S 中 | 一致 |
| 重试导致的重复提交 | 所收集的来源都没有提到 | — | ES58（PR #288）：`i_dup` 满足 SD 边界与 `BoundaryOK`，但违反 `LogicalAMO`；`i_bok_not_sd`、`i_sd_not_bok` 说明 `BoundaryOK` 与 SD 边界互不蕴含 | 一致：都不算走私。注意 `i_dup` 发生在不同尝试之间，不属于同一跳内的 `DupRead` |

## 9. DA69：外部充分性的证据等级

| 等级 | 含义 | 本阶段的例子 |
| --- | --- | --- |
| M 数学等价 | 两个形式谓词之间的定理 | 只用于内部：`h1_msg_boundary`、`bv_readings`（读法与 SD 之间） |
| C 条件对应 | 自然语言定义按明示的读法形式化后，与 SD 的关系有定理支持 | R1、K1、K2、K3、A4 的 L ⊆ S |
| I 人工解释 | 有论证，没有形式化 | A2 只对走私这一后果成立；第 7 节中单方情形与攻击层次的划分 |
| U 未知 | 原文不足，或没有取到原文 | A1；A3、A5、W1 的内容读法 |

外部充分性最高只能达到 C 级。读法本身（例如把「hide additional requests」读作 `Hidden`）是解释，不能由定理担保。

## 10. DA70：总结

### 对核心问题的回答

请求走私是协议解析现象，还是独立于协议的请求身份完整性违反？**[判断]**

- 在**现象层**定义的来源（R1 §11.2、K1、K2、K3、A4）支持后一种理解：它们描述的是两方对「请求在哪里开始、在哪里结束」看法不同。这正是 `Hidden` 与 `Overread`，与成因无关。K3 明确说成因不限于解析差异，这一点最直接地支持协议无关的读法。
- 在**弱点层或机制层**定义的来源（C1、C2、W1、A3、A5）把走私放在「解析或解释差异」之下。C1 的范围还包括同边界下的字段差异，这超出了身份或边界。
- 所以答案取决于选用哪一族定义：按现象层，SD 的身份完整性读法有条件对应（C 级）的支持；按 C1，走私是比边界更宽的解释不一致，SD 需要 `RequestIntegrity` 的内容部分才能覆盖。

### O2 的可验证陈述

把 O2 拆成可以逐条检查的陈述：

| 编号 | 陈述 | 状态 |
| --- | --- | --- |
| O2.1 | 在 `Hidden`、`Overread` 读法下，R1、K1–K3、A4 认定的走私都是 `BoundaryViolation` | C 级：`hidden_bv`、`overread_bv` |
| O2.2 | 每个 `BoundaryViolation` 都属于 `Hidden`、`Overread`、`DupRead` 之一 | 定理：`bv_readings` |
| O2.3 | 除 `DupRead` 片段外，在至少两方、连接复用的条件下，S 属于 L_RFC 与 L_Kettle | 已收窄为开放的解释性命题，见 `da-external-v2.md` 第 3 节 |
| O2.4 | 对于违反既定内容保持策略的字段差异，边界完整性本身不足以保证请求内容完整性（v2 第 9 节收窄；同边界的差异不都违反 `RequestIntegrity`，取决于内容策略，见 O11） | 存在性由定理给出（`corruption_strict`），其余为解释 |

### 四类陈述

| 类别 | 内容 |
| --- | --- |
| 定理 | `hidden_bv`、`overread_bv`、`overread_needs_wa`、`dupread_bv`、`bv_readings`，以及三个独立片段的见证 |
| 模型假设 | 读法建立在 SD 的载体记录上（起点加足迹）；`Overread` 需要 `WellAnchored` |
| 规范选择 | SD 把 `DupRead`（`Exclusive`）算作走私，这一点超出所有来源；SD 不要求中间方、攻击者或解析差异 |
| 外部义务 | 读法本身需要外部认可，见下 |

### 剩余义务

- **O2-r（读法认可）**：`Hidden` 与 `Overread` 作为 R1、K1–K3 的读法，需要领域专家独立审阅。这一点无法由定理闭合。
- **O2-x（Exclusive 子句）**：需要决定是保留 `DupRead` 作为规范选择并单独说明，还是在报告中把 `ChainSmuggling` 区分为「文献核心」（¬`HopSI`）与「扩展」（¬`Exclusive`）两部分。冻结接口不变，这只是文档层面的选择。
- **O2-c（CWE 范围）**：如果采用 L_CWE，就要把 S 与 `RequestIntegrity` 合起来比较，而不是只用 S。
- **O2-u（未取到的原文）**：A1 的正文、W1 白皮书全文、A5 的作者与年份。
- O-e 与 O-d 维持上一阶段的状态；O-a′ 按建议交给 ES 分支（之后已在 ES v9 分层解决，见 [`da-external-v2.md`](da-external-v2.md) 第 10 节）。
