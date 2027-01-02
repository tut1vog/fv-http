# fv-http 的研究目标

## 研究范围

fv-http 研究两类请求走私成因。

- **协议设计与规范限定不足。** 即使各组件都遵守规范，协议设计、语义歧义或规范留给实现的选择是否仍会影响组合后的安全性质？
- **实现偏差。** 组件对 HTTP 规则的误解、不完整实现或兼容性处理如何影响这些性质？

**区分协议交互与程序缺陷。** 正常并发、流式处理和事件先后顺序只要影响 HTTP 行为，就属于研究范围。若某个现象只有在内存破坏、数据竞争或其他程序级未定义行为发生时才会出现，原则上将其排除。判断依据是现象成立所需的条件，单凭实现使用多线程或问题出现在 C 代码中无法决定归属。

每项研究的执行范围由[统一基线](#baselines)给出，所需的程序正确性假设单独写明。这些假设不能预先要求实现完全遵守 HTTP 规范，否则会排除要研究的实现偏差。具体定理的适用域可以更窄，须单独说明，不改变目标。

## 统一目标与总裁决

**本节是目标、执行范围与总裁决的唯一登记处。** SK、DELTA、FS 对同一部署使用同一条基线，也就是同一个执行集合。研究问题决定要证明什么性质，部署事实决定哪些执行必须考虑。其他文档只引用这里的编号，不另写目标范围。各阶段报告中的“执行域”是该报告定理量化的范围，不是目标。

查一个问题时，先在[总裁决](#verdicts)找到它的行，再按编号查[基线](#baselines)、[判据](#criteria)、[义务](#obligations)与[限定域证据](#evidence)。

首版按 `main` 的提交 `010a8b0f32d2c25ece67ff841878dc34c756e57e` 核对。

<a id="target-rules"></a>
### 目标怎样确定

1. **执行集合。** 基线允许的全部可达 HTTP 联合执行，以及每一个有限前缀。外部可以提供任意字节。凡是可达的，都在目标内：两个消息方向，任意数量的客户端、连接与请求，连接复用与并发，重试，拒绝，超时，中止，部分交付，协议切换，以及它们之间的交互。
2. **排除要有独立依据。** 只有配置、构建或实现事实能说明某种行为不可达，才可以排除，见[排除的行为](#exclusions)。模型没有表达、证明没有覆盖，都不是依据。
3. **没有确定的事实按未排除处理**，并登记为缺口，不选有利的解释。
4. **同一次执行。** 各模块可以保留自己的类型和投影。几份证据要合成一条全称结论，须证明它们说的是同一次执行，并保留身份、顺序、边界、来源与实际使用。没有这种对应时，写成待证。
5. **变更。** 部署、规范解释或研究问题有实质变化时才修订基线，编号末尾的修订号加一，在[修订记录](#revisions)写明差异、依据与旧证据能否迁移。不能因为证明困难删去可达执行。

<a id="baselines"></a>
### 基线

#### 部署基线

| 基线 | 代理 | 源站 |
| --- | --- | --- |
| `BL-NGX-NGX/1` | nginx 1.31.10，代理角色 | nginx 1.31.10，**最小源站角色**：`location /` 只有 `return 200`，见 [DELTA01](delta-i.md#delta01) |
| `BL-HAP-NGX/1` | HAProxy 3.5.0 | nginx 1.31.10，**自带的 `conf/nginx.conf`**，提供 `html/` 下的静态文件，见 [IV1016](iv-xiv-a.md#iv1016) |
| `BL-NGX-NODE/1` | nginx 1.31.10，代理角色 | Node.js 26.15.1 |
| `BL-NGX-TOM/1` | nginx 1.31.10，代理角色 | Tomcat 11.0.30 |
| `BL-HAP-NODE/1` | HAProxy 3.5.0 | Node.js 26.15.1 |
| `BL-HAP-TOM/1` | HAProxy 3.5.0 | Tomcat 11.0.30 |

两个 nginx 源站的配置不同，结论不能直接互换。每个角色在所有基线中的事实相同：

| 角色 | 版本与构建 | 建立拓扑必需的配置 | 会影响结论的软件默认值 |
| --- | --- | --- | --- |
| nginx 代理 | `release-1.31.10`（`6c42faed5ed3b296074dfe59dea3d9312118702f`），默认模块，不含第三方模块 | [DELTA01](delta-i.md#delta01) 的代理配置：一个 `upstream`，其中一个服务器，`proxy_pass http://u` | 上游用 HTTP/1.1；请求正文收完再转发；上游连接缓存打开，[不同客户端可以先后使用同一条连接](delta-iii-a.md)；连接出错或超时会重试 |
| nginx 源站 | 同上 | 上表所列，两条基线不同 | 连接保持；响应后滞留关闭；对请求的各种拒绝 |
| HAProxy 代理 | 3.5.0（`cf7df90c5e5f6e0629cfe1626be938c5739a8385`），`make TARGET=linux-glibc` | [IV1016](iv-xiv-a.md#iv1016) 第二层：`mode http`，明文 `frontend`，一个 `backend`，一个 `server`，三个 `timeout` | 明文端口接受 HTTP/2；`http-reuse safe`，[不同客户端可以先后使用同一条连接](iv-xiv-a.md#iv1021)；只在连接没有建立时重试；`abortonclose` 打开；首请求空闲超时写 408 |
| Node.js 源站 | 26.15.1，自带的 `http` 服务器 | 监听一个明文端口 | 没有 `clientError` 监听器时出错写 4xx；`requestTimeout` 300 秒；连接上第一个头部迟到时写 408，见 [DELTA-IV-B1](delta-iv-b1.md#node) |
| Tomcat 源站 | 11.0.30（标签 `11.0.30`，`c12a83c2`），HTTP/1.1 连接器 | 监听一个明文端口 | 响应结束后至多读掉约 2 MiB 剩余正文；最终响应之后出错只关闭，见 [DELTA-IV-D](delta-iv-d.md) |

没有列出的选项取软件默认值，不加额外策略。例如让 Node.js 的 `clientError` 只关闭连接、或让代理在有正文的请求之后不复用连接，都是额外策略。它们对应的条件定理保留，但不改变这些基线的裁决。常见的额外配置是[后续独立扩展](roadmap.md#stages)的研究目标，届时另行登记基线。

所有部署基线共用下面的外部契约：

| 项目 | 内容 |
| --- | --- |
| 环境 | Linux、TCP。连接可以在任何时刻变慢、停顿或中断。程序的重载、退出与内存分配失败在默认配置下可以发生，**都在目标内**。nginx 一侧已在当前函数模型内覆盖（[DELTA-D2-C2-B](delta-d2-c2-b.md)），HAProxy 一侧没有，这是未完成的义务（COV-44），不是环境假设 |
| 发送能力 | 任意多个客户端。每个客户端可以在任何时刻写任意字节、停止或断开，不必遵守 HTTP。这里只说发送，不说明客户端怎样读取。源站应用可以在请求读完之前响应，也可以不读完正文 |
| 受保护接收方 | 代理、源站，以及按 RFC 9112 或 RFC 9113 读取响应的每个客户端。请求发送是否合法与响应接收是否正确是两个独立的问题，发送非法请求不使客户端失去保护 |
| 客户端的实际使用 | 客户端把哪些响应字节用于哪个请求，由它按规则接收的过程决定。凡涉及客户端实际使用的结论，包括 `ATTR-2.1`、`XATTR-2.1` 与 `SD-2.1` 的客户端部分，**都须有接收端的证据**。代理的登记只说明代理取了什么、交付了什么，不能单独推出客户端用了什么 |
| 任意字节的客户端写了哪些消息 | 沿用 [IV-XIV-A 的做法丙](iv-xiv-a.md#ghost)与它的[裁决](iv-xiv-a.md#iv1025)：客户端到代理的**请求方向**，只对写出合法消息的客户端判断双方边界是否一致；其余各项对任意客户端判断，客户端的请求以代理取用的那一段字节来指称 |
| 应用契约 | 源站应用只使用软件公开的接口，此外不作限制。具体边界还没有裁定，登记为 SK-Q1-O3 |

#### 协议基线

| 基线 | 规范与拓扑 | 对双方的要求 |
| --- | --- | --- |
| `BL-H1/1` | RFC 9110、RFC 9112；客户端与服务器直连 | MUST 与 SHOULD 两级分别裁决。规范解释的正式分类见 [FS-I-A](fs-i-a.md#rulings)，空闲 408 的历史判定见[多解释判定](hs-domain-iii-a-v1.md)。限定域结论见[限定域证据](#evidence)，协议本身的无失步保证由 [SK-Q7](#q7) 研究 |
| `BL-H2/1` | RFC 9110、RFC 9113；客户端与服务器直连，一条连接 | 双方合规，MUST 与 SHOULD 两级分别裁决 |
| `BL-H3/1` | RFC 9110、RFC 9114，传输层 RFC 9000；客户端与服务器直连，一条连接 | 同上 |
| `BL-H2-ANY/1` | 同 `BL-H2/1` | 不要求合规。两端内部为哪个请求产生、把内容用于哪个请求，都不受限制 |
| `BL-H3-ANY/1` | 同 `BL-H3/1` | 同上 |

- 执行域的定义与缺口见 [HS 执行域审计](hs-domain-audit-v1.md)。推送、`CONNECT` 等尚未表达的标准行为仍在目标内。RFC 8441 的扩展 `CONNECT` 是独立的扩展规范，没有计入 FINAL-B 的限定域验收，由 SK-Q7-E5 承接（2027-01-01，[裁决](sk-q7-t48.md#uncovered)）。
- 两条 `ANY` 基线只用于“观察是否足以判定”：观察者要判断的正是双方有没有做对，不能预先假定。

<a id="exclusions"></a>
#### 排除的行为

| 行为 | 适用基线 | 独立依据 |
| --- | --- | --- |
| TLS、HTTP/3 | 全部部署基线 | 没有配置；HAProxy 与 nginx 的指定构建也不含（[COV-33](iv-xiv-a.md)） |
| 代理到源站使用 HTTP/2 | 全部部署基线 | 两个代理都须另行配置（[COV-34](iv-xiv-a.md)、[DELTA01](delta-i.md#delta01)） |
| 客户端到代理使用 HTTP/2 | nginx 作代理的基线 | 指定的构建不含该模块（[L14](delta-iii-a.md)）。**HAProxy 作代理时可达，不排除** |
| 缓存、压缩与改写规则 | 代理一侧 | 都须额外配置（[COV-36](iv-xiv-a.md)） |

HAProxy 转发 `CONNECT` 与 `Upgrade` 在默认配置下可达，不排除。源码阅读认为自带配置的 nginx 不会产生分块响应（[IV-O466](iv-xiv-d2c2.md#default)，未证明），所以也不列为排除。程序的重载、退出与内存分配失败同样不排除，见 COV-44。

<a id="criteria"></a>
### 判据与完整命题

记 $\mathrm{Exec}(B)$ 为基线 $B$ 的执行集合，包括每个有限前缀。

| 判据 | 完整命题 |
| --- | --- |
| `SD-2.1` | 对每个 $e\in\mathrm{Exec}(B)$，按 [SD 2.1](sd2-1-release.md)（`fd589bed5df0d08573284850f535944fbbb47ea3`）从 $e$ 的实际生成、取材与使用中读出事实，没有失步。登记须覆盖实际取材（`TRLinkReal.Registers`） |
| `SD-2.2` | 对每个 $e\in\mathrm{Exec}(B)$，按 [SD 2.2](sd2-2.md)（历史冻结）从 $e$ 的生成、取材与使用中读出事实，没有失步。三种状态、引用入口与迁移规则见[下文](#sd22) |
| `SD-2.3` | 对每个 $e\in\mathrm{Exec}(B)$，按[正式版本 SD 2.3](sd2-3.md) 从 $e$ 的生成、取材与使用中读出事实，没有失步。正式的安全结论另需证据条件，见[下文](#sd23) |
| `ATTR-2.1` | 对每个 $e\in\mathrm{Exec}(B)$，客户端 $k$ 用于自己第 $i$ 个请求的每个响应字节，都是为 $(k,i)$ 产生的：由代理为 $(k,i)$ 自行产生，或由源站为代理替 $(k,i)$ 发出的请求产生。直连时去掉代理。它是 SD 2.1 中事务归属的部分，不包括消息边界 |
| `XATTR-2.1` | `ATTR-2.1` 中跨客户端的部分：客户端 $k$ 使用的响应字节，没有一个是为另一个客户端的请求产生的 |
| `END-2.1` | 对每个 $e\in\mathrm{Exec}(B)$ 的每条上游连接，代理写出的请求与源站读到的请求边界一致。它是 SD 2.1 中请求方向消息边界的部分 |
| `OBS-2.1` | $\mathrm{Exec}(B)$ 中任意两次执行，若[形式化连接投影](hs-vi-d-sum-v1.md)相同，并且客户端把哪个响应字节用于哪个请求也相同，则完整 SD 2.1 的裁决相同。它问的是能否判定完整 SD，不是能否判定归属；后者的结论另行引用，见[下文](#q6) |

在同一基线上，`SD-2.1` 成立则 `ATTR-2.1` 与 `END-2.1` 成立，`ATTR-2.1` 成立则 `XATTR-2.1` 成立。反过来，任何一个部分为 NO，`SD-2.1` 就是 NO。部分成立不能推出整体成立；整体为 NO，也不能推出某个部分为 NO。

<a id="sd22"></a>
#### 判据 `SD-2.2`

**一次执行有三种状态。** 它们只说明这一次执行，不是对问题的裁决。

| 状态 | 含义 | 是否违反 `SD-2.2` |
| --- | --- | --- |
| `Viol` | 已经发生失步 | 是 |
| `Pending` | 没有失步，但有响应的边界还未确定 | 否 |
| `Safe` | 没有失步，也没有未定的边界 | 否 |

`SD-2.2` 排除的只有 `Viol`。合法通信进行到一半时可以是 `Pending`，这不是否定证据。需要“没有未定边界”的结论另行陈述。

从完整执行推到它的前缀，须引用执行域与前提都相符的失步保持定理：在该定理的执行域及前提成立时，可以从完整执行没有失步推出它的有限前缀没有失步。各定理的适用范围不同：

| 执行 | 保持定理 | 前提 |
| --- | --- | --- |
| 直连，HTTP/1.1 | `FSCandSide.stays22` | 完整执行是 `RRun` |
| 直连，HTTP/2 | `SKH2Duty.viol_stays`；此外 `TRLinks.lawful2` 中的 `TRLink.g_desync_stays` 一项也陈述了它 | `SKH2Duty.viol_stays`：完整执行满足 `FSH2Use.Conf21`。`g_desync_stays`：完整执行在 `TRLinks.engine2` 的执行域内，并且满足该接口的 `g_good` |
| 直连，HTTP/3 | `FSH3Side.stays3o` | 完整执行是 `WRun`，并且它的连接满足 `Good3` |
| 一个代理，九种组合 | `FSFinalNine.final_stays` | 完整执行是联合执行 `JRun`，并且满足 `Goods`。不能用于直连 |

SK-Q7 的各版本分别核对适用的保持定理，或者直接对每个前缀证明。

| 对象 | 失步的引用入口 |
| --- | --- |
| 直连，HTTP/1.1 | `FSCandSide.Desync22`，三种状态为 `FSCandState.Viol`、`FSCandState.Pending`、`FSCandState.Safe`；与正式读出 `FSFinalNine.sideF_of` 一致（`FSThree22.h1_side`） |
| 直连，HTTP/2 | `FSFinalNine.sideF_of` 取 `Http2`（`FSThree22.h2_side`） |
| 直连，HTTP/3 | `FSFinalNine.sideF_of` 取 `Http3`（`FSThree22.h3_side`） |
| 一个代理，九种组合 | `FSFinalNine.Final_viol`、`FSFinalNine.Final_pending`、`FSFinalNine.Final_safe` |

**与 SD 2.1 的关系。** 已有各行保持原判据与历史证据，不改写成 `SD-2.2`。引用旧证据按 [SD 2.2 的迁移条件](sd2-2.md)逐条证明：直连时，SD 2.1 没有失步则 SD 2.2 没有失步；SD 2.1 的失步不能直接移过来；经过代理并且客户端一侧是 HTTP/3 时，没有失步也不能直接继承。

<a id="sd23"></a>
#### 判据 `SD-2.3`

SD 2.3 自 2027-01-02 起是当前正式版本，**新的协议安全结论与正式安全评价以它为判据**。三种状态的含义与 `SD-2.2` 相同，排除的仍然只有 `Viol`。已有各行保持原判据与历史证据，由各问题的负责支线逐条迁移，条件见[历史兼容范围](sd2-3.md)。

| 对象 | 失步 | 正式安全结论 | 失步保持定理与前提 |
| --- | --- | --- | --- |
| 直连，三个版本 | `FS23Nine.Viol23_of` | `FS23Trust.Trusted_of` | `FS23Nine.direct_stays`：登记执行，并满足该版本的 `g_good`（HTTP/3 为 `Good3`） |
| 一个代理，九种组合 | `FS23Nine.Sd23_viol` | `FS23Nine.Sd23_safe`，要求没有推送 | `FS23Nine.sd23_stays`：联合执行 `JRun`，并满足 `Goods` |

没有失步与证据足以支持安全结论是两件事。有推送时，正式结论还要求承诺已经存在、字段已经登记而且一致。`Trusted_of` 与 `Sd23_safe` 都不能直接说成真实软件安全。

**未完成响应与缓存复用的引用规则**（用户评审，2027-01-02，[SK-Q7-E3-C3](sk-q7-e3-c3.md#cite)）。在 HTTP/1.1 中，仅凭 SD 2.3 的无失步结论，不能宣称未完成响应的部分内容必然具有正确的事务归属。

| 场景 | 可引用的保证 |
| --- | --- |
| HTTP/1.1 完整响应 | 既有正式判据及对应条件 |
| HTTP/1.1 未完成响应 | `SKTurn.turned_server`、`SKTurn.ends_sound`，或适用的 `TRPart1.part_side` 登记 |
| HTTP/2、HTTP/3 部分响应 | `Trusted_of` 与对应的实际取用登记（`SKCutLink.Took_`） |
| 缓存合并内容正确 | `SKHistLink.all_at_once` 及其源站、验证器与历史条件 |

四项不能合并成一句“SD 2.3 已保证缓存复用正确”。

<a id="verdict-rules"></a>
### 裁决规则

| 裁决 | 要求 |
| --- | --- |
| YES | 目标非空；每个目标执行及其有限前缀都有对应；判定所需的事实得以保留；整体命题已证。分情况证明时，各情况之间可达的交互也要覆盖 |
| NO | `SD-2.1`、`SD-2.2`、`ATTR-2.1`、`XATTR-2.1`、`END-2.1`：有一条符合基线、在目标中可达、并且违反命题的执行。`OBS-2.1`：有**两条**都符合基线、都在目标中可达的执行，观察相同而裁决不同；单独一条失步的执行不够。两种情况都不需要等待其他情形覆盖完，只存在于更宽抽象中的行为也都不能决定目标的结论 |
| OPEN | 其余情况。写明缺哪项证据、它为何影响裁决、由谁承接。没有完成证明不等于否定 |

- **裁决建立在差分语义上。** 允许以明列的可信差分语义判断组合命题，机制假设须独立于待证性质。已知的行为遗漏不能以“模型可信”为由忽略。源码严格对应默认是 P2，所以下表的裁决不是对 C、JavaScript 或 Java 程序的证明。
- **不能单独得出 YES 的证据：** 一条成功的执行；旧模型到新模型的单向嵌入；带有未从基线推出的前提的定理；几条分别成立的存在性结论。
- **条件保证另行登记。** 覆盖整个目标域、条件有独立依据的定理，写在证据栏与该问题的说明中，可以与 NO 或 OPEN 同时存在，本身不构成 YES。
- **分开登记。** 任务是否完成、是否暂停、数学质量（A、B、C）与知识价值（K1、K2、K3）都不是总裁决。

<a id="verdicts"></a>
### 总裁决

一行是一个“问题 × 基线 × 判据”。完整命题由判据栏代入基线得到。“首要义务”是最能改变这一行裁决的一项，内容与其他相关义务见[义务](#obligations)。

| 问题 | 基线 | 判据 | 裁决 | 证据及其适用前提 | 首要义务 | 承接 |
| --- | --- | --- | --- | --- | --- | --- |
| SK-Q1 | `BL-NGX-NODE/1` | `ATTR-2.1` | OPEN | [DELTA-IV-Q1](delta-iv-q1.md)：机制模型、一条上游连接上，归属全部正确当且仅当没有请求在响应结束后超时（`NodeNgx.node_sized`）。模型允许超时，但没有证明它在 nginx 之后可达，所以这条错误执行目前不能判 NO | DELTA-O53 | DELTA |
| SK-Q1 | `BL-NGX-TOM/1` | `ATTR-2.1` | OPEN | [DELTA-IV-D](delta-iv-d.md)：机制模型、一条上游连接、非异步 servlet 时归属正确（`TomcatSource.tomcat_right`），以代理守序和双方边界一致为前提 | DELTA-O48 | DELTA |
| SK-Q1 | `BL-HAP-NODE/1` | `ATTR-2.1` | OPEN | [DELTA-IV-Q1](delta-iv-q1.md)：条件同 nginx 一行，另以 llhttp 接受每个请求的完整文本为前提（`NodeNgx.node_whole`）。HAProxy 首请求空闲时的 408 是归属错误的[候选](iv-xiv-a.md#408)，只有源码阅读 | COV-18 | DELTA |
| SK-Q1 | `BL-HAP-TOM/1` | `ATTR-2.1` | OPEN | 同 `BL-NGX-TOM/1` 的 `TomcatSource.tomcat_right`；408 候选同上一行 | COV-18 | DELTA |
| SK-Q2 | `BL-NGX-NGX/1` | `END-2.1` | OPEN | [DELTA-III-D](delta-iii-d.md)：单个客户端发送任意字节，**第一条**上游连接上请求边界一致（`NgxAnyClient.same_ends`）。第一条以外的连接、重试与任意字节的客户端已有共同执行与逐次尝试的历史（[DELTA-D2-B](delta-d2-b.md)），还没有边界裁决 | DELTA-O73 的 O73-B 部分 | SK |
| SK-Q3 | `BL-NGX-NGX/1` | `XATTR-2.1` | OPEN | [DELTA-V-C](delta-v.md#v-c)：对多客户端模型 `PoolWorld.phist_w` 的每个执行，两个客户端的请求不会用到同一份上游响应的内容（`PoolApart.pool_apart`），前提只有配置的上游名字与函数模型的契约；[SK-II-B](sk-ii-b.md) 的两项逐连接条件由此已证。[DELTA-V-B](delta-v.md)（#1091、#1097）与 DELTA-V-C 另给出没有失步与完整登记，见[下文](#shared)。`phist_w` 不是全部目标执行：客户端严格，不含拒绝请求与分块的上游请求。含拒绝请求与客户端分块请求的执行已有模型与来源事实（[DELTA-D1-A](delta-d1-a.md)、[DELTA-D1-B](delta-d1-b.md)），客户端可以发送任意字节（[DELTA-D2-A](delta-d2-a.md)），同一请求的多次尝试与响应来源已可提取（[DELTA-D2-B](delta-d2-b.md)），源站的提前回答、部分读取与挂起也已区分（[DELTA-D2-C1](delta-d2-c1.md)），还没有安全结论 | DELTA-O52 | DELTA |
| SK-Q3 | `BL-HAP-NGX/1` | `XATTR-2.1` | OPEN | [DELTA-D3-A](delta-d3-a.md)：HAProxy 已有多客户端与共享连接池的角色模型，HAProxy 自己的跨客户端配对已证（`HapPoolFacts.pool_paired`）。[DELTA-D3-B](delta-d3-b.md)：与静态文件源站的联合执行已有，源站的请求字节可以对回唯一的客户端请求（`HapFileFacts.read_owned`；编号取自 HAProxy 的解析）；双方对响应的看法是否一致（`HapFileFacts.PairsAsMade`）没有证明，[IV-XXII](iv-xxii.md) 的一般条件尚未对 HAProxy 证明 | DELTA-O94 | DELTA |
| SK-Q3 | `BL-NGX-NODE/1` | `XATTR-2.1` | OPEN | [IV-XXII](iv-xxii.md)：单条连接上的归属错误在共享时会跨客户端。它的 Node.js 实例用抽象代理，不是 nginx | DELTA-O53 | DELTA |
| SK-Q3 | `BL-NGX-TOM/1` | `XATTR-2.1` | OPEN | 同上的一般条件；单连接证据同 SK-Q1 | DELTA-O48 | DELTA |
| SK-Q3 | `BL-HAP-NODE/1` | `XATTR-2.1` | OPEN | 同 `BL-HAP-NGX/1`，只有 HAProxy 一侧的模型 | DELTA-O55 | DELTA |
| SK-Q3 | `BL-HAP-TOM/1` | `XATTR-2.1` | OPEN | 同 `BL-HAP-NGX/1`，只有 HAProxy 一侧的模型 | DELTA-O55 | DELTA |
| SK-Q4 | `BL-NGX-NGX/1` | `SD-2.1` | OPEN | [DELTA-IV-B4](delta-iv-b4.md)：单个严格客户端、定长正文、第一条上游连接，并且客户端连接满足 `Kept_down` 时，登记齐全且没有失步（`OneRegister.one_registers`）。多个严格客户端、不限第一条上游连接时，对客户端连接有同类前提的结论是 `PoolWide.wide_whole`（[DELTA-V-C](delta-v.md#v-c)）。SK-Q2、SK-Q3 同一基线的证据也计入本行 | DELTA-O52 | DELTA |
| SK-Q5 | `BL-HAP-NGX/1` | `SD-2.1` | **NO** | [IV-F43](iv-xiv-d2c2.md#f43)：HAProxy 在流建立之前拒绝 `HEAD`，写出带正文的 400，客户端在头部之后结束响应，双方对响应边界看法不同（`HcWit.head_link`）。层次与依据见[下文](#q5) | 无，裁决已定 | SK |
| SK-Q6 | `BL-H2/1` | `ATTR-2.1` | OPEN | [HS690](hs-vi-d-sum-v1.md)：两端内部的来源与使用满足列出的条件时归属正确（`TRMade2.own_fine`）。没有证明合规蕴含这些条件 | SK-Q6-O1 | SK |
| SK-Q6 | `BL-H3/1` | `ATTR-2.1` | OPEN | 同上，条件定理是 `TRMade3.own_fine`。服务器没有读到完整请求就响应的规范分类已由 [D8](fs-i-a.md#rulings) 裁决；已有见证能否决定本行，还没有判断 | SK-Q6-O1 | SK |
| SK-Q6 | `BL-H2-ANY/1` | `OBS-2.1` | **NO** | `HSH2Made.plus_not_on_use2_g`：同一条连接、同样的使用、相反的完整 SD 2.1 裁决。层次见[下文](#q6) | 无，裁决已定 | SK |
| SK-Q6 | `BL-H3-ANY/1` | `OBS-2.1` | **NO** | `HSH3Seen.plus_not_on_use_g`，同上 | 无，裁决已定 | SK |
| SK-Q6 | `BL-H2/1` | `OBS-2.1` | OPEN | 上面判为失步的那次执行，内容不是为使用它的请求产生的。它是否合规没有裁定，见证不能直接移到合规域 | SK-Q6-O1 | SK |
| SK-Q6 | `BL-H3/1` | `OBS-2.1` | OPEN | 同上 | SK-Q6-O1 | SK |
| SK-Q7 | `BL-H1/1` | `SD-2.2` | **NO** | [SK-Q7-T4](sk-q7-t4.md)：S₀ 与 S₂-发送两种正式解释下，请求到达之前生成的 408 被客户端用于该请求。两端可以都取 SHOULD 级，服务器层同样成立（`SKH1Duty.no_any`、`SKH1Duty.no_server`）。请求启动之前就生成时，不需要额外的来源忠实性假设或端点契约，只用到既有执行规则 `RR_make`（`TRMade1.RRun`）（`SKH1Born.no_source`、`SKH1Born.no_server_source`）。**条件保证**：没收到请求就不生成答案，并且三项内容契约成立时，全部正式解释的每个前缀都没有失步（`SKH1Duty.duty_safe`）。**S₂-生成单独的无条件裁决为 OPEN**，条件保证见 `SKH1Duty.make_safe`。条件保证以来源解释 `SKH1Duty.Grounded` 为前提，NO 不需要它；服务器层依赖 [D11](fs-i-a.md#d11)（Admissible） | 无，裁决已定 | SK |
| SK-Q7 | `BL-H2/1` | `SD-2.2` | OPEN | [SK-Q7-T15](sk-q7-t15.md)：三种正式解释、两端两级下，合规推出没有边界失步，任何前缀都没有未定的边界（`SKH2Duty.never_pending`）。客户端按流使用、服务器按流写出并如实登记时，失步恰好是用到了在请求开始之前就绑定到它的响应实例的内容（`SKH2Duty.viol_exact`）。去掉绑定时机条件的反例只证明了执行模型的自由度，没有独立的行为依据（`SKH2Duty.timing_needed`），不计作 NO。**条件保证**：再加上绑定时机条件（`Grounded2` 或 `Prompt`），每个前缀都是 `Safe`，服务器层同样成立（`SKH2Duty.duty_safe`、`SKH2Duty.servers_safe`）。条件保证以来源解释 `SKH2Duty.Label_by`（D9 的 R-实例，Unresolved）为前提。[SK-Q7-T25](sk-q7-t25.md)（2027-01-01 评审通过）：提前绑定来自执行模型，HTTP/1.1 的登记规则不允许它（`SKH2Bind.h1_begun`）；采用同一规则后只需两项内容契约（`SKH2Bind.begun_safe`），每条合规连接都有满足服务器责任的登记（`SKH2Bind.every_conn`）。按停止条件保持 OPEN。[SK-Q7-T52](sk-q7-t52.md)（2027-01-01 评审通过）：带推送的合规连接上，把承诺登记为请求后，两项内容契约加上“先读到请求或先发出承诺”给出每个前缀没有失步（`SKH2PushDuty.push_safe`）；只使用自己请求的响应时裁决与 SD 2.2 一致（`SKH2PushDuty.old_kept`）。[SK-Q7-T62](sk-q7-t62.md)（2027-01-01 评审通过，E1-B 闭合）：在 R3 较晚解释下，协议保证推送承诺先于响应发送，因此事务安全证明无需额外限制推送响应的创建时机（`SKH2PushServe.timing_exactly`），独立服务器层的条件保证成立（`SKH2PushServe.push_servers_safe`），每条合规连接在任意使用下都有满足责任的登记（`SKH2PushServe.push_every_use`）。两阶段都使用候选事实提取。[SK-Q7-E1-C](sk-q7-e1-c.md)（2027-01-02 评审，整改后闭合）：两阶段的结论已迁移到 SD 2.3，正式合规域上三项端点责任使每个前缀都是 `Trusted_of`（`SKH2Push23.full_trusted23`），责任没有增加，独立服务器与登记同样成立（`SKH2Push23.full_servers23`、`SKH2Push23.full_every_use23`）。总裁决不变 | SK-Q7-O2、SK-Q7-O5 | SK |
| SK-Q7 | `BL-H3/1` | `SD-2.2` | OPEN | [SK-Q7-T31](sk-q7-t31.md)（2027-01-01 评审通过，S3-A 闭合）：判定只需连接规则与完成义务（`SKH3Duty.conf22_verdict`），三种方法规则、两级与每种解释下都没有未定的边界，失步不撤销（`SKH3Duty.never_pending3`、`viol_stays3`）。服务器按流写出、客户端按流使用时，失步恰好是用到了被绑定到尚未打开的流的响应内容（`SKH3Duty.viol_exact3`）；该反例只说明执行模型的自由度（`SKH3Duty.early_record`），不计作 NO。本轮审查的提前作答见证中，有独立 RFC 解释依据的那一条（未知类型帧之后作答）在 SD 2.2 下不是失步（`SKH3Duty.ahead_split`，前提是 `Conf21` 与 `Read_out`，不含完整消息合规与 `Bound`）。独立服务器的可达域没有排除任何一条否定见证（`SKH3Duty.bound_early`），服务器层裁决与执行层一致。**条件保证**：`Timely_open`、`Own_stream` 与 `By_stream` 时每个前缀都是 `Safe`（`SKH3Duty.open_safe`、`servers_safe3`），前提比 `FSH3DutyEx.filed_safe` 弱（`SKH3Duty.filed_strict`）。条件保证以来源解释 `Own_stream`（D9 的 R-实例，Unresolved）为前提。[SK-Q7-E2-C](sk-q7-e2-c.md)（2027-01-02 评审有条件通过，已整改）：按 SD 2.3，含推送的合规连接在四项端点责任下每个前缀都是 `Trusted_of`（`SKH3Push23.conf_trusted`），总裁决不变 | SK-Q7-O3 | SK |

SK-Q6 在 `BL-H2/1`、`BL-H3/1` 上的四行与 SK-Q7 的三行都合并了 MUST 与 SHOULD 两级：两级分别裁决，目前的裁决、证据与义务相同。

SK-Q7 三行的目标域审计、共同的工程条件与剩余义务见 [SK-Q7-T41](sk-q7-t41.md)（2027-01-01 有条件通过，已整改）。P0 的闭合不要求无条件裁决：无条件保证、有独立行为依据的否定结论，以及覆盖约定目标域、前提明确且有现实意义的条件保证，都可以满足（SK-Q7-F16），但目标域的完整性要求不变，只覆盖现有模型的部分记为进展（SK-Q7-F17）。**[最终验收](sk-q7-t48.md)（2027-01-01）：限定域证明 CLOSED，三个版本的条件保证均已交付；原始协议层 P0 为 PARTIAL。** 缺口的裁决与承接阶段见验收报告第四节。

<a id="q7e"></a>
**目标域补齐 SK-Q7-E（用户，2027-01-01，均为 P0）。** 最终标准：对每个版本、正式解释、合规等级与量化层次的完整目标域，先证明无条件命题；不能成立时，给出有独立工程依据或协议依据的条件。不得以模型能表达的范围代替目标域，不得把没有建模的功能写成禁用条件。

| 阶段 | 内容 | 缺口 | 状态 |
| --- | --- | --- | --- |
| SK-Q7-E1 | HTTP/2 服务器推送 | G1 | E1-A 已评审通过（[SK-Q7-T52](sk-q7-t52.md)）；E1-B 服务器层已评审，闭合（[SK-Q7-T62](sk-q7-t62.md)）；正式接口迁移（E1-C）有条件通过，SK-Q7-F33 整改后闭合（[SK-Q7-E1-C](sk-q7-e1-c.md)，2027-01-02）；推迟使用、多次使用与缓存匹配由 E3 承接 |
| SK-Q7-E2 | HTTP/3 服务器推送 | G1 | E2-A 执行层有条件通过，F24 至 F26 整改后闭合（[SK-Q7-T72](sk-q7-t72.md)，2027-01-01）：Push ID 为事务身份，`RUse` 为候选主解释，推送响应的创建时机无需限制；使用 SK 候选接口。E2-B 服务器层、客户端局部责任与登记存在性有条件通过，SK-Q7-F27 至 F30 整改后闭合（[SK-Q7-T82](sk-q7-t82.md)，2027-01-02）：四种解释构成偏序，`RUse` 最宽；`ToldFirst` 保证身份存在与已知，不保证解码与使用资格；独立服务器的条件保证；满足当前候选服务器责任的登记恰在 `AnswerAfter` 的连接上存在，存在 FS 合规连接没有这种登记，但 SD 2.2 下它仍安全，当前责任可能强于所需；客户端登记对独立定义的使用资格非空地存在；候选接口对普通请求以 `Begun` 起算，与 SD 2.2 的 `Opened` 不同（F27）。E2-C 迁移到 SD 2.3 有条件通过，SK-Q7-F31、F32 整改后闭合（[SK-Q7-E2-C](sk-q7-e2-c.md)，2027-01-02），F-H3-6、F-H3-8、F-H3-9 关闭：在 G-字节及更严的作答时刻下，登记存在性限制只来自 `Begun`，每条合规连接都有安全的登记；只有未决的 G-流下存在没有安全登记的使用历史。独立服务器保证“创建时流已打开”的最弱条件是流上到达过字节，条件保证写作 `Trusted_of` |
| SK-Q7-E3 | 缓存、复用与归属 | G7 | E3-A 有条件通过，SK-Q7-F34 至 F37 整改后闭合（[SK-Q7-E3-A](sk-q7-e3-a.md)，2027-01-02）：授权关系独立于 SD 定义；授权与没有失步合起来给出复用的事务完整性，在已形式化的规则下两者互不蕴含；SD 2.3 不必扩展；HTTP/2 实例。E3-B 有条件通过，SK-Q7-F38 至 F41 整改后闭合（[SK-Q7-E3-B](sk-q7-e3-b.md)，2027-01-02）：带时间的缓存历史与独立的资源状态；强标签 304 确认后复用的正文，与 304 生成时源站的表示一致；生成时的真实性不能代替归属；写后保证的两个次序条件；HTTP/1.1、HTTP/2 与 HTTP/3 的提取和实例。E3-C 有条件通过，SK-Q7-F42、F43、F45 已整改（[SK-Q7-E3-C](sk-q7-e3-c.md)，2027-01-02）：三种使用理由的统一授权与精确对应；客户端请求的写后保证与限定模型中的必要性下界；部分响应合并的四个条件与反例；范围补全在正文一致性上的时间保证；与 SD 2.3 的组合。E3-C2（T132 至 T141）有条件通过，SK-Q7-F46 至 F49 整改后闭合（[SK-Q7-E3-C2](sk-q7-e3-c2.md)，2027-01-02）：HTTP/3 完整响应提取的回归（SK-Q7-F44）；三个版本的中断响应提取，HTTP/1.1 的归属另需条件；同一连接上的合并实例；中断的多部分响应与日期验证器的使用条件，两者尚未进入缓存历史；推送写后保证的三项充分条件与证据不足的证明。**E3 阶段验收通过（用户评审，2027-01-02）。** E3-C3（T142 至 T151）有条件通过，SK-Q7-F50 至 F53 整改后闭合（[SK-Q7-E3-C3](sk-q7-e3-c3.md)，2027-01-02）：HTTP/1.1 未完成响应的归属由已有端点契约推出（SK-Q7-O8），没有新的工程责任；三个版本统一的来源与内容定理；中断的多部分响应与日期条件进入缓存历史；HTTP/2、HTTP/3 的续传合并实例。HF 存储规则的对应由 FS-S13 至 FS-S15 承接，P0 |
| SK-Q7-E4 | 中断、0-RTT 与头部压缩 | G4、G5、G6、G9、G10 | E4-A（T152 至 T161，中断、重置与使用时刻）已批准启动（用户评审，2027-01-02） |
| SK-Q7-E5 | CONNECT、拒绝与重试、完整合规审计 | G2、G3、G8、G11 | 未开始 |
| SK-Q7-FINAL-C | 最终验收 | 全部 | 未开始 |

目前没有一行是 YES。限定域内已证的 YES 全部保留在[限定域证据](#evidence)中。

<a id="shared"></a>
#### nginx 双端的三个问题怎样合在一起

SK-Q2、SK-Q3、SK-Q4 使用同一条基线 `BL-NGX-NGX/1`，不各自筛选执行。SK-Q4 是总命题，SK-Q2 与 SK-Q3 是它的两个部分。要得到 YES，下面几份证据须对应到同一次执行：

| 证据 | 执行对象 | 已覆盖 | 与总命题之间还缺 |
| --- | --- | --- | --- |
| [DELTA-III-D](delta-iii-d.md) | `BodyPair.BodyDomain` | 任意字节的单个客户端；定长与分块正文；请求边界，以及该连接的 SD 2.1 结论；双方拒绝 | 只有第一条上游连接。不谈客户端到代理的连接，不能与下一行直接拼接（DELTA-O61） |
| [DELTA-IV-B4](delta-iv-b4.md) | `FrontRun.front_hist` | 整链；登记五项齐全；双方拒绝；每个有限前缀 | 单个严格客户端、定长正文、第一条上游连接、`Kept_down` |
| [SK-Q4-T1](sk-ii-a.md) | 同上 | 实际取自上游的字节归属正确，不需要 `Kept_down` | 只说交付，不是 SD 2.1 的整体裁决；其余范围同上 |
| [DELTA-V](delta-v.md)（#1091） | `PoolWorld.phist_w` | 多个客户端、多条上游连接的共享历史。借用记录确定每个上游请求为谁发出（`PoolLoans.loans_requests`）；有两个客户端先后使用同一连接的执行 | 见下 |
| [DELTA-V-B](delta-v.md#domain)（#1097） | 同上，另加 `PoolSeen.Fit` | 同一个执行上：每条客户端连接与每条上游连接（不限第一条）的 SD 2.1 执行，合成的联合执行，没有失步，`Registers` 五项（`PoolTaken.pool_whole`）；每个有限前缀各自满足 `Fit` 时同样适用；双客户端实例（`PoolTakenWit.two_taken`） | [`Fit` 的前提](#fit)没有从基线推出；不含拒绝请求与分块的上游请求；客户端严格 |
| [SK-II-B](sk-ii-b.md) | 同 #1091 一行 | 以逐连接的 `DownAgree`、`UpAgree` 为条件，一份上游响应不会分给两个客户端或两个请求，前一客户端断开后仍成立（`SKPool.isolation`、`SKPool.across_close`） | 两项条件在 `phist_w` 上由下一行证明；只说实际取自上游的已用字节，不是 SD 2.1 的整体裁决；不含拒绝请求与分块的上游请求 |
| [DELTA-V-C](delta-v.md#v-c) | 同 #1091 一行；没有失步与登记另加 `PoolWide.Fit_any` | `Fit_any` 内：联合执行、没有失步、`Registers` 五项（`PoolWide.wide_whole`），不再要求上游请求符合严格文法，也不要求上游的消息文本保持连接。不加 `Fit_any`：`DownAgree` 与 `UpAgree` 成立，跨客户端归属正确（`PoolApart.pool_apart`）。有一个执行不满足 `PoolSeen.Fit` 而满足 `Fit_any`（`PoolWideWit.odd_strict`），所以覆盖范围确实扩大 | 客户端连接的保持条件（SK-Q4-O1）；客户端严格（DELTA-O61）；不含拒绝请求与分块的上游请求 |
| [DELTA-D1-A](delta-d1-a.md) | `RefuseWorld.phist_r`，包含 `phist_w` | 代理与源站都可以拒绝请求。每个事务的身份、响应由谁产生、每个字节的来源，可以从每个时刻的状态读出（`RefuseWorld.made_known`、`RefuseFacts.each_octet`）；两种拒绝各有多客户端实例 | 支撑工作，没有无失步或归属的安全结论（DELTA-O66-B）；客户端严格；不含分块的上游请求 |
| [DELTA-D1-B](delta-d1-b.md) | `ChunkWorld.phist_c`，包含 `phist_r` | 客户端可以用分块发送正文，代理缓冲后以定长写出。客户端发送、代理读取、代理写出、源站读取四处正文各有记录，已读完的请求可以从源站一路对回客户端（`ChunkFacts.one_body`）；正文未完时没有借用连接，也没有写出（`ChunkFacts.mid_body`）；一个执行中同时有完整的分块交换、停在中途的正文与连接复用 | 支撑工作，没有无失步或归属的安全结论（DELTA-O70）；客户端严格；对应以分块内容短于 $2^{63}$ 为条件（DELTA-O41） |
| [DELTA-D2-A](delta-d2-a.md) | `OuterWorld.phist_o`，包含 `phist_c`（`OuterWorld.strict_outer`） | 客户端可以发送任意字节，接收规则是独立的参数。客户端的自述、nginx 读到的请求与上游尝试是三种身份；源站读完的请求可以对回客户端发送的字节（`OuterFacts.three_names`）；自述不影响代理与源站（`OuterWorld.words_apart`）；正在读取的正文被拒绝（400、413）与连接复用在同一个执行中（`OuterTwo.outside_beside`） | 支撑工作，没有安全结论（DELTA-O70）；客户端连接不能直接代入 HF-X 的客户端执行，用另一种连接表达，见下一行 |
| [DELTA-O72-A](delta-o72-a.md) | 同上一行 | 每个客户端的连接在每个时刻都可以读成 SD 2.2 的一条连接（`OuterSeen.seen_run`），发送不合法也成立；请求边界不适用、归属未知分别可以读出；发送不合法而响应方向没有失步的联合执行（`OuterSeenWit.seen_beside`） | 支撑工作，只核对接口。这些执行满足 `Registers22` 没有证明（DELTA-O72-B） |
| [DELTA-D2-B](delta-d2-b.md) | `ChunkWorld.phist_any`，包含 `OuterWorld.phist_o` | 一个请求可以有多次尝试，各在不同的上游连接上，结束方式分为完成、失败、放弃、取消，没有结束的为未完成（`TryBook.one_end`）；除最后一次以外都被放弃（`TryBook.all_but_last`），响应只取自没有被放弃的那一次（`TryFacts.source_attempt`）；默认配置下重试的充要条件按固定版本源码人工转写（`TryRule.default_again`）；`POST`、`LOCK`、`PATCH` 至多被源站读完一次（`TryFacts.once_read_once`），其他方法可以两次（`TryTwo.retry_beside`） | 支撑工作，没有安全结论（DELTA-O73、O70）；单个源站地址与默认的重试指令；失败的具体原因没有记录；重试有两处已知的过近似，模型执行存在不等于程序可达（DELTA-O77） |
| [DELTA-D2-C1](delta-d2-c1.md) | 同上，没有新的步骤；两种 nginx 源站配置另有各自的子集（`NgxServe.serve_run`） | 源站读到哪里、读取结束没有、回答了没有是三件分开的事（`NgxServe.apart`、`NgxServe.reading_up`）；源站可以停在任何位置，代理放弃尝试以后仍独立演进（`ServeJoint.goes_on_alone`）；任何响应产生时，它所回答的请求都已开始到达（`ServeJoint.made_for`、`ServeJoint.never_before`，前提是 `Sendable`）；`return 200` 源站在正文没有到齐时回答，连接被另一个客户端复用，尝试被放弃以后源站才读完并迟到地回答（`ServeTwo.serve_beside`） | 支撑工作，没有安全结论（DELTA-O73、O70）；两种配置的规则是源码的人工转写；没有时钟 |
| [DELTA-O73-A](delta-o73-a.md) | `OuterWorld.phist_o`，每个有限前缀 | 任意字节的多个客户端、每条上游连接、重试、拒绝、分块、提前响应与中止：代理读到的响应就是源站为同一次尝试产生的响应（`UpOuter.responses_same`）；一份源站响应的字节至多在一个客户端的一个响应中（`UpOuter.responses_apart`）；被放弃的尝试的响应永远不会被使用（`UpOuter.failed_never`）；空闲连接上没有遗留（`UpOuter.idle_even`） | 只说位置与归属，不是 `END-2.1` 或 `SD-2.1` 的裁决（DELTA-O73-B）；不说客户端怎样切分收到的字节；前提 `Of_sent … Small_chunks`（DELTA-O41）；限于已建模执行（DELTA-O96） |
| [DELTA-D2-C2-A](delta-d2-c2-a.md) | `TcpWorld.lhist`：`OuterWorld.phist_o` 的执行加上传输与观察的记录，程序步骤不变（`TcpWorld.lay_under`），执行比它少 | 读取不超过到达，到达不超过写出（`TcpFacts.lines`）；一端的关闭不改变另一端的任何状态，另一端只能在关闭到达之后察觉（`TcpFacts.end_is_local`、`TcpFacts.found_later`、`TcpFacts.other_then_pool`）；重试的四项充要条件与源码判断一致（`TcpFail.again_iff`），消除了 D2-B 的两处过近似（`TcpFail.retry_gate`、`TcpTwo.two_rules`）；每次尝试的结束都有记录，原因只满足模型规定的条件（`TcpFail.log_book`、`TcpFail.log_true`）；超时不引起重试（`TcpFail.timed_note`）；客户端半关闭后 nginx 放弃，源站仍读完请求并回答（`TcpTwo.half_closed`） | 支撑工作，没有安全结论（DELTA-O73、O70）；规则是源码的人工转写；没有时间长度（DELTA-O90） |
| [DELTA-D2-C2-B](delta-d2-c2-b.md) | `LifeWorld.thist`：`TcpWorld.lhist` 的执行加上 worker 与时钟，程序步骤不变（`LifeWorld.life_under`）；反过来每个旧执行的程序状态与步骤都保留（`LifeOld.timeless`），原始超时原因与时间次序没有普遍证明（[四项区分](delta-d2-c2-b.md#old-scope)） | 计时器不早于期限处理，同一 worker 内按期限次序，不同 worker 之间没有次序（`LifeTime.never_early`、`LifeTime.in_order`、`LifeTime.other_first`）；响应的读取、到达、写出、生成依次不超过，截断不写出字节（`LifePart.ladder`、`LifePart.cut_marks`）；退出中的 worker 以后的尝试都新建连接；开始退出后没有占用上游连接的请求不再重试，已占用缓存连接的尝试不在此列（`LifeEnd.quit_connects`、`LifeEnd.quit_never_again`）；分配失败不引起重试；任何状态下都存在释放一个客户端全部占用的执行，没有活性保证（`LifeEnd.fault_not_again`、`LifeEnd.release`）；四个实例（`LifeTwo.late_answer`、`part_answer`、`reload_beside`、`killed_beside`） | 支撑工作，没有安全结论（DELTA-O73、O70）；规则是源码的人工转写；时间与次数上限见下一行 |
| [DELTA-O93](delta-o93.md) | `CapWorld.chist`：`LifeWorld.thist` 的执行加上四项记录与四条上限规则，程序步骤不变，执行只减少（`CapWorld.cap_under`）；满足四项条件的旧执行都有对应：客户端与上游连接的次数及当前状态在限度以内，建立过的上游连接总数不超过缓存容量（充分条件，不是部署的限制），延迟关闭的总时间不小于 5 秒；原来的超时原因与时间不保留（`CapOld.old_enters`） | 每条客户端连接的请求数、每条上游连接的尝试次数不超过上限，用满以后不再具备复用资格，没有证明请求最终完成或连接最终关闭（`CapTime.count_dn`、`CapTime.full_dn`、`CapTime.count_up`、`CapTime.full_up`）；年龄不是寿命上限：超过以后仍可能再有一个请求或一次尝试（`CapTime.old_dn`、`CapTime.old_up`）；丢弃内容在开始 30 秒以后不再读取（`CapTime.thirty`）；开始退出的 worker 不再在旧连接上开始新的请求（`CapTime.quit_dn`、`CapTime.quit_up`）；两个实例（`CapTwo.last_attempt`、`CapTwo.last_request`） | 支撑工作，没有安全结论（DELTA-O73、O70）；规则是源码的人工转写；`worker_connections` 没有表达；缓存连接的淘汰与选择由下一行的 DELTA-O95 规定；实例中的次数上限取 1 |
| [DELTA-O95](delta-o95.md) | `CacheWorld.qhist`：`CapWorld.chist` 的执行加上每个 worker 的队列与三条规则，程序步骤不变，执行只减少（`CacheWorld.cache_under`）；每一步取用头部、只因内容或结束到达而关闭空闲连接，并且次数与同时空闲的连接数在限度以内的旧执行都有对应，原来的超时原因不保留（`CacheOld.line_enters`） | 队列恰好是 worker 空闲的上游连接，按归还时刻排列（`CacheFacts.line_exact`、`CacheFacts.by_age`）；取用头部，队列为空时才新建（`CacheFacts.takes_head`）；离开队列只因被取用或四种关闭原因（`CacheFacts.leaves_why`）；已满时关闭最后一条，位置只给正在归还的连接，除非 worker 被终止（`CacheFacts.makes_room`、`CacheFacts.room_used`）；不同 worker 的队列没有共同的连接（`CacheFacts.apart_workers`）；默认容量 32 处的实例（`CacheTwo.full_cache`） | 支撑工作，没有安全结论（DELTA-O73、O70）；规则是源码的人工转写；只有单个源站地址与单个 `location` |

#1091 与 #1097 只在这里计一次，DELTA-V-C 去掉了其中的一部分前提。三个部分的现状是：

| 部分 | 现状 |
| --- | --- |
| 逐连接的 SD 执行 | `PoolGive.handed` 的两个前提（`PoolJoin.Client_seen`、`PoolJoin.Server_seen`）已证。客户端连接一侧在 `Fit_any` 内；上游连接一侧对 `phist_w` 的每个执行成立，只要求 `Domain_p`，它由配置的上游名字推出（`PoolWide.server_wide`、`PoolBook.pool_conn_safe`、`PoolWide.pool_domain`） |
| 来源完整性 | `Fit_any` 内，函数模型的实际取材全部得到登记，`Registers` 五项成立（`PoolWide.wide_registers`）。代理自产的字节可以没有上游来源 |
| 一般归属 | 账目正确已证，前提只有 `PoolView.Alone`。对 `phist_w` 的每个执行：客户端用于请求 $(k,i)$ 的、取自上游的内容，都由源站为替 $(k,i)$ 发出的请求产生（`PoolApart.real_owner`）。`Fit_any` 内另有每个字节的取材说明（`PoolWide.wide_real`）。模型不含拒绝请求与分块的上游请求，客户端严格 |

<a id="fit"></a>
下表是多客户端定理的前提，不是基线的排除项。没有覆盖的可达执行仍在目标内。#1097 的 `PoolSeen.Fit` 要求全部各项；DELTA-V-C 的 `PoolWide.Fit_any` 只剩标为“仍要求”的：

| 前提 | 与基线的关系 | 归入 |
| --- | --- | --- |
| 代理写给源站的每个请求都符合严格文法（`OverNgx.Writes`） | **已消除。** 模型中的严格客户端推不出它：配置的上游名字若不是合法的 `Host` 值，转发的请求就不严格（`PoolWideWit.odd_strict`）。名字合法时能否推出，尚未证明，也不再需要 | 已由 DELTA-V-C 完成 |
| 上游连接上，消息文本说明连接保持（`fi_up` 的 `Keeps_part`） | **已消除**，与上一项一起 | 已由 DELTA-V-C 完成 |
| 客户端连接上，消息文本说明连接保持（`fi_down`、`fa_down`） | 仍要求，没有推出，与 `Kept_down` 是同一类前提。跨客户端归属（`PoolApart.pool_apart`）不需要它 | SK-Q4-O1 |
| 代理读到的每个请求都能够转发（`fi_dom`、`fa_dom`） | 在 `phist_w` 内已推出，只要求配置的上游名字能写进字段行（`PoolWide.pool_domain`）。`phist_w` 不含拒绝请求与客户端的分块请求。含它们的 `ChunkWorld.phist_c` 中，同一结论归结为分块内容短于 $2^{63}$（`ChunkWorld.sendable_sized`，DELTA-O41） | DELTA-O52 |
| SD 2.1 一侧的端点配置：支持持久连接，服务器的合规等级为 `Must`（`fi_cd`、`fa_cd`；上游一侧的 `fi_cu` 已不需要） | 仍要求。是判定时选用的形式化参数，不限制 nginx 的行为。结论只对这一等级陈述 | 已写入定理陈述 |

另有机制前提 `PoolView.Alone`，以及函数模型的契约（`Contracts`、`Expecting`），依据是源码阅读。逐项内容见[执行域](delta-v.md#domain)。

单客户端执行到多客户端模型只有单向嵌入（`PoolOne.one_client`），它不说明新模型的执行都安全。

<a id="q5"></a>
#### SK-Q5 为什么是 NO

| 检查 | 结果 |
| --- | --- |
| 符合基线吗 | 符合。HAProxy 用必要配置与默认值；输入是一个 `HEAD`，字段名与冒号之间有空格，属于客户端可以写的任意字节。请求没有到达 nginx，所以与源站的配置无关 |
| 在目标中可达吗 | 在差分语义中可达，有完整的模型执行。依据是差分 [HP11](delta-i.md)：3.5.0 的 `h1_send_error` 不看方法，来自源码阅读 |
| 违反命题吗 | 违反。响应方向的消息边界不一致，按 SD 2.1 判为失步，已证 |
| 受保护接收方受影响吗 | 是。客户端按 RFC 9112 读取响应。它的请求不合法，但仍受保护，见下面的裁决。与 [DELTA-IV-C 的评审](delta-iv-c.md#ruling)一致 |

**用户裁决（2026-12-31，#1098 验收）：维持 NO，保护发送非法请求、但按照规范读取响应的客户端。** 请求发送是否合法与响应接收是否正确是两个独立的问题；发送非法请求就失去全部保护，会人为缩小研究范围；已有定理 `HcWit.head_link` 能够支持这项模型层裁决。下面三个结论分别保留，不互相推出：

| 命题 | 裁决 |
| --- | --- |
| HAProxy → nginx 是否满足完整的 SD 2.1 | **NO** |
| IV-F43 是否发生响应归属错误 | 没有 |
| 该组合是否保证跨客户端响应归属正确 | OPEN，即 SK-Q3 的 `BL-HAP-NGX/1` 一行 |

**证据层次不变：** 这是函数模型中的反例。没有在真实软件上确认，这项 NO 不表示真实软件存在请求走私漏洞。如果 HP11 的源码阅读有误，这一行须重新裁决。

**NO 不抹去正面结论。** [DELTA-IV-C](delta-iv-c.md) 在它的执行域内还证明了：HAProxy 与 nginx 之间的连接没有失步（`HcUp.up_conn`）；唯一可能的失步是 HAProxy 写给客户端的响应边界（`HcHop.hop_only`）；IV-F43 中归属没有错误；严格的客户端在自产响应合法的条件下没有失步（`HcCut.strict_client`）。这些结论限于一条客户端连接与一条上游连接。连接池、HTTP/2 等没有覆盖的行为不影响 NO，它们由同一基线的 SK-Q3 与[义务](#obligations)继续登记。

<a id="q6"></a>
#### SK-Q6 的两个问题

- **合规是否保证归属**：OPEN，HTTP/2 与 HTTP/3 分别裁决。
- **观察是否足以判定**：在不预设合规的基线上，下面两个问题都是 NO，各有自己的否定定理，不能用一条代替另一条。

  | 要判定的性质 | HTTP/2 | HTTP/3 | 登记 |
  | --- | --- | --- | --- |
  | 完整的 SD 2.1 裁决 | `HSH2Made.plus_not_on_use2_g` | `HSH3Seen.plus_not_on_use_g` | 总裁决中的 `OBS-2.1` 两行 |
  | 归属是否正确 | `HSH2Made.astray_not_on_use2_g` | `HSH3Seen.astray_not_on_use_g` | 见[限定域证据](#evidence)，不另计总裁决的行 |

  每条定理的见证都是形式化执行域中的两次执行，观察相同而该性质的真假相反，并且都满足来源在登记前已被读到的条件（`TRMade2.Grounded2`、`HXMade3.Grounded`）。实际观测若能由形式化投影算出，同样不足以判定；投影能否从真实网络恢复没有证明（HS-F382）。对合规基线，以及任何特定实现的执行域，两个问题仍是 OPEN。需要的端内事实是：每段响应为哪个请求产生，客户端把它用于哪个请求。

SK-Q6 的原问题、判据与裁决不变，HS690 按 K3 归档。它的合规部分随 SK-Q7 推进，义务是 SK-Q6-O1，次序在 HTTP/1.1 之后。

<a id="q7"></a>
#### SK-Q7 问什么

**通信双方都遵守规范时，HTTP 协议本身是否保证不发生 SD 2.2 定义的失步？** 三个版本独立裁决，顺序为 HTTP/1.1、HTTP/2、HTTP/3。记 $E_{\mathrm{RFC}}$ 为基线的合规执行集合， $p\preceq e$ 表示 $p$ 是 $e$ 的有限前缀。

```math
\forall e\in E_{\mathrm{RFC}},\ \forall p\preceq e,\quad \neg\mathrm{Viol}_{2.2}(p)
```

不能无条件成立时，寻找条件 $C$：

```math
\forall e\in E_{\mathrm{RFC}},\quad C(e)\Rightarrow\forall p\preceq e,\ \neg\mathrm{Viol}_{2.2}(p)
```

- **解释与等级。** 覆盖[全部正式解释](fs-i-a.md#rulings)，客户端与服务器各自的 MUST、SHOULD 两级分别裁决。
- **条件的要求。** 每个条件写明由谁兑现、何时生效、限制什么行为、能否不经 SD 判定而检查、来源是条文还是端点契约或模型假设，以及已证的是充分性还是也有必要性。覆盖完整目标域的条件保证可以作为正式完成的成果，不要求条件在数学上最弱。
- **两个量化层次分开陈述。**

  | 层次 | 量化对象 | HTTP/1.1 | HTTP/2 | HTTP/3 |
  | --- | --- | --- | --- | --- |
  | 执行层 | 一次通信历史合规 | `FSUse.Conf21` | `FSH2Entry.MessageConf21` | `FSThree22.FullMessageConf22` |
  | 服务器层 | 独立的服务器，它的全部行为都合规 | `FSServer.Servers1` | `FSServer.Two.ServersM` | `FSH3Duty.ServersM3` |

  **为什么 HTTP/2 与 HTTP/3 现在登记为 OPEN。** 合规域对响应的来源与客户端的使用不加限制，所以域中已有判为失步的登记（例如 `FSThree22.h3_three`）。这样的登记是否代表协议允许的行为，正是首要义务要回答的，回答之前不据此裁决为 NO。HTTP/1.1 的 NO 也不靠这种登记：它对那条连接上**所有**符合端点契约、并且内容在生成响应时已经存在的登记成立（`SKH1Duty.no_any`）；另一条连接上连端点契约也不需要（`SKH1Born.no_source`）。

  执行层的全称保证可以用于服务器层。执行层的反例能否用于服务器层须单独证明。总裁决按执行层登记，反例另注明它是否也属于服务器层。

<a id="obligations"></a>
### 义务

每项义务只在这里登记一次负责方，多个问题共用时不重复立项。内容以原编号所在的报告为准。

| 义务 | 缺什么，为何影响裁决 | 影响的行 | 负责 | 工作状态 |
| --- | --- | --- | --- | --- |
| DELTA-O52 | 多条上游连接、多个客户端在同一次执行上的共同历史，以及 `Registers` 五项。缺少它，逐连接的结论合不成整体结论，漏登的取材也不会被判出。**部分完成**：两项都已证（#1097），上游请求的严格文法与上游连接的保持条件已去掉（[DELTA-V-C](delta-v.md#v-c)）。拒绝请求已进入多客户端执行，事务身份与来源事实可以提取（[DELTA-D1-A](delta-d1-a.md)），但那些执行还没有无失步的结论（DELTA-O66-B）。客户端的分块请求也已纳入（[DELTA-D1-B](delta-d1-b.md#o52)）；默认配置下代理总以定长写出，所以分块的上游请求不可达（`ChunkWorld.no_origin_chunk`，以 DELTA-O41 为条件）。D1 的建模部分由此关闭（评审 2027-01-01）：共享连接、共同历史、拒绝与客户端分块正文已完成；上游的默认分块行为有条件完成（DELTA-O41）。**剩余**：一般的 SD 2.2 对应与安全结论（DELTA-O66-B、O70） | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 部分完成，下一步由项目负责人选定 |
| DELTA-O65 | 多客户端拒绝执行中，由严格客户端推出 `PoolRefuse.No_nine`（没有请求以 HTTP/0.9 形式读完）与 `RefuseWorld.Passable`（每个客户端读完的请求都能转发），以及源站当前的请求不是 HTTP/0.9 形式。它们是“被源站拒绝的是哪个客户端的请求”（`RefuseWorld.or_refusal_of`）的前提 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | P1 第四优先（2027-01-02，用户裁决），未排期 |
| DELTA-O66-A | SD 2.2 的组合接口能否承载多客户端的事实（问题与见证见 [DELTA-D1-A](delta-d1-a.md#sd22)）。**能**：复用 `TRMany`，定义不变，见 [FS-S12](fs-s12.md)。只扩大“替谁发送”的取值不够，还须保留每个客户端的取材与使用。对应关系为 `FSManyNine.ManyRegisters`，由实现证明它属于 DELTA-O66-B。P0 接口维护，不阻塞 DELTA-D1-B | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | FS | 关闭（2027-01-01，评审为 A） |
| DELTA-O66-B | 所有多客户端拒绝执行满足完整的 `Registers22` 对应，以及 SD 2.2 其余各接口的一般对应。要证明的是整体的 `FSManyNine.ManyRegisters`；分别证明各客户端的 `Registers22` 不能代替它（[单向性](fs-s12.md#oneway)）。缺少它，拒绝执行没有 SD 2.2 的裁决。P1。**分工**（2027-01-02，用户裁决）：安全证明与裁决归 SK，以 SD 2.3 为基准；DELTA 保留拒绝执行的事实提取 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | SK；事实提取归 DELTA | 安全证明未排期；事实提取随实现模型交付 |
| DELTA-O67 | 源站拒绝之后，代理从不把这条连接放回连接池。目前只有实例（`RefuseTwo.refused_by_origin`），没有一般定理 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | P1 第四优先（2027-01-02，用户裁决），未排期 |
| DELTA-O68 | HTTP/0.9 形式的请求在多客户端联合执行中是否可达。**可达**，客户端须发送没有版本号的请求行（`OuterTwo.outside_beside` 的客户端 7）；它只能是一条连接上的最后一个请求（`OuterFacts.nine_last`）。严格客户端不会触发，证明仍属 DELTA-O65。见 [DELTA-D2-A](delta-d2-a.md#witness) | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 已关闭（2027-01-01，用户评审） |
| DELTA-O69 | 接口适用性检查：不同协议版本的客户端共享上游连接时，SD 2.2 的多客户端组合是否适用。[FS-S12](fs-s12.md) 要求所有客户端使用同一版本。对 nginx 的 HTTP/1.1 基线没有直接阻碍；HAProxy 的不同协议入口共享上游连接时须核对。[DELTA-D3-A](delta-d3-a.md) 的客户端全部使用 HTTP/1.1，不触及这个问题；它与 HTTP/2 客户端（COV-32）一起核对。不要求 FS 现在扩展 | SK-Q3、SK-Q4：HAProxy 各条基线 | DELTA | 随 D7（后续跨版本扩域），2027-01-02 用户裁决 |
| DELTA-O70 | `ChunkWorld.phist_c` 的每个执行满足 SD 2.2 各接口的一般对应，包含分块读取规则的 `Solid`，并由此得到裁决。缺少它，含分块请求的多客户端执行没有安全结论。要证明的是整体的 `FSManyNine.ManyRegisters`（[FS-S12](fs-s12.md#oneway)）。P1。**分工**（2027-01-02，用户裁决）：安全证明与裁决归 SK，以 SD 2.3 为基准；DELTA 保留实际取材与登记的忠实性 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | SK；事实提取归 DELTA | 安全证明未排期；事实提取随实现模型交付 |
| DELTA-O71-A | 联合执行中，代理因正文过大拒绝正在读取的分块正文（`CutLarge`，413）。**可达**：比较的是声明的块长度，内容不必到达（`OuterTwo.outside_beside` 的客户端 4），见 [DELTA-D2-A](delta-d2-a.md#o71)。P0 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 已关闭（2027-01-01，用户评审） |
| DELTA-O71-B | 联合执行中，代理因编码开销过大拒绝正在读取的分块正文（`CutFrames`，400）。**可达**（同一执行的客户端 5）。P0 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 已关闭（2027-01-01，用户评审） |
| DELTA-O71-C | 严格客户端永远不会触发 `CutBad`（块格式错误，400），**待证明**。发送任意字节的客户端可以触发（同一执行的客户端 3）。P1 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | P1 第四优先（2027-01-02，用户裁决），未排期 |
| DELTA-O9 | 第一条以外的上游连接上有字节到达时的执行，包括重试与任意字节的客户端。**执行语义部分已关闭**：连接数目不限，同一请求的各次尝试、结束方式、读写历史与响应来源都可以从同一个执行提取（[DELTA-D2-B](delta-d2-b.md)）。默认配置与单个源站地址下，重试只发生在缓存连接以 ERROR 失败之后，其余种类不可达，依据见[同一文件第四节](delta-d2-b.md#unreachable)。边界裁决另立 DELTA-O73 | SK-Q2、SK-Q4：`BL-NGX-NGX/1` | DELTA | 已关闭（2027-01-01，用户评审） |
| DELTA-O61 | 任意字节的客户端没有整链历史，III-D 与 B4 因此不能合并。**部分完成**：多客户端联合执行现在允许任意发送，旧执行原样嵌入，三种请求身份与观察接口已有（[DELTA-D2-A](delta-d2-a.md)）。接口适用性已核对（[DELTA-O72-A](delta-o72-a.md)）；同一请求的多次尝试与响应来源已补上（[DELTA-D2-B](delta-d2-b.md)）。**剩余**：安全结论（DELTA-O70、O72-B） | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 部分完成 |
| DELTA-O72-A | 接口适用性核对，**P0**。任意发送的客户端能否用现有 SD 2.2 接口表达既定的保护要求。**能，不需要修改 FS**（[报告](delta-o72-a.md)）：SD 2.2 的组合结构不要求严格发送，只有 HTTP/1.1 客户端的实例要求；另写一种没有文法的客户端连接即可与严格客户端并存（`OuterMany.clients`）。只有客户端与代理的请求边界需要合法发送；未知的意图只使使用归属成为未定。用户裁决（2027-01-01）的原文见 [DELTA-D2-A](delta-d2-a.md#o72) | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 关闭（2027-01-01，评审为 A） |
| DELTA-O72-B | 任意发送客户端的所有相关执行满足完整的对应关系，P1。缺少它，这些执行没有 `SD-2.2` 裁决。还须给出不同时刻读出的连接如何相接。起点对齐可以作为归属保证的显式充分条件之一，[三点限制](delta-o72-a.md#aligned)见 DELTA-O80 的裁决。**分工**（2027-01-02，用户裁决）：安全证明与裁决归 SK，以 SD 2.3 为基准；DELTA 保留任意客户端与任意执行前缀的事实提取 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | SK；事实提取归 DELTA | 安全证明未排期；事实提取随实现模型交付 |
| DELTA-O73 | 第一条以外的上游连接与重试后的尝试上，两端边界一致的裁决。**O73-A（响应的事务对应）已关闭**（2027-01-02，评审 A−，F01、F02 已整改，[DELTA-O73-A](delta-o73-a.md)）：在 `phist_o` 的每个执行、每个时刻、每条上游连接上，代理读到的第 `i` 个响应就是源站为第 `i` 次尝试产生的第 `i` 个响应（`UpOuter.responses_same`、`UpOuter.transaction`）；现有模型事实足够，不需要新的模型事实。**余下 O73-B**：把两个方向写成每条连接的 `END-2.1` 裁决与 `SD-2.1` 执行，即把 `PoolBook.pool_conn_safe` 从 `phist_w` 扩展到 `phist_o`。缺少它，SK-Q2 的裁决仍只有第一条连接的结论。**用户裁决（2027-01-02）：停止 O73-B 的安全证明工作，取消 DELTA 排期，移交 SK**，由 SK 决定何时研究以及使用哪个判据。没有已完成的部分 | SK-Q2、SK-Q4：`BL-NGX-NGX/1` | O73-A：DELTA；O73-B：SK | O73-A 关闭；O73-B 移交 SK，未排期；整体保持 OPEN |
| FS-S16-O1 | SD 2.3 的多客户端组合接口：`Registers23_`、`Covered` 与 `Sd23_safe` 的多客户端形式，以及单客户端时与现有版本一致。SD 2.3 的组合只有一条客户端连接，[FS-S12](fs-s12.md) 是 SD 2.2 的结论。缺少它，多客户端执行没有 SD 2.3 的正式裁决。由 [DELTA-23-A](delta-23-a.md#many) 登记，不阻塞 DELTA 的建模与事实提取 | SK-Q3、SK-Q4：全部部署基线 | FS | OPEN，按需恢复定向维护 |
| FS-S16-O2 | HTTP/1.1 客户端使用没有读完的响应。SD 2.3 的 HTTP/1.1 连接不登记这种使用，所以登记中没有失步不能覆盖它；实例 `Fact23.part_facts23`（[DELTA-23-A](delta-23-a.md#partial)）。SD 2.1 有正式扩展 `TRPart1`，没有迁移。实例中的使用是正确的，没有发现错误的使用 | SK-Q1、SK-Q3、SK-Q4、SK-Q5：全部部署基线 | FS | OPEN，按需恢复定向维护 |
| FS-S16-O3 | SD 2.3 的正式入口怎样引用不符合严格文法的 HTTP/1.1 连接：任意发送的客户端（`OuterSeenWit.never_strict`），以及代理写出的非严格请求（`PoolWideWit.odd_strict`）。组合结构能够接受这类连接（[DELTA-O72-A](delta-o72-a.md)），缺的是正式入口。由 [DELTA-23-A](delta-23-a.md#handed) 登记 | SK-Q2、SK-Q3、SK-Q4：全部部署基线 | FS | OPEN，按需恢复定向维护 |
| DELTA-O98-A | 公共客户端语义之一：**客户端自己声明的请求边界与身份**。nginx 的任意客户端已有 `OuterClient.claims`；HAProxy 的联合执行只有客户端的字节与代理的解析，不能用代理的解析代替。**只建一套客户端模型，供 nginx 与 HAProxy 两组执行复用**，不分别建立。**P0**（2027-01-02，用户在 [PR 1159](https://github.com/tut1vog/fv-http/pull/1159) 的评审中裁决）；本阶段只登记，没有建模 | SK-Q3、SK-Q4：全部部署基线 | DELTA | OPEN，尚未启动 |
| DELTA-O98-B | 公共客户端语义之二：**客户端怎样读取响应**，包括部分接收、读到中止，以及把字节用于自己的哪个请求。nginx 一侧已有 `OuterClient.uses`；HAProxy 一侧只有写给客户端的字节。与 O98-A 同属一套模型。没有读完的响应在 SD 2.3 中另缺正式登记（FS-S16-O2）。**P0**（同上）；只登记，没有建模 | SK-Q3、SK-Q4：全部部署基线 | DELTA | OPEN，尚未启动 |
| DELTA-O99-A | 提取 `r_soon` 所需的事件次序：代理取用上游字节时，那个上游请求是否已经开始。两侧都是 `TRLinks.engine1` 时不会发生（`Fact23.never_soon`）；HAProxy 联合执行的各时刻状态里有这些次序，没有提取成事实。在 O99-A 完成以前不能用 `never_soon` 代替核对，因为 HAProxy 还没有登记到这两条连接上。由 [DELTA-23-A](delta-23-a.md#gaps) 登记（2027-01-02，用户在 [PR 1159](https://github.com/tut1vog/fv-http/pull/1159) 的评审中裁决） | SK-Q3、SK-Q4：三个 HAProxy 基线 | DELTA | OPEN，未排期 |
| DELTA-O99-B | 提取 `r_open` 所需的解析状态：哪些响应边界尚未确定。HAProxy 联合执行两侧的解析状态里有信息，没有对应的定义。由 [DELTA-23-A](delta-23-a.md#gaps) 登记（同上） | SK-Q3、SK-Q4：三个 HAProxy 基线 | DELTA | OPEN，未排期 |
| DELTA-O100 | `Texts` 是否对 HAProxy 的每个已建模执行成立：它是 HAProxy 写出语义的实现不变量，“源站整个请求的字节都来自同一个客户端请求”依赖它。**P1**，当前不要求专门启动证明（2027-01-02，用户在 [PR 1159](https://github.com/tut1vog/fv-http/pull/1159) 的评审中裁决） | SK-Q1、SK-Q3：三个 HAProxy 基线 | DELTA | OPEN，未排期 |
| DELTA-O74 | 源站提前生成及写出响应：请求还没有读完时，源站已经开始回答。[基线](#baselines)允许这种行为。**P0**。**当前 nginx 处理模型完成**（用户评审）：默认配置的 nginx 源站可以这样做，源站的步骤本来就允许，[DELTA-D2-C1](delta-d2-c1.md) 补上了两种 nginx 配置的规则（`NgxServe.Serving`）、读取位置与回答的分离（`NgxServe.apart`）和联合实例（`ServeTwo.serve_beside`）。没有安全裁决 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 当前 nginx 模型完成（2027-01-01） |
| DELTA-O75 | 源站不读取、只读取一部分、或放弃请求正文，以及这时连接的去向。**P0**。**当前 nginx 处理模型完成**（用户评审）：每个时刻都能读出读到哪里、读取结束没有（`NgxServe.reading_of`、`NgxEnds`）；部分读取后继续与永远读不完都可达（`ServeTwo.serve_beside`、`ServeTwo.may_end`）；两种 nginx 配置都不使用正文内容（`NgxServe.never_processed`），但仍读取、解析并丢弃它。见 [DELTA-D2-C1](delta-d2-c1.md#three) | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 当前 nginx 模型完成（2027-01-01） |
| DELTA-O76 | 源站挂起、延迟处理，以及一直没有完成的执行。**P0**。**无时钟部分完成**（用户评审），定时器、超时触发及其与关闭的关系由 [DELTA-D2-C2-A](delta-d2-c2-a.md#timer) 建模，**事件层完成**（用户评审；`TcpFail.timed_note`、`TcpTwo.timer_race`），时长由 DELTA-O90 补上，时间与次数上限归 DELTA-O93。无时钟部分：源站可以停在任何位置，任意多步以后恢复或不恢复（`ServeJoint.may_wait`、`ServeJoint.may_hang`）；代理放弃尝试并关闭连接以后，源站仍独立演进（`ServeJoint.goes_on_alone`）。O74 至 O76 都区分了 nginx 最小 `return 200`、nginx 静态文件与通用应用三种源站，见 [DELTA-D2-C1](delta-d2-c1.md#rules)；通用应用归 DELTA-O83 与 O48 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 事件层完成（2027-01-01） |
| DELTA-O77 | 重试状态的两处已知过近似（D2-B-F02）：请求已开始写出但没有写成一个字节时，以及代理已发现客户端连接出错时，源码不再重试，D2-B 的模型仍允许。**当前模型内关闭**（2027-01-01，用户评审）：[DELTA-D2-C2-A](delta-d2-c2-a.md#retry) 记录了是否已调用写出、写出的字节数、是否已察觉客户端离开、尝试结束的原因，并证明只剩符合源码判断的重试（`TcpFail.again_iff`、`TcpFail.retry_gate`、`TcpFail.log_book`；实例 `TcpTwo.two_rules`）。按用户的要求不含 C 级精化证明。**P0** | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 当前模型内关闭（2027-01-01） |
| DELTA-O80 | 任意发送的客户端可以在代理完全正确时自己造成归属错配（接口实例 `OuterWit.misled_wrong`，联合执行中是否可达没有证明），怎样裁决。**用户裁决（2027-01-01）**：按实际使用判定，已经发生的错误使用就是违反；起点不对齐本身不是违反；执行裁决与责任归因分开报告。见 [DELTA-O72-A](delta-o72-a.md#aligned) | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | SK、DELTA | 关闭（2027-01-01，用户裁决） |
| DELTA-O83 | Node.js、Tomcat 源站的处理机制接入多客户端联合执行：应用读取多少正文、何时回答、怎样挂起。现在只有[各自的机制模型](delta-iv-b1.md)，没有与代理、连接池和重试处于同一个执行中。nginx 源站不产生这些步骤，所以不影响 `BL-NGX-NGX/1`。两者属于要覆盖的默认部署基线，这是实现语义的缺口。**后续批次 P0**（2027-01-01，用户裁决），排在 nginx、HAProxy 之后；组合安全证明才是 P1。**2027-01-02，用户裁决：纳入 [DELTA-D4 与 DELTA-D5](#delta-p0)** | SK-Q1、SK-Q3：`BL-NGX-NODE/1`、`BL-NGX-TOM/1` | DELTA | 随 D4、D5，尚未启动 |
| DELTA-O84 | nginx 静态文件源站的剩余覆盖：文件内容、范围请求、条件请求怎样决定响应，以及打开或发送文件失败。**P0**。**评审 B+（2027-01-02），F01、F02 已整改**（[报告](delta-o84.md)）：响应由请求与文件系统的结果决定（`NgxFile.reply`），头部的长度总与计划发送的内容相同（`NgxFile.reply_len`）；条件判断与 RFC 9110 参考语义只在四种情形不同（`NgxFileRfc.verdicts`，前提是两边对标签与日期的读取一致）；发送中文件变短或出错时响应不完整，连接不再使用（`NgxFileRun.mute_short`、`NgxFileRun.last_request`）。响应生成与部分写出之间的交互没有完全覆盖，不能断言真实程序的所有可达响应历史满足相同性质；`return 200` 源站同样如此。没有安全裁决 | SK-Q1、SK-Q3：`BL-HAP-NGX/1` | DELTA | 第 5 位，已整改 |
| DELTA-O90 | 计时器的时长与相互次序。[DELTA-D2-C2-A](delta-d2-c2-a.md#open) 的计时器没有时钟，设置以后随时可以触发，也可以永不触发，对可达性与存在性结论证据不足。**P0，限定范围实施**（2027-01-01，用户裁决）：统一的单调逻辑时间；设置时刻与期限；刷新、取消与重新设置；期限前不能超时触发；数据到达、关闭、到期与实际处理分开；不同计时器的期限关系；对应版本的默认值及适用条件；与无时钟执行的关系。到期与执行超时处理是两件事，期限的先后不自动等于处理的先后。不要求完整的调度器、时延的概率模型、精确的 CPU 时间或一般实时理论。与 D2-C2-B 同步建设，**在当前计时器范围内关闭**，未覆盖的上限由 DELTA-O93 承接（[报告](delta-d2-c2-b.md#clock)；`LifeTime.never_early`、`LifeTime.in_order`、`LifeTwo.late_answer`、`LifeOld.timeless`） | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 关闭（2027-01-02，用户评审，限当前计时器范围） |
| DELTA-O91 | D2-B 与 D2-C1 的实例（`TryTwo.retry_beside`、`ServeTwo.serve_beside`）在传输与观察的一层中是否存在。**P0，优先于 O90**（2027-01-01，用户裁决），验收要求是核对、给出关键时刻、判断旧结果去留，并且不放宽 O77 已修正的约束。**两个都存在**（[报告](delta-o91.md)）：对每个合法的到达时刻表都有对应的执行（`TcpOld.retry_there`、`TcpOld.serve_there`），重试规则没有改动。旧结论保留，解释收紧：其中失败的原因只能是路径失败，不能是源站关闭了缓存连接（`TcpWhen.must_cut`）。不要求全部旧执行都能进入 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 关闭（2027-01-02，评审为 A） |
| DELTA-O92 | 其余旧实例在最新模型（含 [DELTA-O93](delta-o93.md)、[DELTA-O95](delta-o95.md)）中的核对：`ServeTwo.may_end`，以及 `OuterTwo`、`ChunkTwo`、`RefuseTwo`、`PoolTwo` 中的实例。**P0**（2027-01-02，用户裁决）。**已关闭**（2027-01-02，评审 A−，O92-F01、F02 已整改；[报告](delta-o92.md)；`OldOne.one_kept`、`OldTwo`、`OldEnd.end_by_timer`、`OldEnd.not_by_keep`）：九个实例都保留，其中七个的条件更准确；撤回一条解释，即 `refused_by_origin` 中源站先关闭的次序立即可达 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 关闭（2027-01-02，用户裁决） |
| DELTA-O93 | 连接的时间与次数上限：延迟关闭的 30 秒总时间，客户端与上游连接的 1 小时与 1000 个请求上限，上游缓存的 32 条，达到上限以后的复用资格，以及与 worker 退出、重载的关系。**P0**（2027-01-02，用户裁决），不要求一般的实时系统理论。**在当前范围内关闭**，缓存连接的淘汰与选择由 DELTA-O95 承接（[报告](delta-o93.md)；`CapTime.count_dn`、`CapTime.old_dn`、`CapTime.old_up`、`CapTime.thirty`、`CapTwo.last_attempt`）。旧执行进入的充分条件见 `CapOld.old_enters`（[全部条件](delta-o93.md#old)），供 DELTA-O92 使用。改变配置的重载与 `keepalive_min_timeout` 大于 0 属于非默认配置，不在此项。由 [DELTA-D2-C2-B](delta-d2-c2-b.md#open) 登记 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 关闭（2027-01-02，评审为 A−） |
| DELTA-O94 | 静态文件源站接入多客户端的联合执行。已有的联合执行使用 `NgxChunk.body_step`，它要求分块正文格式错误时回答 400；静态文件源站若已先选定 301、403、404、405 或 500 的错误页，状态不变（`NgxFileTwo.page_405`）。由 [DELTA-O84](delta-o84.md#after) 登记。`BL-NGX-NGX/1` 的源站是 `return 200`，不受这一差别影响。**P0**（2027-01-02，用户裁决），分两步：**O94-A** 提供独立角色接口、执行状态与事实提取，不依赖具体代理，**关闭**（评审 A−，O94-A-F01 已整改；[报告](delta-o94-a.md)；`Service.Hosted`、`NgxFileRole.file_fits`，已建模的执行）；**O94-B** 在 D3 中与 HAProxy 的联合执行接通，验证共享身份和各自独立的处理记录。**补充验收**（2027-01-02，用户批准，[全文](delta-d2-final.md#rulings)）：传输、计时器、worker 生命周期、年龄与次数上限必须与静态文件处理处于同一次联合执行中；`keepalive_timeout` 参数化，75 秒基线的结论能够恢复，自带配置的 65 秒有具体联合执行，依赖数值关系的旧定理标注适用参数条件。接入时须注明 DELTA-O96 的覆盖限制。不为此建立新的部署组合。**关闭**（[DELTA-D3-B](delta-d3-b.md)；`HapFileWorld.jhist`、`HapFileFacts.read_owned`、`HapFileFacts.made_traced`、`HapFileTwo.shared_then_closed`），限于已建模的执行，没有安全结论 | SK-Q1、SK-Q3：`BL-HAP-NGX/1` | DELTA | O94-A 关闭（2027-01-02）；关闭（2027-01-02，O94-A、O94-B 评审均为 A−，已整改） |
| DELTA-O95 | 缓存连接的淘汰与选择规则。nginx 1.31.10 在缓存满时关闭最久未用的一条，取用时从最近归还的一条开始找；[DELTA-O93](delta-o93.md#upstream) 的模型没有规定这些，也没有记录次序。**P0**（2027-01-02，用户裁决），在 DELTA-O92 最终核对与 D2-FINAL 之前。**在当前范围内关闭**（[报告](delta-o95.md)）：每个 worker 一条队列，一步最多改变一个队列（`CacheWorld.line_step`、`CacheFacts.one_line`）；取用头部，队列为空时才新建（`CacheFacts.takes_head`）；已满时关闭最后一条，位置只给正在归还的连接（`CacheFacts.makes_room`、`CacheFacts.room_used`）；与年龄、次数、退出的共同作用（`CacheFacts.line_fit`、`CacheFacts.quit_line`）；默认容量 32 处的可达实例（`CacheTwo.full_cache`）。旧执行进入的充分条件见 `CacheOld.line_enters`，供 DELTA-O92 使用。模型的三项近似须在 D2-FINAL 汇总（[O95-F02](delta-o95.md#open)）。没有安全结论；只有单个源站地址与单个 `location` | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | DELTA | 关闭（2027-01-02，评审为 A−） |
| DELTA-O96 | 响应生成与部分写出之间的交互，适用于 nginx 的两个源站角色。当前模型尚未覆盖所有这类交互；相关定理仅适用于已建模执行，不能据此断言真实程序的所有可达响应历史均满足相同性质。它以前只写在各报告的局限中，由 [DELTA-D2-FINAL](delta-d2-final.md#grades) 登记为建模缺口，**P0**。既不说明发现了漏洞，也不能靠限定模型范围消除。完成条件：有独立依据说明不可达，或者写进源站的步骤 | SK-Q2、SK-Q3、SK-Q4：`BL-NGX-NGX/1`；SK-Q3：`BL-HAP-NGX/1` | DELTA | OPEN，暂缓（2027-01-02，用户裁决）。不阻塞 D3-A、O94-B 与已建模执行上的证明；nginx 默认配置 P0 完成与两条相关基线的全称 YES 以前必须解决。处理时间定在 D3-B 完成后、D3-FINAL 之前，单独处理（2027-01-02，用户在 D3-A 评审中裁决） |
| DELTA-O97 | HAProxy 边收边发的响应。模型在最终响应读完以后才转发，而程序可以先转发已收到的部分；这涉及响应读取、转发与连接生命周期之间的时序。由 [DELTA-D3-A](delta-d3-a.md#open) 登记。**P0**（2027-01-02，用户裁决）：D3-B 可以先按当前模型接入，D3-FINAL 以前必须完成覆盖审查，并明确它对目标基线全称结论的影响 | SK-Q1、SK-Q3：三个 HAProxy 基线 | DELTA | OPEN，D3-FINAL 之前 |
| SK-Q4-O1 | 客户端连接不满足 `Kept_down` 的历史，没有整链的 SD 2.1 结论。它是定理的前提，没有从基线推出。多客户端定理的 [`fa_down`](#fit) 是同一类前提，也是它对消息文本仅剩的前提。跨客户端归属已不需要它 | SK-Q3、SK-Q4：`BL-NGX-NGX/1` | SK | 未排期 |
| DELTA-O53 | nginx 之后，请求能否在响应结束后 300 秒仍未收完。可达就有了归属错误的执行，不可达就去掉机制模型中仅剩的一个原因 | SK-Q1、SK-Q3：`BL-NGX-NODE/1` | DELTA | 按用户裁决暂缓 |
| SK-Q1-O1 | 同一问题在 HAProxy 之后的情形。HAProxy 边收边发，DELTA-O53 的答案不能直接沿用 | SK-Q1、SK-Q3：`BL-HAP-NODE/1` | DELTA | 未排期 |
| SK-Q1-O2 | Node.js 连接上第一个请求迟到时会写 408。现有定理以“第一个请求及时到达”为前提，没有从两个代理的行为推出 | SK-Q1、SK-Q3：`BL-NGX-NODE/1`、`BL-HAP-NODE/1` | DELTA | 未排期 |
| SK-Q1-O3 | Node.js 与 Tomcat 的应用契约：允许应用使用哪些接口，例如协议升级、异步 servlet、自行管理连接。裁定之前都按未排除处理。Node.js 26.15.1 的提交也须固定 | SK-Q1、SK-Q3：四个 Node.js、Tomcat 基线 | SK | 未排期 |
| DELTA-O48 | Tomcat 的异步 servlet 由另一个线程结束响应，出错分派的先后没有建模，可能在最终响应之后再写内容 | SK-Q1、SK-Q3：`BL-NGX-TOM/1`、`BL-HAP-TOM/1` | DELTA | 未排期 |
| DELTA-O54 | HAProxy 写出的分块请求，包括尾部字段，llhttp 是否都接受 | SK-Q1、SK-Q3：`BL-HAP-NODE/1` | DELTA | 按用户裁决暂缓 |
| DELTA-O55 | 代理与 Node.js、Tomcat 的字节级联合执行。现有定理假设双方边界一致，也没有共同历史 | SK-Q1、SK-Q3：四个 Node.js、Tomcat 基线 | DELTA | 按用户裁决暂缓 |
| COV-18 | HAProxy 的超时响应与关闭没有步骤。首请求空闲的 408 若可达，就是归属错误的执行 | SK-Q1：`BL-HAP-NODE/1`、`BL-HAP-TOM/1` | DELTA | 未排期 |
| COV-29 | HAProxy 没有连接池模型，不能表达不同客户端先后使用一条上游连接。[DELTA-D3-A](delta-d3-a.md) 已给出：默认 `http-reuse safe` 的取用、归还、关闭、专用连接与重试，任意多个客户端（`HapPool.mstep`；实例 `HapPoolTwo.two_clients`）。规则是源码的人工转写，[近似](delta-d3-a.md#rules)使执行多于程序。没有安全结论；超时、HTTP/2 与异常生命周期仍归 COV-18、COV-32、COV-44 | SK-Q3：三个 HAProxy 基线 | DELTA | 当前范围内关闭（2027-01-02，评审 A−，F01、F02 已整改） |
| COV-32 | 客户端用 HTTP/2 访问 HAProxy，以及到 HTTP/1.1 的转换，没有模型 | SK-Q1：`BL-HAP-NODE/1`、`BL-HAP-TOM/1`；SK-Q3：三个 HAProxy 基线 | DELTA | 未排期 |
| COV-44 | 程序重载、退出与内存分配失败时的行为。它们可能在任意时刻截断请求或响应、关闭或更换连接，现有的无失步与归属证明没有说到这些执行。编号最初只为 HAProxy 接 nginx 登记，这里用于全部部署基线；nginx 一侧，**当前模型完成**（用户评审，2027-01-02；[DELTA-D2-C2-B](delta-d2-c2-b.md)，作代理与作源站都包括，没有安全结论；时间与次数上限归 DELTA-O93）；HAProxy 一侧仍为 OPEN | SK-Q1 至 SK-Q4：全部部署基线。不影响 SK-Q5 的 NO | DELTA | nginx 一侧当前模型完成；HAProxy 一侧 OPEN |
| SK-Q7-O1 | HTTP/1.1 的消息关联规则能否推出响应为哪个请求生成（`TRMade1.Made_in_turn`）、客户端把它用于哪个请求（`TRMade1.Used_as_filed`），以及两端计数一致。推不出时，须给出可以独立核对的端点责任 | SK-Q7：`BL-H1/1` | SK | 完成（2027-01-01 评审，[SK-Q7-T4](sk-q7-t4.md)）：次序与归档已由合规推出；计数一致除 S₀ 且客户端仅达到 MUST 级外由合规推出；其余给出四项条件：两项端点接口契约、一项来源解释假设、一项生成时机策略 |
| SK-Q6-O1 | 从规范义务推出合规执行是否满足条件定理，并判断现有见证是否合规。规范本身要求什么，由 [FS-S7](#fs-work) 给出，已完成。HSD-H3-C1 的裁决与见证对 `BL-H3/1` 各行的影响也在这里判断 | SK-Q6、SK-Q7：`BL-H2/1`、`BL-H3/1` | SK | 不等待 FS。HTTP/2 部分已推进（[SK-Q7-T15](sk-q7-t15.md)，2027-01-01 评审通过）：按流归档与发送时刻由合规推出，剩余部分拆成三项端点责任；条件定理中的来源解释能否由规范推出，转由 SK-Q7-O2 承接。HTTP/3 部分已完成（[SK-Q7-T31](sk-q7-t31.md)，2027-01-01 评审通过）：判定与前缀保持由合规加完成义务推出，剩余部分拆成三项端点责任，来源解释转由 SK-Q7-O3 承接 |
| SK-Q7-O2 | HTTP/2 响应实例的来源（D9 的 R-实例，`SKH2Duty.Label_by`）与绑定时机。无条件 YES 需要证明目标域全部执行满足判据，或由正式的协议义务推出足够的安全条件（客户端使用 `Uses_stream` 仍是应用契约，来源登记与实际行为的对应尚需说明）。无条件 NO 需要一条具有独立行为依据、符合目标解释与合规等级的违反执行，不要求 RFC 逐字描述 | SK-Q7：`BL-H2/1` | SK；解释的正式分类由用户裁决 | S2-A 已评审（2027-01-01）。S2-B 已评审（[SK-Q7-T25](sk-q7-t25.md)，2027-01-01），S2-A、S2-B 闭合：绑定时机的差异来自执行模型，不来自协议，按停止条件不再扩展。剩余：来源解释与客户端使用仍是端点责任；执行域外的缺口经 [SK-Q7-T41](sk-q7-t41.md#gaps) 审计：**OPEN，由 SK-Q7-E 继续**（[承接阶段](sk-q7-t48.md#uncovered)）。推送的条件保证见 [SK-Q7-T52](sk-q7-t52.md)（已评审）、[SK-Q7-T62](sk-q7-t62.md)（已评审）与 HTTP/3 的 [SK-Q7-T72](sk-q7-t72.md)（已评审，E2-A 闭合）；普通 CONNECT 有安全实例，完整对应未证明，扩展 CONNECT 未覆盖；0-RTT 的 TLS 对应未证明。缓存复用的初步裁定见 SK-Q7-O4，完整证明由 E3 承接 |
| SK-Q7-O3 | HTTP/3 响应的来源登记（D9 的 R-实例，`HXMade3.Own_stream`）、客户端使用（D10，Policy）与绑定时机。无条件 YES 需要证明目标域全部执行满足判据，或由正式的协议义务推出足够的安全条件；无条件 NO 需要一条具有独立行为依据、符合目标解释与合规等级的违反执行。现有三条见证都只说明登记与绑定在执行模型中是自由的，唯一有条文依据的提前作答在 SD 2.2 下不是失步 | SK-Q7：`BL-H3/1` | SK；解释的正式分类由用户裁决 | S3-A 已评审（[SK-Q7-T31](sk-q7-t31.md)，2027-01-01），S3-A 闭合，不安排 S3-B：按 S2-B 的经验不再扩展元理论。剩余：来源解释与客户端使用仍是端点责任；执行域外的缺口经 [SK-Q7-T41](sk-q7-t41.md#gaps) 审计：**OPEN，由 SK-Q7-E 继续**（[承接阶段](sk-q7-t48.md#uncovered)）。推送：执行层条件保证见 [SK-Q7-T72](sk-q7-t72.md)（候选接口，E2-A 闭合），服务器层与登记存在性见 [SK-Q7-T82](sk-q7-t82.md)（候选接口，整改后闭合），满足当前候选服务器责任的登记只在 `AnswerAfter` 的连接上存在，这一限制对 SD 2.2 的事务安全未证明是必要的，由 E2-C 在 `Opened` 下重新核对；普通 CONNECT 的完整对应未证明，扩展 CONNECT 未覆盖；0-RTT 的 TLS 对应未证明，另缺沿用非零动态表容量的情形（HFX-O5）。缓存复用的初步裁定见 SK-Q7-O4，完整证明由 E3 承接 |
| SK-Q7-O4 | 客户端收到 304 之后使用先前存储的内容，是否计作三个基线的 `SD-2.2` 违反。RFC 9111 §4.3.3、§4.3.4 规定了这一过程，HTTP/2 的实例在 SD 2.2 下是 `Viol`（`SKH2Reach.held2_viol`），而冻结的直连判据没有表达复用的授权 | SK-Q7：`BL-H1/1`、`BL-H2/1`、`BL-H3/1` | 用户裁定 | 初步裁定闭合（2027-01-01，[裁定](sk-q7-t41.md#cache)）：见证与 `Viol` 判定保留，不计作协议的 NO。缓存复用仍在目标域内，授权复用的完整证明由 SK-Q7-E3 承接。合法的缓存复用登记为 SD 的潜在误报（FS-SD-I6），不启动 SD 2.3。没有独立授权的跨请求使用不在豁免之内。**CLOSED（用户评审，2027-01-02，[SK-Q7-E3-A](sk-q7-e3-a.md)）**：经过授权的存储表示复用，不登记为再次取用线路字节，不计作协议层的 NO。`held2_viol` 的历史判定与 `SKReuseEx.held_twice` 保留为负面对照，冻结的判据不变，目标域内的完整证明仍由 SK-Q7-E3 承担 |
| SK-Q7-O5 | HTTP/2 推送在 SD 2.2 中的适用性。合规连接中没有承诺，登记规则与事实提取不认被承诺的请求，按规范使用推送内容因此写不出来（`SKH2Push.conf_no_promise`、`SKH2PushDuty.no_old_take`、`SKH2PushDuty.old_wrong`）。抽象核心足够（`SKH2PushDuty.push_exact`） | SK-Q7：`BL-H2/1` | FS 承接（FS-VI-A，SD 2.3 候选评估） | OPEN，P0。R1、R2 批准，R3 裁定为承诺先于响应的发送（[裁决](sk-q7-t52.md#fs)，2027-01-01）。正式发布之前，结论须注明使用候选事实提取 |
| SK-Q7-O6 | 最终事务归属与全过程归属的保证差异。`Trusted_of` 的来源部分要求内容用于创建它的那个事务，不要求内容也写在该事务的流上；`SKH2Push23Ex.gap23` 满足全部正式规则，每个前缀 `Trusted_of`，但服务器与客户端都没有按流处理 | SK-Q7：`BL-H2/1` | SK，由 SK-Q7-E3 研究授权复用时复用 | OPEN（2027-01-02 用户登记，[说明](sk-q7-e1-c.md#o6)）。不阻塞 E1-C，不计作 NO，不修改 SD 2.3；没有证明它会造成独立的现实损害 |
| SK-Q7-O7-A | 缓存失效后的时序一致性保证，客户端发起的请求：明确失效之后，何种次序条件能保证不再使用失效之前的内容。RFC 9111 §4.4 没有规定验证请求须在何时发出 | SK-Q7：`BL-H1/1`、`BL-H2/1`、`BL-H3/1` | SK，由 SK-Q7-E3-C 完成 | CLOSED（2027-01-02，用户评审）。`SKCacheGrant.read_after_write`，前提见 [E3-C 第四节](sk-q7-e3-c.md)。只在协议层陈述，不计作 HTTP 失步的 NO |
| SK-Q7-O7-B | 推送响应的写后保证：推送没有请求发出时刻提供的下界，哪些独立的验证与时间事实足以恢复写后内容保证；或者证明在明确的信息与信任假设下证据不足，并说明缺少什么事实 | SK-Q7：`BL-H2/1`、`BL-H3/1` | SK，由 SK-Q7-E3-C2（T140）承接 | CLOSED（2027-01-02，用户评审），O7 整体闭合。只研究协议层，没有禁用推送或取消推送复用。[E3-C2 第八节](sk-q7-e3-c2.md)：三项充分条件为 `SKCutLink.push_after_write`、`SKCutLink.asked_after_write`、`SKPartDate.making_after`；指定观察下的证据不足为 `SKPushWriteEx.no_telling`，适用条件见该节，不推广到所有客户端；所缺的事实是推送响应的生成时刻相对于写入的下界 |
| SK-Q7-O8 | HTTP/1.1 中没有读完的响应，已收到的内容是否为该请求产生。当前的事实提取只为完整读出的响应登记取用，所以 `Trusted_of` 不能普遍推出未完成响应的来源（`SKCutOneEx.cut_unturned`）。没有证明 SD 2.3 存在漏判，也没有实际使用了错误归属内容的缓存历史。目前以 `SKCutLink.Turned` 为显式条件，两端合规并遵守端点契约时成立（`SKCutOne.cut1_duty`） | SK-Q7：`BL-H1/1` | SK，由 SK-Q7-E3-C3（T142 至 T146）承接 | **CLOSED**（2027-01-02，用户评审）：正式判据的覆盖边界，已有补充安全保证（[SK-Q7-E3-C3](sk-q7-e3-c3.md)）。已有端点契约推出 `Turned`（`SKTurn.turned_server`），没有新的工程责任；错误使用只在服务器违反契约时出现（`SKTurnEx.mended_wrong`）；登记到 SD 2.1 的 `part_side` 后可以裁决（`SKPartSide.side_use`）。不启动 SD 2.4，长期保留[引用规则](#sd23) |
| FS-SD-I6 | 合法缓存复用在 SD 中的表达与潜在误报，按用户评审（2027-01-02）拆分。**I6-A**：合法复用是否必须改变 SD 的抽象核心。**I6-B**：304 的旧登记是否忠实。**I6-C**：三个版本的复用事实提取对应。**I6-D**：授权、失效、部分响应与复用历史的一致性 | SK-Q7：`BL-H1/1`、`BL-H2/1`、`BL-H3/1` | SK，由 SK-Q7-E3 承接；暂不要求 FS 启动新的轮次 | 部分解决（[SK-Q7-E3-A](sk-q7-e3-a.md)）。I6-A CLOSED，当前不需要；I6-B CLOSED，当前实例已回答；I6-C CLOSED，由 [SK-Q7-E3-B](sk-q7-e3-b.md) 完成；HTTP/3 迁移到检查流末尾的提取接口，以及流末尾与缓存登记、使用的先后，是附加整改（SK-Q7-F44，P0），证明由 E3-C2 的 T132 完成，CLOSED（用户评审，2027-01-02）。I6-D 拆为三项（用户评审，2027-01-02）：**I6-D1** 完整动态授权对应，CLOSED；**I6-D2** 验证历史与交付对应，CLOSED，限于已建模的单请求许可与交付；**I6-D3** 部分响应与范围合并，SK 证明义务 CLOSED，FS 对应待完成（FS-S13 至 FS-S15，P0）。D1、D2 由 [SK-Q7-E3-C](sk-q7-e3-c.md) 完成；D3 的静态与缓存层结论已完成；中断响应与强标签合并在三个版本连接上的对应由 [SK-Q7-E3-C2](sk-q7-e3-c2.md) 完成；中断的多部分响应与日期验证器进入缓存历史由 [SK-Q7-E3-C3](sk-q7-e3-c3.md) 完成 |
| FS-S13 | 中断的多部分响应：HF 的正式存储语义覆盖相应的历史，并建立与 SK 定理（`SKHistRun.Cut_bit`）的对应。来自 FS-SD-I6-D3 | SK-Q7：`BL-H1/1`、`BL-H2/1`、`BL-H3/1` | FS | OPEN，P0，未启动。不阻塞 SK-Q7-E4，最终协议层 P0 验收时必须核销 |
| FS-S14 | 合并后的媒体类型：明确多部分封装类型（`multipart/byteranges`）与资源表示类型的区别。来自 FS-SD-I6-D3 | SK-Q7：`BL-H1/1`、`BL-H2/1`、`BL-H3/1` | FS | OPEN，P0，未启动。同上 |
| FS-S15 | 日期验证证据：审定 RFC 9110 §8.8.2.2 与 RFC 9111 §3.2、§4.3.4 的解释，区分字段更新与历史验证依据，建立与 `SKHistRun.Date_link` 的正式接口对应。来自 FS-SD-I6-D3 | SK-Q7：`BL-H1/1`、`BL-H2/1`、`BL-H3/1` | FS | OPEN，P0，未启动。同上 |
| FS-S7 | SK-Q6-O1 的规范部分：规范是否要求响应内容确实为同一条流上的请求生成，是否要求客户端按该流对应的请求使用响应。候选见 [FS-I-A](fs-i-a.md#assoc) | SK-Q6：`BL-H2/1`、`BL-H3/1` | FS | 分类已裁决（[D9、D10](fs-i-a.md#rulings)）；HTTP/2 部分已由 [FS-II](fs-ii.md) 交付并闭合（2027-01-01），HTTP/3 部分由 [FS-III-B](fs-iii-b.md) 交付并闭合（2027-01-01）。**规范分类与接口交付均已完成**，不再是任何一行的等待项；协议保证能否成立由 SK-Q6-O1 承接 |
| HSD-H3-C1 | 服务器读到请求之前就响应是否合规。合规则给出 NO 的候选。规范解释的候选见 [FS-I-A](fs-i-a.md#h3) | SK-Q6：`BL-H3/1` | SK | 已裁决（[D8](fs-i-a.md#rulings)）：零字节作答为 Unresolved，至少一个字节为 Admissible。判断所需的合规定义与见证由 [FS-III-A](fs-iii-a.md) 给出，已闭合（2027-01-01）。**解释裁决已完成**，裁决与见证继续保留；见证对 SK-Q6、SK-Q7 是否适用由 SK-Q6-O1 承接 |
| HS-F387 | HTTP/2 两个形式化执行域的对应。合规域上的结论需要它才能移到来源层 | SK-Q6：`BL-H2/1` | FS | 评审通过，闭合（2027-01-01）：[FS-II](fs-ii.md#hsf387)（`FSH2Dom.exact_any`、`FSH2Src.move_domain`），引用时写明三项限定 |

- **IV-O606**（nginx 的 C 程序与模型步骤对应）是 P2，暂停。它决定结论能否说到程序，不是上表各行的首要义务。其他实现的源码对应同样处理。
- 各报告中其余的编号继续有效。它们成为某一行的首要障碍时，再加入上表。
- FS 已冻结并转入按需维护（2027-01-01），只承接已经写明会影响裁决的表达或解释缺口，条件见 [`fs-final.md`](fs-final.md#restart)。用户 2027-01-01 恢复定向维护，启动 FS-VI 处理推送与 SD 2.3（[FS-VI-A](fs-vi-a.md)、[FS-VI-B](fs-vi-b.md)、[FS-VI-C](fs-vi-c.md)）。FS-VI 已于 2027-01-02 闭合，FS 恢复按需维护，不启动 FS-VII。

<a id="pending"></a>
### 待验收证据

下列结果在首版核对时没有合入 `main`，**不计入总裁决**。合入后由对应的 PR 更新上面各表。

| PR 与提交 | 报告的内容 | 可能影响 | 报告自己列出的缺口 |
| --- | --- | --- | --- |
| （没有） | | | |

<a id="revisions"></a>
### 修订记录

| 基线 | 与以前的差别 | 依据 | 旧证据 |
| --- | --- | --- | --- |
| `BL-NGX-NGX/1` | 以前 SK-Q2 只到第一条上游连接，SK-Q4 只看单个严格客户端，SK-Q3 另看多客户端。现在三个问题共用全部可达执行 | [DELTA01](delta-i.md#delta01)；默认配置下连接缓存[可跨客户端](delta-iii-a.md) | 按原陈述计为限定域证据，对应关系见[上文](#shared) |
| `BL-HAP-NGX/1` | 判据由 SD 2.0 改为 SD 2.1；执行集合以 IV-XIV-A 的目标为基础，并把它登记为覆盖边界的重载、退出与内存分配失败（COV-44）明确计入目标 | [IV1016](iv-xiv-a.md#iv1016) 与 [IV1025](iv-xiv-a.md#iv1025) 的裁决 | SD 2.0 的结论不自动迁移；SD 2.1 用 [DELTA-IV-C](delta-iv-c.md) |
| `BL-NGX-NODE/1`、`BL-NGX-TOM/1`、`BL-HAP-NODE/1`、`BL-HAP-TOM/1` | 以前合为一个问题，只看一条上游连接。现在分别裁决，并包括多客户端 | [DELTA-IV-Q1](delta-iv-q1.md) 的版本与配置 | 机制模型的定理计为限定域证据 |
| `BL-H2/1`、`BL-H3/1` 与两条 `ANY` 基线 | 把“合规是否保证”与“观察是否足够”分开 | [执行域审计](hs-domain-audit-v1.md)、[HS690](hs-vi-d-sum-v1.md) | HS690 的否定结论只用于 `ANY` 基线 |
| `BL-H1/1` | 没有差别，只作登记 | [HSD-F05](hs-domain-f05-v1.md) | 原裁决、规范解释与限定全部保留 |
| `BL-H1/1`、`BL-H2/1`、`BL-H3/1` | 执行集合与规范解释不变。新增判据 `SD-2.2`，登记 SK-Q7 的三行 | SD 2.2 为当前正式版本；用户 2027-01-01 的任务指示 | 原有各行保持原判据与裁决；引用旧证据按[迁移规则](#sd22) |

### 三条支线怎样使用本节

| 支线 | 职责 |
| --- | --- |
| SK | 维护问题、组合证明与总裁决 |
| DELTA | 给出实现行为、联合历史与必要的事实对应 |
| FS | 维护 HF 与 SD，承接已写明影响裁决的表达或解释缺口 |

研究 PR 按[任务登记](../CONTRIBUTING.md#任务登记)同步更新本节。验收看它消除了哪条义务，或新增了哪项能够决定裁决的证据。工作状态只记录安排，恢复哪些工作由项目负责人决定。

## 核心目标

> 建立具有现实解释能力的 HTTP Desync 形式化安全定义，在统一的 HTTP 协议与通信执行语义上，研究协议本身以及具体实现组合能够提供哪些安全保证，并以经过验证的语义差异解释实现行为与协议保证之间的关系。

项目的产出是关于 HTTP Desync 的现实安全知识，形式化方法用来保证这些知识可靠。**优先扩大能够得到可靠安全结论的现实行为范围，其次提高这些结论的形式化可信度。**

**HF 和 SD 是形式化基础，差分语义是研究方法，HTTP 安全知识是最终产品。** 形式化基础包括 HTTP 协议语义（HF）、通信执行语义（HF-X）与安全定义（SD）。具体实现通过与标准语义的差异接入，见[语义差分](semantic-delta.md)。

**失步的判据。** 参与方已作出的消息分界、协议状态、事务身份或归属解释，能否同时符合这次通信中实际发生的因果关系？只有内容或授权错误时，另行检查完整性。事实没有记录、对应尚未证明时，结论保持开放。

[SD 2.3](sd2-3.md) 是当前正式版本（2027-01-02 批准发布）。SD 1.0、[SD 2.0](sd2-freeze.md)、[SD 2.1](sd2-1-release.md)、[SD 2.2](sd2-2.md) 为历史冻结，不启动 SD 3.0。SD 2.0 至 SD 2.3 的五项核心与独立失步定义相同，从执行中读出的事实不同：SD 2.1 分别登记响应的生成来源、代理的取材与客户端的使用；SD 2.2 在此之上修正了 HTTP/1.1 响应的结束位置与 HTTP/3 请求的开始；SD 2.3 再加入服务器推送，并给出可以引用安全结论的证据条件。下文标明 SD 2.1 的裁决保持原归属，引用到 SD 2.2 时按[迁移条件](sd2-2.md)逐条证明，引用到 SD 2.3 时再按 [SD 2.3 的历史兼容范围](sd2-3.md)核对。各版本的裁决分别登记，SD 2.0 的裁决不自动成为 SD 2.1 的裁决。

### 三个核心命题

| 命题 | 研究问题 | 优先级 |
| --- | --- | --- |
| A　协议安全性 | HTTP 协议本身能够提供哪些安全保证？ | P0，现由 [SK-Q7](#q7) 承担 |
| B　实现语义对应 | 真实程序是否严格符合差分模型？ | P2，按需提升 |
| C　实现组合安全性 | 不同实现的语义组合是否满足 SD？ | P1；所需的默认配置差分语义为 P0，由 DELTA 推进 |

**当前的研究优先级**（用户 2027-01-01 确定）：

| 优先级 | 研究内容 | 负责 |
| --- | --- | --- |
| P0 | HTTP 协议安全保证与条件保证（SK-Q7）。[部分完成](sk-q7-t48.md)，限定域已闭合，正按 [SK-Q7-E](#q7e) 补齐目标域；完成之前不转入 P1 的实现组合 | SK |
| P0 | 默认配置的差分语义及必要的事实提取，次序与要求见[默认配置批次](#delta-p0) | DELTA |
| P1 | 具体实现组合的安全证明，包括原规划的 NGX-SAFE-1 | 后续 SK |
| P2 | 严格的程序级对应证明 | 暂缓 |
| 维护 | RFC 形式化语义与 SD 2.3 | FS |

SK 与 DELTA 独立推进，不需要交叉验收。

三个命题可以分别推进。命题 B 可以只完成一部分；命题 C 在写明实现对应假设之后，可以先于 B 得出结论。

记 $H$ 为标准语义， $\mathrm{Viol}$ 为安全定义判定的违反， $H\oplus\Delta_I$ 为实现 $I$ 的差分模型。 $\oplus$ 目前是建模思路，没有一般定义。

**命题 A（协议安全性，SK）。** 若无条件的形式不成立，就寻找附加条件 $C$。 $C$ 必须有独立于安全定义的依据，不能由“没有违反”反推。

```math
\forall e\in\mathrm{Exec}(H),\quad C(e)\Rightarrow\neg\mathrm{Viol}(e)
```

**命题 B（实现语义对应，DELTA 与 REF）。** 实现的相关执行都被差分模型覆盖，并且安全观察如实保留。

```math
\mathrm{Sem}(I)\preceq H\oplus\Delta_I
```

**命题 C（实现组合安全性，SK）。** 对给定的实现组合，研究它是否成立，以及成立所需的条件。不要求有判定任意组合的统一算法。

```math
\forall e\in\mathrm{Exec}(H_{I_1}\parallel\cdots\parallel H_{I_n}),\quad\neg\mathrm{Viol}(e)
```

命题 A 与 C 说的是“没有违反”，不包括“通信已经完成”。命题 B 说的是语义对应与观察保留，本身不要求实现安全。安全定义与独立安全事实之间的对应，是每项安全结论的前提：只证明“没有判为违反”，不能说明定义没有漏判。各命题哪些已证、哪些开放，见[三个命题的现状](semantic-delta.md#三个命题的现状)。

### 实现对应的证据

差分语义可以依据强弱不同的证据建立，模型层的证明一律同样严格。

| 实现 | 可接受的依据 |
| --- | --- |
| nginx | 源码审查、已有的 C 级证明、行为验证 |
| HAProxy | 源码审查、局部程序证明、行为验证 |
| Node.js | 源码审查、解析器语义分析、行为验证 |
| Tomcat | Java 源码审查、行为验证 |
| 闭源实现 | 官方文档、可观察行为与明确写出的外部假设 |

行为验证只核对实现的正常行为与模型是否一致，不复现走私，见[研究范围](../CONTRIBUTING.md#研究范围)。

**底线：可以假设程序按某种机制运行，不能直接假设这个机制满足正在研究的安全性质。** 例如，可以假设缓冲区的生命周期与读写规则，再由它们证明事务归属正确。如果直接假设代理总把响应交给正确的请求，关于响应归属的证明就没有研究价值。

每项结论这样写明它的依据：根据指定版本的源码分析建立差分语义，在列出的实现假设与配置范围内，证明该组合满足指定版本的 SD。

### 研究重点

研究与验收按安全问题组织，分为三条支线。

| 支线 | 核心职责 | 主要交付物 |
| --- | --- | --- |
| **SK**　安全知识 | 研究协议与实现组合的安全性质 | 安全定理、成立条件、适用范围及安全解释 |
| **DELTA**　差分语义 | 建立真实实现的差分语义 | 有源码依据、能够参与组合分析的模型 |
| **FS**　形式化基础 | 维护 HTTP 形式化语义与 SD 定义 | 稳定、准确的形式化基础 |

```mermaid
flowchart LR
    S["源码与技术文档"] --> D["DELTA 差分建模"]
    D --> K["SK 安全知识研究"]
    K --> R["安全结论"]
    K -->|"提出具体证明需求"| D
    F["FS 形式化基础"] --> D
    F --> K
```

**证明需求主要由 SK 决定。** DELTA 可以主动建立不同实现的差分语义，但不必为每个新模型提前完成所有可能用到的证明。FS 已完成主动补全并冻结（2027-01-01），转入按需维护：HF 与 [SD 2.3](sd2-3.md) 是稳定的研究基础，重新启动的条件见 [`fs-final.md`](fs-final.md#restart)。2027-01-01 曾为推送恢复定向维护，FS-VI 已闭合。其他支持理论按需维护。

已有的研究线按下表归入三条支线。已有的理论、证明、裁决与冻结范围全部保留。

| 已有研究线 | 归属 |
| --- | --- |
| HS，以及 IV、DELTA 的组合安全证明 | SK |
| DELTA 与 IV 的差分模型，以及 SK 要求的支撑证明 | DELTA |
| HF、HF-X、SD | FS |

#### 分层与数学依赖

研究管理可以合并，数学依赖仍然分开。每份模型和证明写明自己属于哪一层，下层不引用上层的结论。

| 层次 | 内容 | 支线 | 现有位置 |
| --- | --- | --- | --- |
| 实现语义 | nginx、HAProxy、Node.js、Tomcat 各自独立的差分语义 | DELTA | `implementations/models/` 中各实现的目录 |
| 组合语义 | 组件之间的通信、连接管理与联合执行 | DELTA | `implementations/models/joint/`、`implementations/lifecycle/`、`implementations/pair/` |
| 安全证明 | 接入 SD，证明安全性质及其成立条件 | SK | `implementations/models/attribution/`、`implementations/pair/`、`implementations/lifecycle/` |
| 实现依据 | 源码审查、已有程序证明、行为验证与明确写出的假设 | DELTA | `implementations/nginx/`、`implementations/haproxy/`、各阶段报告 |

实现依据支撑实现语义，不参与模型层的推导，它的假设随安全结论一起列出。有两条约束：

- **单个实现的语义不依赖与谁组合。** nginx 的源站模型独立于上游代理是谁。
- **模型不替定理排除执行。** 不能为了某个组合安全定理，预先从差分语义中去掉不满足结论的执行。定理需要的限制写成定理的前提。

现有目录是按阶段形成的，有的同时放着两层的内容，表中只标主要位置。

#### 从安全问题出发

先提出值得回答的安全问题，再决定需要建立哪些差分语义。每个问题按六步推进。

1. 提出有现实意义的 HTTP 安全问题。
2. 引用[统一登记](#统一目标与总裁决)中的基线与判据。基线不存在时先登记，写明软件、版本、配置与外部契约。
3. 补充回答该问题需要的差分语义。
4. 使用 HF 与 SD 建立数学命题并完成证明。
5. 解释结论的现实意义、适用条件和证据边界。
6. 发现形式化基础确有缺口时，交给 FS 修正。

第 1、2、4、5 步由 SK 主导，第 3 步由 DELTA 承担，第 6 步由 SK 或 DELTA 提出需求，FS 负责修正与复核。协议问题引用协议基线，通常不需要第 3 步。

#### 五类成果

| 成果 | 回答的问题 |
| --- | --- |
| 协议安全定理 | 标准究竟保证了什么？ |
| 实现组合安全定理 | 特定实现的组合能够保证什么？ |
| 一般安全条件 | 哪些安全要求可以跨实现复用？ |
| 安全性质之间的关系 | 哪些性质相互独立，哪些充分或必要？ |
| 可观察性与证据边界 | 哪些安全结论需要额外的内部证据？ |

新增差分模型、辅助引理、接口迁移和源码证明都是支撑这些成果的工作，登记时写明它服务于哪个安全问题。

#### 哪些证明值得投入

三种证明工作分开登记，优先级不同。

| 工作 | 举例 | 优先级 |
| --- | --- | --- |
| 协议的安全性质 | 证明合规通信在写明的条件下没有失步 | P0 |
| 差分语义上的安全性质 | 证明代理与源站的组合满足 SD | P1 |
| 差分语义与 SD 接口的对应 | 证明模型中的实际取材被 SD 登记覆盖 | 按需 |
| 源码与差分语义的一致性 | 证明 nginx 的 C 程序严格符合函数模型 | P2，暂停 |

启动一项证明之前，先回答一个问题：

> **如果这条定理永远没有被证明，我们会失去哪一项有价值的 HTTP 安全知识？**

给不出具体答案就暂缓。

| 证明的作用 | 处理 |
| --- | --- |
| 直接决定一个组合安全结论能否成立 | 优先 |
| 把已有结论推广到多个不同实现 | 优先 |
| 只减少可信假设的数量 | 暂缓 |
| 只进一步完善已经够用的模型 | 暂缓 |
| 只让理论体系更加完整 | 暂缓 |

下面的比例是常态下的投入建议。它不恢复任何已暂停的工作，恢复与次序由项目负责人决定。

| 研究工作 | 建议投入 |
| --- | ---: |
| SK 安全知识研究与证明 | 50% |
| DELTA 新增实现与行为建模 | 35% |
| DELTA 支撑具体安全结论的证明 | 10% |
| FS 基础维护 | 5% |
| 独立的源码一致性证明 | 0%，按需重启 |

#### 差分语义的首次交付

仓库可以有大量尚未经过完整证明的差分语义，安全定理仍保持严格的数学证明标准。新增一个实现的差分语义时，首次交付按下表验收。

| 验收项目 | 是否必须 |
| --- | --- |
| 固定软件版本与配置 | 必须 |
| 差异有明确的源码或文档依据 | 必须 |
| 明确复用和替换了哪些标准语义 | 必须 |
| 能够构造有效执行，排除空真 | 必须 |
| 能够参与后续组合安全分析 | 必须 |
| 明确未覆盖行为及可信假设 | 必须 |
| 完整的 SD 安全证明 | 按 SK 需求 |
| 消除所有执行域限制 | 按 SK 需求 |
| 所有辅助不变量的证明 | 按 SK 需求 |
| 源代码级形式化对应 | 默认不做 |

**底线不变：** 可以假设具体的程序机制，不能把待证明的安全性质直接写进模型假设，见[实现对应的证据](#实现对应的证据)。

<a id="delta-p0"></a>
#### DELTA 的默认配置批次

用户 2027-01-02 裁决：**DELTA 全面采用 [SD 2.3](sd2-3.md) 作为当前语义接口基准，P0 集中于不同实现的差分语义建设。** 安全性质的发现与证明归 SK，定义与公共接口归 FS。

| 任务 | 内容 | 优先级与次序 |
| --- | --- | --- |
| [DELTA-23-A](delta-23-a.md) | SD 2.3 接口适配与历史义务整理 | P0，已交付，待评审 |
| DELTA-D3-B | HAProxy 与 nginx 静态文件源站的联合执行，含 DELTA-O94-B | P0，评审 A−，整改后通过，尚未合入（[PR 1159](https://github.com/tut1vog/fv-http/pull/1159)） |
| DELTA-O96 | nginx 源站响应生成与写出的语义覆盖 | P0，进入处理阶段，D3-FINAL 之前 |
| DELTA-O97 | HAProxy 边收边发的响应，含写出正文的逐字节来源；不要求证明安全性质 | P0，正式立项，D3-FINAL 之前 |
| DELTA-O98 | 公共客户端语义，一套模型供两种代理复用 | P0，尚未启动 |
| DELTA-D3-FINAL | HAProxy 首批差分语义的覆盖审查 | P0 |
| DELTA-D4 | Node.js 26.15.1 源站 | P0，尚未启动，可与 D5 并行 |
| DELTA-D5 | Tomcat 11.0.30 源站 | P0，尚未启动，可与 D4 并行 |
| DELTA-D6 | 六种部署组合的统一交付与覆盖审查 | P0 |
| DELTA-D7 | HTTP/2 实现语义及跨版本转换 | 后续批次 |

**六种组合由哪个任务交付**

| 代理 | nginx 源站 | Node.js 源站 | Tomcat 源站 |
| --- | --- | --- | --- |
| nginx | D2，剩余 DELTA-O96 | D4 | D5 |
| HAProxy | D3 | D4 | D5 |

**D3-B 的要求。** 不要求证明响应边界一致或事务归属安全。

1. HAProxy 与静态文件源站处于同一次联合执行。
2. 双方共享连接身份，各自独立解析与处理。
3. 保留客户端、上游尝试、源站请求之间的身份关系。
4. 复用 D3-A 的连接池不变量。
5. 给出多个客户端共享上游连接的非空实例。
6. 接入传输、计时器、worker、连接上限，以及 65 秒的 `keepalive_timeout`。
7. 列出可以提供给 SD 2.3 的事实、缺失的事实与接口限制。

**D4 与 D5 的要求。** 各自建立独立的源站角色，优先复用 IV 已有的角色模型、函数合同与处理规则。下列各项都必须：请求解析与消费；请求正文与拒绝语义；应用处理与响应生成；提前响应与剩余正文的处理；响应写出与中止；连接复用与关闭；超时与生命周期；独立的事务身份与字节来源；SD 2.3 所需事实的提取；与两种代理分别组合。无失步的安全证明归 SK。

**已有义务的安排**

| 义务 | 安排 |
| --- | --- |
| DELTA-O73-A | 保留成果，按原评审整改 |
| DELTA-O73-B | 取消 DELTA 排期，安全证明移交 SK |
| DELTA-O66-B、O70、O72-B | 安全证明归 SK，事实提取归 DELTA，见[义务表](#obligations) |
| DELTA-O41、O42 | 按实现语义的准确性与事实提取的需要处理 |
| DELTA-O83 | 纳入 D4 与 D5 |
| DELTA-O94-B | 纳入 D3-B |
| DELTA-O96 | P0，进入处理阶段 |
| DELTA-O97 | P0，D3-FINAL 之前处理 |
| DELTA-O69 | 纳入后续跨版本扩域 D7 |
| SD 2.3 的多客户端接口 | 移交 FS，登记为 FS-S16-O1 |

<a id="delta-standard"></a>
#### DELTA 的统一交付标准

每种部署组合按下表验收。六种组合全部达到要求，即可宣布本批 DELTA P0 完成；**安全裁决可以全部仍为 OPEN**。

| 编号 | 要求 |
| --- | --- |
| 1 | 软件版本与默认配置明确 |
| 2 | 与 RFC 语义的差异明确 |
| 3 | 实现行为有源码或文档依据 |
| 4 | 双方能够独立演进，并组成联合执行 |
| 5 | 至少有一个有效的非空联合执行 |
| 6 | 支持多个客户端与连接的生命周期 |
| 7 | SD 2.3 所需的事实能够提取，缺口逐项登记 |
| 8 | 模型遗漏的行为、额外的行为与可信前提分别列出 |

第 7 项按下面的清单逐行回答“可提取”“确定没有”或“执行中没有说明”，并给出字段或读取定义。nginx 的答案见 [DELTA-23-A](delta-23-a.md#map)。

- 客户端声明、代理解析、源站读取三种身份各自的编号与起点；不能只保存换算以后的结果。
- 双方各自的消息边界，包括只写出一部分、中止与关闭。
- 每个响应字节为哪个请求生成，或由代理自己产生。
- 每次上游尝试替哪个客户端的哪个请求发送，失败与重试的尝试分别保留。
- 客户端得到的每个字节取自哪个上游字节；“没有取材”与“不知道”分开。
- 客户端把每个字节用于哪个请求，包括没有读完的响应。
- 请求没有到齐就回答时的先后次序。

SD 2.3 还没有正式入口的部分（FS-S16），DELTA 照样保留事实，注明接口限制，不等待 FS，也不自行定义替代的判据。

**进度指标**是实现覆盖的数量、语义覆盖的程度、联合执行的能力与事实提取的完整性，不是安全定理的数量。

### 安全问题与编号

下表只说明每个编号问什么、对应哪些已有编号。目标、裁决、义务与承接支线见[总裁决](#verdicts)，不在这里重复。

| 编号 | 安全问题 | 已有编号 |
| --- | --- | --- |
| SK-Q1 | 源站可能提前响应时，真实代理能否始终把响应交给正确的请求？对象是 nginx、HAProxy 分别接 Node.js、Tomcat，共四个组合 | 选题 B、D；DELTA-IV-B1 至 DELTA-IV-B3，DELTA-IV-D，DELTA-IV-Q1 |
| SK-Q2 | nginx 代理接 nginx 源站时，两端是否总在同一处结束每个请求，包括严格发送方写不出的请求？ | 选题 G；DELTA-III-D，DELTA-O14、DELTA-O38 |
| SK-Q3 | 多个客户端共用上游连接时，响应能否保证不跨客户端？对六条部署基线分别回答 | 选题 A；SD 的 A1、A2，IV 的 A3、A4；IV-XXII，DELTA-V，[SK-II-B](sk-ii-b.md) |
| SK-Q4 | nginx 代理接 nginx 源站是否满足 SD 2.1？ | IV-XVIII 至 IV-XXIV，DELTA-IV-B4，[SK-Q4-T1](sk-ii-a.md) |
| SK-Q5 | HAProxy 接 nginx 是否满足 SD 2.1？ | IV-XIV-D2 系列，DELTA-IV-C |
| SK-Q6 | HTTP/2 与 HTTP/3 的双方都遵守规范时，事务归属能否保证？只看连接与使用，能否判定完整的 SD 2.1，能否判定归属，还需要哪些端内事实？ | HS-VI-D，HS690 |
| SK-Q7 | 双方都遵守规范时，HTTP/1.1、HTTP/2、HTTP/3 各自能否保证不发生 SD 2.2 定义的失步？不能无条件保证时，还需要哪些独立的端点行为保证？**P0**，命题与量化层次见[上文](#q7) | HS 的协议判定，FS-I 至 FS-IV 的合规域；HTTP/2 与 HTTP/3 的归属部分与 SK-Q6 共用 SK-Q6-O1 |
| DELTA-S1 | 支撑工作：增强实现对应的可信度。P2，暂停 | IV-O606 等 |
| DELTA-23-A | 支撑工作：SD 2.3 接口适配与历史义务整理，服务于 SK-Q1 至 SK-Q5。见[报告](delta-23-a.md) | DA23-01 至 DA23-10 |
| FS-S16 | 支撑工作：SD 2.3 正式入口的表达能力，三项义务见[义务表](#obligations)。未启动，由 DELTA-23-A 登记，服务于 SK-Q1 至 SK-Q5 | 无 |
| FS-S1 至 FS-S15 | 支撑工作：补全协议的多解释形式化语义，见[下表](#fs-work) | HS-F387、SK-Q6-O1 的规范部分、HSD-H3-C1、DELTA-O66-A，四项均已交付。FS-S13 至 FS-S15（FS-SD-I6-D3 的正式对应）2027-01-02 登记，未启动 |

新问题选定后先在上表和[统一登记](#统一目标与总裁决)各加一行再使用。

<a id="fs-work"></a>
**FS 的基本义务。** 目标是对协议版本、角色、规范等级与解释给出独立的合规谓词和执行集合，供 SK 与 DELTA 共用。解释集合的确定独立于安全证明的结果，不同端点可以在同一次执行中采用不同的合理解释。

| 编号 | 义务 | 工作状态 | 优先级 |
| --- | --- | --- | --- |
| FS-S1 | RFC 多解释审查与正式分类 | 分类已裁决。[FS-I-A](fs-i-a.md#rulings) 的 D1 至 D10 自 2026-12-31 起生效 | P0 |
| FS-S2 | HTTP/1.1 参数化合规执行域 | [FS-I-B](fs-i-b.md) 已闭合（`theories/FSInterp.v`、`theories/FSOrder.v`、`theories/FSApart.v`） | P0 |
| FS-S3 | HTTP/1.1 与 SD 2.1 的通用接口 | [FS-I-B](fs-i-b.md#六接入-sd-21fs19) 已闭合（`theories/FSUse.v`） | P0 |
| FS-S4 | HTTP/2 合规执行域与来源执行域对应 | 评审通过，HS-F387 闭合：[FS-II](fs-ii.md#hsf387) | P0 |
| FS-S5 | HTTP/2 多解释接入联合执行 | 评审通过，限定范围内完成：[FS-II](fs-ii.md)（`theories/FSH2Conf.v`、`theories/FSH2Use.v`）。不含推送、隧道与优先级 | P0 |
| FS-S6 | HTTP/3 多解释接入联合执行 | 连接部分由 [FS-III-A](fs-iii-a.md) 交付，已闭合（2027-01-01）（`theories/FSH3Conf.v`、`theories/FSH3Early.v`、`theories/FSH3Use.v`）。消息部分由 [FS-III-B](fs-iii-b.md) 交付，已闭合（2027-01-01）（`theories/FSH3Msg.v`、`theories/FSH3Done.v`、`theories/FSH3Full.v`）；HSD-H3-G5 已裁决，完成义务 `Read_out` 为 Required；不含推送、隧道与 0-RTT | P0 |
| FS-S7 | HTTP/2、HTTP/3 请求与响应关联的规范义务 | HTTP/2 部分由 [FS-II](fs-ii.md) 交付，FS-F08 至 FS-F10 整改后闭合（2027-01-01）：`By_filing` 已作逻辑分解，响应语义与来源登记已分开。HTTP/3 部分由 [FS-III-B](fs-iii-b.md) 交付，已闭合（2027-01-01）：`By_stream` 已作同样的分解，来源定理按单个响应陈述。复用的合法条件（RFC 9111）没有形式化 | P0 |
| FS-S8 | 跨角色、跨解释的组合执行 | 部分完成。HTTP/1.1 单连接已由 [FS-I-B](fs-i-b.md) 交付，HTTP/2 单连接由 [FS-II](fs-ii.md) 交付，HTTP/3 单连接由 [FS-III-A](fs-iii-a.md) 交付，已闭合（2027-01-01）。三个版本的统一接口由 [FS-III-B](fs-iii-b.md#delivery) 交付，已闭合（2027-01-01）（`theories/FSThree22.v`，判定采用 SD 2.2）。代理组合归 FS-S9 | P0 |
| FS-S9 | 协议转换的多解释语义 | 部分完成，随 FS 冻结暂缓，按需恢复 | P1 |
| FS-S10 | SD 表达能力维护 | 支线闭合，恢复按需维护。[SD 2.2](sd2-2.md) 已正式冻结（2027-01-01）。HTTP/3 请求流上只到达未知帧时的作答，在 G-字节 下合规而 SD 2.1 判为失步（`FSH3Use.ahead_astray`，见 [FS-III-A](fs-iii-a.md#七接到-sd-21fs52)），已在 SD 2.2 中修正 | 持续 |
| <a id="fs-s10-a"></a>FS-S10-A | 响应边界承诺审查：冻结的 SD 以生成文本的终点为响应边界，与主解释 H₁-发送不相容（`FSHead.sent_counter`、`FSHead21.sent21`） | 完成。[三层方案](fs-s10-a.md)已由用户采纳（2026-12-31），SD 2.1 保持冻结，SD 2.2 候选版本由下一行承接 | P0 |
| <a id="fs-s10-b"></a>FS-S10-B | SD 2.2 的 HTTP/1.1 候选定义与核心等价。只替换响应边界 | 完成。[候选定义与证明](fs-s10-b.md)已通过用户评审（2027-01-01），批准进入代理组合迁移，由下一行承接 | P0 |
| <a id="fs-s10-c"></a>FS-S10-C | SD 2.2 的代理组合迁移：九种组合的核心等价、组合层 `Pending` 与 `Safe`、方法对应与格式的适用条件 | 完成。[迁移证明](fs-s10-c.md)已通过用户评审（2027-01-01）。R1–R4 的裁决写入[版本文档](sd2-2.md)，R5 由下一行承接。各实现须提供的事实 E1–E5 留待 DELTA 恢复 | P0 |
| <a id="fs-s10-d"></a>FS-S10-D | SD 2.2 的 HTTP/3 修正与最终发布评审：请求从何时起存在、九种组合的重新证明、与 SD 2.1 的精确差异、正式版本文档。支撑 SK 各问题使用的安全定义 | 完成。[证明与评审材料](fs-s10-d.md)已通过用户评审（2027-01-01），SD 2.2 成为[正式版本](sd2-2.md) | P0 |
| <a id="fs-s11"></a>FS-S11 | HTTP/1.1 与 HTTP/2 提前响应的行为合规，以及三个版本对服务器量化的接口 | [FS-IV](fs-iv.md) 评审为 A−，FS-F18、FS-F19 整改后闭合（2027-01-01）（`theories/FSEarly.v`、`theories/FSH1Early.v`、`theories/FSH2Early.v`、`theories/FSServer.v`）。HTTP/1.1 的独立性裁定为 Admissible，主解释（[D11](fs-i-a.md#d11)）。HTTP/3 加上消息规则与完成义务后的对应由 [FS-IV-B](fs-iv-b.md)（FS71–FS76）交付，评审为 A−，FS-F22、FS-F23 整改后 FS-IV 整体闭合（2027-01-01）（`theories/FSH3Duty.v`、`theories/FSH3DutyEx.v`） | P0 |
| <a id="fs-v-a"></a>FS-V-A | SD 2.2 的判定是否依赖请求承诺（`TRPledge.Bound_in`）、配置与 RFC 解释（FS77–FS82）。支撑 SK 各问题使用的安全定义 | 已闭合（2027-01-01，FS-F20、FS-F21 已整改）。[标准读取规则下不依赖请求承诺](fs-v-a.md)；同一条登记执行在两组标准配置下都可达时，状态相同；非标准规则下，判定不同当且仅当 `FSPledge.Misbound` 成立而去掉承诺后没有失步；SD 2.2 不需要修订 | P0 |
| <a id="fs-v-c"></a>FS-V-C | SD 2.2 的实际取材与登记取材（FS89 至 FS94，FS-SD-I4）：多登记时哪些结论可信，报告的失步怎样核实。支撑 SK 各问题中依赖来源登记的结论 | 完成，已通过用户评审（2027-01-01）：[FS-V-C](fs-v-c.md)（`theories/FSTake.v`、`theories/FSTakeNine.v`、`theories/FSTakeEx.v`）。`FSTake.Registers22` 认可为实现模型的正式来源对应接口；上游为 HTTP/3 时，DELTA 须保留转交与上游请求开始的[相对时序](fs-v-c.md#order)。SD 2.2 未改动。没有为任何实现证明取材登记完整 | P0 |
| <a id="fs-v-b"></a>FS-V-B | HF 与 DELTA 从各自来源提取的安全事实是否相同（FS83 至 FS88，FS-SD-I3），以及丢失的信息会不会改变 SD 2.2 的裁决。支撑 SK 各问题中由实现模型得到的结论 | [FS-V-B](fs-v-b.md) 评审为 A−，FS-F24 至 FS-F26（评审中的 FS-F22 至 FS-F24）已整改（2027-01-01）（`implementations/whole/Fact*.v`）。nginx 接 nginx 的限定共同域内，安全事实逐项对应，允许不影响裁决的局部差异，三种状态分别等价。DELTA-O50 [拆为四项](fs-v-b.md#o50)：A 至 C 关闭，O50-D（支持中间响应的实现接入）开放；`LineDuty.inter_ok` 是充分条件，没有证明是最弱的。SD 2.2 未改动，总裁决不变 | P0 |
| <a id="fs-v-d"></a>FS-V-D | SD 2.2 与 HF 的共同依赖，以及 FS 的最终交付（FS95、FS96，FS-SD-I5）：共用的响应文法会不会掩盖错误，DELTA 须提供什么证据。支撑 SK 各问题使用的安全定义 | 已闭合（2027-01-01）：[FS-V-D](fs-v-d.md) 评审为 A−，FS-F27 至 FS-F29（评审中的 FS-F25 至 FS-F27）已整改（`theories/FSGrammar.v`、`theories/FSGrammarNine.v`、`theories/FSGrammarEx.v`、`implementations/whole/FactWhole.v`）。每条 HTTP/1.1 连接上，响应文法至多通过一条响应影响裁决；补充方法相关的完整性事实后，HEAD 误报消失。**FS 已冻结，转入按需维护**，[最终交付](fs-final.md) | P0 |
| <a id="fs-s12"></a>FS-S12 | SD 2.2 的组合接口能否承载多客户端的事实（接口维护请求 DELTA-O66-A，来自 DELTA-D1-A）。支撑 SK-Q3、SK-Q4 | 已闭合（2027-01-01，评审为 A）：[FS-S12](fs-s12.md)（`theories/FSMany.v`、`theories/FSManyNine.v`、`theories/FSManyEx.v`）。复用 `TRMany` 即可，SD 2.2 未改动；单客户端时与原裁决相同；三种状态、提前转交、未定边界与 `Registers22` 都按客户端分解。只扩大“替谁发送”的取值不够。没有为任何实现证明它满足多客户端的 `Registers22`，那是 DELTA-O66-B。总裁决不变 | P0 |
| <a id="fs-s13"></a>FS-S13 | 中断的多部分响应的正式存储语义，以及与 SK 定理的对应。支撑 SK-Q7 | 未启动（2027-01-02 登记，[来源](sk-q7-e3-c3.md)第七节） | P0 |
| <a id="fs-s14"></a>FS-S14 | 合并后的媒体类型，区分多部分封装类型与资源表示类型。支撑 SK-Q7 | 未启动（2027-01-02 登记，[来源](sk-q7-e3-c3.md)第七节） | P0 |
| <a id="fs-s15"></a>FS-S15 | 日期验证证据：RFC 解释审定，区分字段更新与历史验证依据，正式接口对应。支撑 SK-Q7 | 未启动（2027-01-02 登记，[来源](sk-q7-e3-c3.md)第八节） | P0 |
| <a id="fs-vi-a"></a>FS-VI-A | HTTP/2 推送的协议扩域与 SD 2.3 候选评估（FS97 至 FS106），承接 SK-Q7-E1-R1 至 R3。支撑 SK-Q7 的 `BL-H2/1` | 已闭合（2027-01-01，评审为 A−，FS-F30 至 FS-F32 已整改）：[FS-VI-A](fs-vi-a.md)（`theories/FSH2Push.v`、`theories/FSPush23.v`、`theories/FSPush23Ex.v`）。推送的合规域在没有推送时与原合规域等价；被承诺的请求有独立身份；方案 B 获批为 SD 2.3 候选设计，只扩展登记与事实提取，核心不变；GOAWAY 的主解释为 `ByPromise`（[D12](fs-i-a.md#d12)）。SD 2.2 未改动，原正式合规域上裁决全部保持。总裁决不变 | P0 |
| <a id="fs-vi-b"></a>FS-VI-B | HTTP/3 推送与 SD 2.3 候选扩展（FS107 至 FS116）。支撑 SK-Q7 的 `BL-H3/1` | 已闭合（2027-01-01，评审为 A−，FS-F33 至 FS-F35 已整改）：[FS-VI-B](fs-vi-b.md)。以 Push ID 为身份；`RUse`（使用时刻）为候选主解释（[D13](fs-i-a.md#d13)）；HTTP/2 与 HTTP/3 的统一设计获接受，正式统一的判据由 FS-VI-C 完成；F-H3-1、F-H3-2、F-H3-4 闭合，F-H3-5 维持 Unresolved（[D14](fs-i-a.md#d14)），F-H3-3 并入 SD23-O1。SD 2.2 未改动，总裁决不变 | P0 |
| <a id="fs-vi-c"></a>FS-VI-C | SD 2.3 正式候选整合与发布验收（FS117 至 FS128）：统一入口与 HTTP/2 切换至 `RUse`，身份冲突，组合与历史回归。其中 <a id="sd23-o1"></a>SD23-O1：同一条流既由客户端请求又被承诺时，怎样给出可信的安全评价，不能因身份不唯一而消去原有的违反（[问题与见证](fs-vi-a.md#sd23-o1)）；HTTP/3 的对应问题 F-H3-3 作为独立义务并入：两条推送流使用同一 Push ID，或同一 Push ID 的字段不同（[说明](fs-vi-b.md#identity)） | 已闭合（2027-01-02，FS-VI 评级 A，FS-F39 至 FS-F41 已整改并通过复验）：[FS-VI-C](fs-vi-c.md)（`theories/FS23*.v`）。**批准发布 [SD 2.3](sd2-3.md)**，SD 2.2 转为历史冻结。SD23-O1（含 F-H3-3）闭合：身份可恢复的按实际身份评价，确定的违反保留，记录无法确定的登记为证据不足。D13 正式采用 `RUse`，D14 维持 Unresolved。有推送的代理组合由正式定义排除。总裁决不变 | P0 |

HS 支线不再单独立项，原有的定理、证明与编号全部保留，遗留问题的移交见 [HS690](hs-vi-d-sum-v1.md)。

**旧编号继续有效，一律不改。** 已有的阶段、定理、发现与开放义务沿用原来的编号，历史引用不修改。已经开始的阶段用旧编号做完，它的开放义务也以原编号关闭。新任务使用下面的统一编号。

| 对象 | 格式 | 例子 |
| --- | --- | --- |
| 安全问题 | `SK-Q<n>` | `SK-Q7` |
| 差分模型的建立或扩展 | `DELTA-M<n>` | `DELTA-M1` |
| 其他支撑或维护工作 | `DELTA-S<n>`、`FS-S<n>` | `FS-S1` |
| 其中的任务 | 上述编号加 `-T<n>` | `SK-Q7-T1` |
| 其中的开放义务 | 上述编号加 `-O<n>` | `SK-Q7-O2` |
| 其中的评审发现 | 上述编号加 `-F<n>` | `SK-Q7-F3` |

- 任务、义务与发现在各自的问题之内从 1 编起，不同问题并行推进时不会争用号码。
- 新的模型或支撑工作也先在上表加一行再使用，编号不重用。
- 模型和支撑工作写明它服务于哪个 `SK-Q`。DELTA 主动建立、尚无对应问题的模型照样登记，并注明待用。
- 新证明用模块名和定理名引用，不再另分配全局的定理流水号。证明资产登记的编号规则不变。

**统一的优先级。** P0 直接回答当前的安全问题，或者解除它的阻碍。P1 扩大已有结论的适用范围。P2 提高已有结论的可信度，按需投入。暂停的工作写明重启条件。

**统一的验收标准。** 安全结论按[如何验收](#如何验收)的四个问题验收，并写明属于五类成果中的哪一类。差分模型按[首次交付](#差分语义的首次交付)的项目验收。

#### 目录与文档如何逐步统一

目录暂不迁移，不必等待当前的 PR 全部合入，也不做一次性的大规模移动。

1. 新任务从现在起使用统一编号，在上表登记。新文件放进它所属层次的现有目录。
2. 新报告以问题编号命名，例如 `docs/sk-q7-t1.md`。已有报告保留原文件名。
3. 一个旧阶段闭合后，在上表对应的行登记剩余义务由哪个新任务承接。
4. 需要移动目录时，按层次单独开 PR，选在没有其他 PR 改动该目录的时候，只移动文件并更新构建、检查与链接，不改陈述和证明。
5. 入口文档的片段在各自下一次更新时逐步按三条支线归并，不为归并单独改写历史条目。

同一条支线仍可由多个 Agent 并行推进，按安全问题分工。

### 各模块的交付内容

| 模块 | 交付给下一步的内容 | 核验入口 |
| --- | --- | --- |
| RFC 协议形式化 | 规则对应的条文和解释、可达执行、未覆盖的行为 | [HF 目标](hf-goals.md) |
| SD 定义 | 失步定义、事实提取、等价条件、正反对照及无法判断的情形 | [定义](sd2-definition.md) · [历史评价](sd2-x-a-report.md) |
| 实现差分 | 版本与配置、复用的标准规则、替换的行为、实现覆盖证据与外部合同 | [差分设计](semantic-delta.md) · [默认配置的约定](delta-i.md) |
| 安全证明 | 对协议和每个实现组合分别给出定理、反例或尚未证明的条件 | [协议](hs-domain-audit-v1.md) · [HAProxy → nginx](iv-xiv-a.md) · [nginx → nginx](iv-xv.md) |
| 支持理论与验证 | 指明哪项主张用到该引理、模型、回归或证据，以及删除后失去的保证 | [适用性](qa-iv.md) · [登记与证据](asset-registry.md) |

### 三种执行范围

每条主张分开登记三种范围。三者可以使用不同的状态类型，比较时须给出映射。

| 范围 | 含义 |
| --- | --- |
| 目标域 | [统一基线](#baselines)的执行集合，是最终要回答的范围。各支线、各阶段不另设 |
| 建模域 | 当前形式化语义能够忠实表达的范围 |
| 已证域 | 定理实际量化的范围 |

建模与证明向目标域推进。因为证明困难而增加的限制，继续登记为覆盖缺口，不得用缩小目标域的办法消除。设计语义接口时，先核对它能否容纳目标域中的连接复用、多请求、部分读取、中止与跨协议行为。

<a id="evidence"></a>
### 限定域证据

下表保留已有的结论。**每行的 YES、NO 只对该行写明的范围成立，不是对部署或问题的总裁决**；总裁决见[上文](#verdicts)。“交付状态”中，“已接入”指下游已实际使用，“待接入”指本地证明完成而下游尚未验证，“阻塞”指有明确的跨模块依赖或理论缺口，“暂停”指主动停止推进，义务仍然开放。

| 命题 | 主张 | 范围与版本 | 限定域结论 | 交付状态 | 依据，以及该结论自身的剩余义务 |
| --- | --- | --- | --- | --- | --- |
| A | HTTP/1.1 双方遵守 MUST 和 SHOULD 就没有失步 | 单连接，已批准的空闲 408 解释，SD 2.0 | NO | 已接入 | [判定](hs-domain-f05-v1.md)；合规性还包含人工审查和三项模型外事实 |
| A | 同上，禁止在零到达时作出 408（S₂，决定时判定） | **历史限定域**：S₂-决定与 H₁-生成，两者现为 Unresolved（[D3、D4](fs-i-a.md#rulings)）（HF 运行上 H₁ ⇔ H₁-wire：HEAD 响应的生成文本在头部结束处结束），单连接 HF 模型，SD 2.0 | YES | 已接入 | [第二部分](hs-domain-iii-b2-v1.md)、[第三部分](hs-domain-iii-b3-v1.md)；`HSDVerdict.s2_h1_run`；H₁ 下 S₀、S₁ 各格 NO（`HSDStrict.h1_table`）；归为带特定附加约束的安全定理；F17（生成文本与实际发送字节）已确认是真包含（`FSHead.sent_weaker`），非流水线客户端仍 OPEN |
| A | 同上 | 同上，SD 2.1，允许当前全部合法登记 | NO | 待接入 | [HSD-IV-A](hs-domain-iv-a-v1.md)；`HSDSd21.s21_need`；只针对当前形式化登记域，不是 RFC 的缺陷 |
| A | 同上，加上两项端点前提 `Made_in_turn`、`Used_as_filed` | 同上，SD 2.1 | YES | 待接入 | [HSD-IV-A](hs-domain-iv-a-v1.md)；`HSDSd21.s21_safe`，SD 2.1 失步 ⇔ Astray（`s21_is`）；登记忠实于真实程序时为 OPEN，归 DELTA |
| A | HTTP/1.1 双方按正式认可的解释行事就没有失步，按每一种解释分别判定 | 单连接 HF 模型，服务器取 S₀、S₂-生成或 S₂-发送，HEAD 取主解释 H₁-发送，SD 2.0 | NO | 待接入 | `FSUse.formal_no`：每种解释下都有反例，来自迟到的空闲 408，与 HEAD 无关；上面三行的 YES 与条件 YES [无法推广到这里](fs-i-a.md#h1-status) |
| A | 同上 | 同上，SD 2.1，`Conf21` 允许的全部合法登记 | NO | 待接入 | `FSUse.never_all21`、`FSUse.formal_no21`；原因是登记可以写错来源或使用，不是 RFC 的缺陷 |
| A | 同上，加上独立的真实来源与使用约束 | 同上，SD 2.1 | OPEN | 待判定 | 归 SK，执行域见 [FS-I-B](fs-i-b.md#delivery) |
| A | RFC 自身能推出上一行的来源与使用约束 | 同上 | OPEN | 待判定 | SK-Q7-O1。HTTP/2 与 HTTP/3 的同类问题归 SK-Q6-O1，所需的规范分类由 FS-S7 完成 |
| A | 同上，采用新的响应边界定义时没有失步 | 同上 | OPEN | 待判定 | 候选定义见 [FS-S10-B](fs-s10-b.md)，已通过评审，尚未正式发布；判定归 SK |
| A | 服务器写出 HEAD 响应的头部后关闭，就没有失步 | 一次执行 `FSHead.head8s`，满足 H₁-发送，冻结的 SD 2.0 与 SD 2.1 | NO | 待接入 | `FSHead.sent_counter`、`FSHead21.sent21`；线路上的字节一致，判为失步是因为冻结的 SD 取生成文本的终点。不是 HTTP/1.1 协议的失步缺陷。[SD 2.2 候选定义](fs-s10-b.md)下这次执行判为 `Safe`（`FSCandEx.head8s_state`） |
| A | HTTP/3 双方遵守规范就没有失步 | 直连，SD 2.1 | OPEN | 待判定 | [执行域审计](hs-domain-audit-v1.md)。未读取请求就作答的规范分类已裁决（HSD-H3-C1：零字节为 Unresolved，至少一个字节为 Admissible），不再等待 FS；新的研究按 SD 2.2 进行，见 SK-Q7 |
| B | nginx 的响应生成与缓冲区取材和模型步骤一致 | nginx 1.31.10，C 程序 | OPEN | 暂停 | [来源的实现义务](iv-xvi.md)；请求对象与上游缓冲区的对应（IV-O606，P2），已有的[局部证明](iv-xvi.md#o606)没有消去这项假设。下面的模型层结论把它列为实现假设 |
| C | 客户端、nginx 代理、nginx 源站没有失步 | 函数模型，`ClientRun.Domain_w`，最小角色配置，SD 2.0 | YES | 已接入 | [`WholeSafe.whole_safe`](iv-xv.md)；推广到程序需要上一行 |
| C | 同上，两个 nginx 都可以拒绝请求 | 函数模型，`WideWhole.BDom`，最小角色配置，SD 2.0 | YES | 待接入 | [`WideWhole.both_safe`](iv-xix.md)，裁决 A；SD 2.1 见下一行 |
| C | 同上，两个 nginx 都可以拒绝请求 | 函数模型，`WideWhole.BDom` 与连接保持条件 `RefuseNgx.Kept_b`，SD 2.1，正式扩展接口 `TRPart1` | YES | 待接入 | [`RefuseNgx.both_link`、`RefuseTaken.both_registers`](iv-xxiv.md)，裁决 A，限函数模型层；登记与实际取材都没有失步，自产错误页的来源不由空登记推出 |
| C | 同上，没有拒绝 | 函数模型，`ClientRun.Domain_w` 与连接保持条件 `PartWhole.Kept`，SD 2.1，正式接口 `TRLinks.pledge1` | YES | 待接入 | 流式执行的专用接口 `ConnSide.conn_side` 上已证明（[`iv-xvi.md`](iv-xvi.md)，裁决 B）；两个接口在交换满足 [`Closed_out` 完成条件](iv-xviii.md#closed-out)的连接上裁决一致（[`iv-xviii.md`](iv-xviii.md)，裁决 A）；任意时刻的执行由 [`PartWhole.ngx_link`](iv-xx.md) 证明，裁决 A；流式执行首选引用 `PartWhole.ngx_link_part`，它在正式扩展接口 `TRPart1` 上，包括响应到齐之前的使用；模型定义的数据取材都在登记之内（[`TakenLink.ngx_registers_part`](iv-xxi.md)，裁决 A） |
| C | HAProxy 到 nginx 的后跳与转发归属没有失步 | 函数模型的限定域，nginx 自带配置，SD 2.0 | YES | 已接入 | [分块请求](iv-xiv-d2.md)、[任意字节的客户端](iv-xiv-b.md)；客户端到 HAProxy 的请求方向不作结论，其余缺口见各报告 |
| C | HAProxy 与 nginx 之间的连接没有失步 | 函数模型的[限定域](delta-iv-c.md#domain)，nginx 自带配置，SD 2.1 | YES | 待接入 | [`HcUp.up_conn`](delta-iv-c.md)，裁决 A−；边界一致与响应来源由两个模型推出 |
| C | 客户端、HAProxy、nginx 整条链没有失步 | 同上 | NO | 待接入 | [IV-F43](iv-xiv-d2c2.md#f43)，`HcWit.head_link`；只在响应边界，归属没有错误。计入 SK-Q5 |
| C | nginx 双端整链没有失步，登记五项齐全 | 函数模型，`WideWhole.BDom` 与 `OneRegister.Kept_down`，第一条上游连接，SD 2.1 | YES | 待接入 | [`OneRegister.one_registers`](delta-iv-b4.md)，裁决 A。计入 SK-Q4 |
| C | nginx 双端请求边界一致，这条连接没有失步 | 函数模型，`BodyPair.BodyDomain`，任意字节的单个客户端，第一条上游连接，SD 2.1 | YES | 待接入 | [`NgxAnyClient.same_ends`、`NgxAnyClient.any_client_safe`](delta-iii-d.md)，裁决 A。计入 SK-Q2、SK-Q4 |
| C | nginx 双端多客户端执行中，借用记录确定每个上游请求为谁发出 | 函数模型，`PoolWorld.phist_w`，机制前提 `PoolView.Alone` | YES | 已接入 | [`PoolLoans.loans_requests`](delta-v.md)；它是归属的一部分，不是无失步。计入 SK-Q3 |
| C | nginx 双端多客户端共享上游连接时没有失步，登记五项齐全 | 函数模型，`PoolWorld.phist_w` 与 [`PoolWide.Fit_any`](#fit)，机制前提 `PoolView.Alone`，SD 2.1，客户端连接用正式扩展接口 `TRPart1`，上游连接用 `ConnSide.conn_side` | YES | 待接入 | [`PoolWide.wide_whole`、`PoolWide.wide_real`](delta-v.md#v-c)，取代 #1097 在 `PoolSeen.Fit` 内的 `PoolTaken.pool_whole`；客户端连接的保持条件没有从基线推出，客户端严格，所以不能据此把 SK-Q4 判为 YES。计入 SK-Q3、SK-Q4 |
| C | nginx 双端多客户端执行中，一份上游响应不会分给不同客户端 | 函数模型，`PoolWorld.phist_w` 的每个执行，机制前提 `PoolView.Alone`，配置的上游名字能写进字段行 | YES | 待接入 | [`PoolApart.pool_apart`、`PoolApart.real_owner`](delta-v.md#v-c)，由 [`SKPool.isolation`](sk-ii-b.md) 与已证的两项逐连接条件得到。`phist_w` 不是全部目标执行，所以不能据此把 SK-Q3 判为 YES。计入 SK-Q3 |
| C | 代理接 Node.js 时归属正确，当且仅当没有列出的错误原因 | 机制模型，一条上游连接，第一个请求及时到达 | YES | 已接入 | [`NodeCause.node_exact_in`](delta-iv-q1.md)；说的是全部执行，不是单次执行。计入 SK-Q1 |
| C | 代理接 Tomcat 时归属正确 | 机制模型，一条上游连接，非异步 servlet | YES | 待接入 | [`TomcatSource.tomcat_right`](delta-iv-d.md)。计入 SK-Q1 |
| A | 连接投影加使用事实足以决定 SD 2.1 裁决 | 三个版本各自的形式化执行域 | NO | 归档 | [`HSVers.versions_table`](hs-vi-d-sum-v1.md)，K3。HTTP/2 与 HTTP/3 计入 SK-Q6 |
| A | 连接投影加使用事实足以决定归属 | HTTP/2、HTTP/3 各自的形式化执行域 | NO | 归档 | `HSH2Made.astray_not_on_use2_g`、`HSH3Seen.astray_not_on_use_g`，见 [HS690](hs-vi-d-sum-v1.md)，K3。计入 SK-Q6 |

一行的结论不能用于另一行。改变执行域、SD 版本、软件配置或可信前提时，新增一行或写明迁移关系。

### 已结束的联合任务

第一轮联合任务的排期已经失效，结论保留如下。现在的首要义务只看[义务](#obligations)。

| 任务 | 结果 |
| --- | --- |
| 拒绝执行迁移到 SD 2.1，承接 IV-XIX | 接入 `TRPart1` 与包含独立客户端的 `JRun` 由 [IV-XXIV](iv-xxiv.md#review) 证明；[IV-F609、IV-F610、IV-F611](iv-xxiv.md#open) 已证并关闭，裁决 A，限函数模型层：自产错误页的一般来源定理，转发错误页的实际取材在登记之内，`Registers` 与没有 `Real_desync`。IV-O605 已在[限定范围](iv-xx.md#o605)内关闭 |
| IV-O604：nginx 到 nginx 迁移到 SD 2.1 | 在函数模型的步骤级来源真实性范围内关闭；程序对应是明确保留的假设 |
| HAProxy 到 nginx 迁移到 SD 2.1 | 由 [DELTA-IV-C](delta-iv-c.md) 完成，裁决 A− |
| SK-Q4-T1 提前响应与交付 | [nginx 双端保证](sk-ii-a.md)，区分实际转发字节的交付条件和完整 SD 2.1 结论的前提 |
| IV-O606：C 程序的请求对象、缓冲区取材与模型步骤对应 | 保留 OPEN，P2，暂停。已有的局部证明已收尾；满足三个[重启条件](iv-xvi.md#o606-restart)之一时，只恢复相关机制的证明 |
| HTTP/3 未读取请求就作答的执行 | 保留既有结果。规范分类已裁决（HSD-H3-C1）；见证是否适用于 SK-Q6、SK-Q7 由 SK-Q6-O1 承接 |

来源完整性（SD21-F02）已经关闭，见 [SD-2.1-C](sd2-1-c.md)。

### 推进规则

1. 每条活跃研究线写明当前最重要的一项未决义务，汇报时先说它的进展。
2. 连续两次汇报卡在同一义务时，集中评审最小障碍，并写明承接者与重启条件。
3. 转向其他目标时，保留原问题、暂停的理由与恢复条件。
4. 新增理论或模块须对应具体的命题或下游需求。Node.js、Tomcat 等新实现按具体研究问题启动建模，不必等 nginx 的源码对应证明完成。

### 如何验收

SK 的立项与每轮报告先按[四问与双维评价](sk.md)写明现实对象、独立可读的发现、现实影响和知识增量，再按下列要求核验证据。每个 PR 分别评定数学质量（A、B、C）与安全知识价值（K1、K2、K3）。正面保证同样可以达到 K1。

每一轮安全研究写明对应的安全问题和成果类型，并首先回答四个问题。

1. 获得了什么新的 HTTP 安全知识？
2. 结论适用于哪些现实软件、版本、配置和行为？
3. 哪些内容经过数学证明，哪些依赖源码审查、实验或外部假设？
4. 尚未证明的假设，有没有可能直接改变安全结论？

只有当某项假设实质影响结论时，才优先投入资源消除它。

先引用[总裁决](#verdicts)中的行，再列出模型已覆盖的行为、定理实际量化的范围。局部结论可以通过验收，但不改变总裁决，除非满足[裁决规则](#verdict-rules)。限定域内的定理照实保留，域外行为继续列为缺口。协议允许的选择、部署策略、实现假设分别列明。

同一次验收使用同一集成提交。写明 SD 版本与提取规则、主定理或反例、可信前提和下游使用者。改动执行域时检查旧执行能否嵌入、观察及原结论能否保留。声称严格扩大时给出新增执行的见证或存在性证明。

假设保留时照实登记。例如，组合定理的模型保存了响应的生成来源，而该记录与程序一致尚未证明，结论就写明这项实现假设，不说成对 C 程序的证明。

## HTTP 协议形式化的目标

HF 的目标是一套完整、准确、自洽的 HTTP 形式化规约，使开发者无需查阅原始 HTTP RFC，仅依据形式化规约及明确声明的外部依赖，即可独立实现合规的客户端、服务器及代理。最终验收必须同时满足规范追溯（HF-L1）、语义完整性（HF-L2）与实现充分性（HF-L3）；可执行规约（HF-L4）可选。影响合规实现的协议义务，不能仅凭登记不形式化的理由关闭。独立实现实验归 HF-VIII。全文见 [`hf-goals.md`](hf-goals.md)。这些层次与其他研究线的 L1–L3 证据等级无关。HF 属于 FS，处于维护状态，上述目标是评价完整性的标准，不是独立的研究计划。

## 历史基线

早期工作研究统一的实现抽象能否同时支持安全表达、可靠性与完备性、有效判定和历史解释。旧版本的比较规则仍用于复核当时的结果，例如评价覆盖率时，缺少独立结论的案例留在分母中，单列为证据不足。

| 主题 | 固定提交上的原文 |
| --- | --- |
| 研究目标与比较规则 | [四项目标和联合命题](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/research-goals.md#四项研究目标) · [第二阶段](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/phase-2.md) |
| 公共实现抽象 | [闭源实现和 Profile v1、v2](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/profile-research-summary.md) · [v3](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/p3-final.md) · [与执行语义的关系](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/pes-final.md) |
| 表达能力与候选比较 | [元理论](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/mt-final.md) · [评价契约](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/jdc-final-v1.md) · [异构候选](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/td-sigma-l2-iii-a.md) |
| 索引和复核 | [定理与前提](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/theorems.md) · [局限](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/limitations.md) · [文献](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/docs/lr-v8.md) · [当时的构建说明](https://github.com/tut1vog/fv-http/blob/354d32bd3679d12c5b38042be9b8da4183664a08/CONTRIBUTING.md) |

这里用提交 `354d32b` 定位整理前的目录。每项冻结结果仍以各自报告中的提交、工具链与证据为准。标准语义中的接收方选项与上述候选抽象分开维护。
