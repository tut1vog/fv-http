# 已知局限

本文是已知局限的统一入口。每一项只写结论和链接；细节、证据和历史在被链接的审计文档里。研究线之间的关系见 [`architecture.md`](architecture.md)，后续工作见 [`roadmap.md`](roadmap.md)。

## 1. 范围

- **只在模型中。** 本项目只做形式化证明和模型中的见证（`*_smuggles`、`*_bypass`、`*_witness`）。不在真实软件或真实环境中复现走私或其他漏洞，也不搭建用于复现的实验环境。所以任何结论推到真实部署，都要经过第 3 节的外部义务。
- **结论都是关于模型的定理。** 推到真实程序时的等级（L1–L4）逐条列在 [`assurance.md`](assurance.md) 第 4、5 节。配对定理大多只到 L1，因为前端写出器多是读源码写的模型；nginx 默认配置作前端是例外。

## 2. 可信基

| 项 | 内容 | 详细 |
| --- | --- | --- |
| Rocq 内核 | 主理论在 Rocq 9.3 下检查，不含 `Admitted`、不依赖公理 | `scripts/check-assumptions.sh` |
| 两个工具链 | nginx 的 VST 证明在 Rocq 9.1.1、VST 2.17 下检查；桥接定理在 Rocq 9.3 下检查。两边引用同一份纯模型源文件，由两个工具链分别编译，没有一次内核检查跨过两边 | [`nginx-port.md`](nginx-port.md) 第 4 节 |
| 被调方合同 | nginx 14 个 VST 单元假设 67 条被调函数合同：8 条有本仓库移植的证明，18 条在 fv-nginx 中有证明但没有移植，41 条没有证明。这三类在本仓库的定理里都是假设。8 条中的 5 条（`parse_chunked`、`validate_host`、`parse_header_line`，以及统一布局后的 `parse_request_line` 和请求行处理调用的 `read_request_header`）已机器连接（`funspec_sub` 或同一合同，加被调方函数体证明）；这 5 条都是 L2：被调方函数体满足调用方合同，且在调用方类型环境或包含它的共享环境 `ShimEnv` 中成立（CL05 在 UL08 两个单元迁到最终布局后由 L1 提升）。CL07a 为此补充了调用方合同（`REQ` 持有 `r->srv_conf`，`CONF` 按 `r->srv_conf` 与全局量索引，`recv_spec` 改为被调方证明所用的形式），被调方的被调合同取对每次调用的交（`Gl`），它们的实现与 `CONF` 的初始化是 L3 义务。被调方 C 副本中的两个字符串字面量已改为具名数组：clightgen 按位置把字面量命名为 `___stringlit_<n>`，两个单元同名，原先实例化后的前置条件在同一名字上持有两个不同的字符串，不可满足（UL06 修正，`LinkReadHeader.rd_names_apart`）。另 3 条未连接：头部处理调用的 `read_request_header`（CL07b）两个单元已是同一份布局，但调用方合同表达不了被调方的前置条件（`c->read` 等在 `conn_rep` 的存在量里且会被其他被调合同改写，整体合同不持有 `rev->ready`、`rev->timer_set`、日志结构与 `client_header_timeout`），保留 A，义务见 `impl-closure.md`「CL07b 的证明义务」；两条 `alloc_large_header_buffer` 的被调方已迁到最终布局（UL07，合同逐字段），但两个调用方的请求表示不持有 `r->http_connection`、`*hc`、缓冲区其余字段等被调方读写的资源，保留 A，义务见 `impl-closure.md`「CL08 的证明义务」。头部处理单元迁移时合同改为只持有函数读写的字段（缓冲区 4 个字段、事件 2 个、核心服务器配置 3 个），连接仍整体持有；两个头部处理函数单元仍用 UL 之前的 shim；已迁到最终布局的是请求行、头部处理两条路径上的 6 个单元与 `parse_chunked`、请求体 chunked 过滤器单元。已连接的边都还没有程序级链接（L3）。各单元的精简 shim（包括统一的请求行 shim）与真实 nginx 布局的对应本身是可信基项（UL04：nginx 1.31.10、CompCert 3.18 arm64-macosx；字段名与相对顺序由 `layout-audit.py` 核对，最终布局各结构体的字段顺序与 nginx 一致，字段类型未做机器比较） | `implementations/nginx/callee-contracts.tsv`、`implementations/nginx/contract-links.tsv`、[`nginx-port.md`](nginx-port.md) 第 2 节、[`impl-closure.md`](impl-closure.md) CL 节 |
| VST 参数 | `Verif_hash_find.base_aligned8`（哈希表基址按 8 字节对齐），`ngx_http_process_request_header-proof` 审计中的唯一额外假设 | [`nginx-port.md`](nginx-port.md) 第 5 节 |
| CompCert | Clight 语义与 `clightgen` 3.18 的翻译（arm64-macosx 配置，一个单元用 x86_64-linux 的 clightgen） | [`nginx-port.md`](nginx-port.md) 第 4 节 |
| 模型即规约 | H2 连接状态机、HPACK/QPACK 解码器、nginx 的 H2/H3 翻译、`CompTrace` 等模型定义本身 | [`trusted-base.md`](trusted-base.md) 第 6 节 |
| 实现对应 | nginx HPACK/QPACK 解码与模型一致（A7、A9）、按 `qw_bytes_sp` 序列化、提交时转发且只用一条上游连接（A14） | [`trusted-base.md`](trusted-base.md) 第 6、7 节 |
| SD 分支 | 读方契约、前端解码、中间节点与后端规范 | [`smuggling-trusted-base.md`](smuggling-trusted-base.md) |

## 3. 外部义务

这些问题本仓库不打算用定理覆盖，或者只覆盖了一部分。编号沿用 [`smuggling-core-v1.md`](smuggling-core-v1.md) 第 5 节。

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| O2 | SD v1.0 的定义覆盖现实中被称为走私的现象 | 部分：SD 刻画现象层；¬`HopSI` 与 RFC 9112 §11.2、PortSwigger、T-Reqs、Gudifu 的定义有条件对应（C 级），¬`Exclusive`（`DupRead`）没有外部文献支持，是规范扩展；CWE-444 更宽；对于违反既定内容保持策略的字段差异，边界完整性本身不足以保证请求内容完整性（O2.4 部分成立，策略范围见 O11）。DA 阶段已闭合，但 O2 没有全部闭合：O2.1 有条件（C 级），O2.2 已证明，O2.3 按来源开放，O2-r 待外部审阅。从 S 到各来源的包含（O2.3）是开放的解释性命题；读法是否代表作者原意需要专家审阅（O2-r，审阅规范见 [`da-external-v2.md`](da-external-v2.md) 第 8 节）。`kettle-mapping.md` 只是覆盖证据 |
| O5 | 读方契约 `faithful_tr`、`MsgFaithful` 在实际读方上成立 | 未完成 |
| O6 | H2/H3 前端解码符合 RFC 9113/9114 | 部分：解码唯一性已证 |
| O9 | 各实现的 profile 覆盖真实行为 | 函数模型有全称精化（L3），代码证明只到第 4 节所列部分；闭源实现只能得到候选 profile（`UpperEvidence.consistency_not_coverage`） |
| O10 | 执行模型覆盖现实调度 | ES 扩展到异步 FIFO、中止关闭、顺序重试；第 5 节所列仍未覆盖 |
| O-e | H2 读方内部的实际数据来源 | 未定义；H3 已由 `DAH3Obs.h3_obs_equal` 回答 |

## 4. 代码层证明的未接部分

| 实现 | 已接 | 未接 | 详细 |
| --- | --- | --- | --- |
| nginx | 请求行、头部行、chunked、`validate_host`、`process_request_header`、状态行、默认配置下的 `ngx_http_proxy_create_request`；三个调用方（请求行、头部、请求体）的状态机由 VST 合同模拟 | `ngx_http_process_connection`、unique header 检查、`ngx_http_alloc_large_header_buffer`（缓冲区搬移）、1xx 处理、默认以外配置的写出器；调用方之间的部分仍有人工核对（T3、T5、T7） | [`impl-closure.md`](impl-closure.md)、[`caller-composition.md`](caller-composition.md)、[`modeling-gaps.md`](modeling-gaps.md) 第 12 节 |
| HAProxy | chunk 与 Content-Length 解析的 VST 证明；主解析器 `h1_headers_to_hdr_list` 在 Clight 上证到请求行、头部段与 `http_msg_last_lf` 的组合 | 函数入口与收尾；与函数模型的桥接 | `implementations/haproxy/` |
| curl | 数字解析、Content-Length 循环、`Curl_verify_header`、chunk 解码器的 VST 证明 | 与函数模型的桥接 | `implementations/curl/` |
| 其他实现 | Node.js、Pingora 有函数模型；Envoy、Tomcat、Apache、Go、浏览器只有 profile 模型 | 代码层证明 | [`assurance.md`](assurance.md) 第 3 节 |

## 5. 模型的范围

| 研究线 | 局限 | 详细 |
| --- | --- | --- |
| 主规范 | 拒绝分支上 `Allowed` 有意过度近似（上限类状态码），与 profile 并集相等只对接受分支成立；连接生命周期不由 `req_unique` 给出 | `Ambiguity.allowed_reject_not_complete`、[`theorems.md`](theorems.md) 附录 A |
| 协议面 | `BodyDev` 偏差词汇、连接级 profile、时间、Expect/100-continue、隧道、读粒度、缓存与 desync 的组合等缺口 | [`modeling-gaps.md`](modeling-gaps.md) 总表 |
| Profile v2 | 只冻结了陈述与 51 个核心定义句，这些定义的传递依赖没有完整冻结；对任意闭源产品没有无条件保证 | [`profile-research-summary.md`](profile-research-summary.md) 第 2、10 节 |
| SD v1.0 | 生命周期需要 `ChainIntegrityFull`，`ChainIntegrity3` 不够；内容保证只到规范化层级；SD 自身的执行模型是一对一立即转发 | [`smuggling-core-v1.md`](smuggling-core-v1.md) 第 6 节 |
| ES | 连接池到 ES-V-I：响应字节层只有 RFC 写方 `rser`（Content-Length 分帧或无内容）与参考读方 `spec_resp` 的实例，分块编码与以关闭定界的响应只在通用层（RFC 读方满足 EOF 合同 `RdEof`，写方实例不写它们）；101 与 CONNECT 的 2xx 由写方合同排除，读方遇到时停止读取，隧道之后的字节没有建模；请求与响应上下文一致（`Hcx`，方法相同）在通用层是跨分支前提，可由 IP 的意图等价推出，在完整 HTTP 实例中已证，IP 分支还没有 HTTP 请求上下文保持的实例；派发之前的状态（未提交、排队）只在 ES-V-I 的联合状态 `ESJoint.jstat` 中；提前 EOF 只有“后端在写出最终响应前关闭”一种形式，只证明了任何不重开的有限延长中不完成与存在一条一直等待的无限执行，没有“每条无限执行中都等待”；HTTP/1.1 部分暂时闭合，暂缓的分块编码与以关闭定界的写方、响应写到一半时断开、中止关闭与字节层联合模型的组合、联合模型中的重试、无限执行活性登记为开放问题；后端按读到的提交生成响应是模型中的合同（生成步骤的守卫），没有从实现推出，也不约束后端为每个请求写恰好一个最终响应，没有“每个请求最终得到响应”的活性（终止与完成分开，只有有限前缀上的安全性质）；与 ImplRR 的对应只到唯一归属与至多一次（ImplRR 是流水线深度 1、整段交换交付）；两条路径到连接池的一致只覆盖请求序列、计数与后端提交的请求及其派发来源（不含连接下标与退休连接状态），调度器抽象（无连接亲和、优先级）；连接池中无中止、重试、HTTP/2、响应失败恢复与应用层权限；按槽位保存状态的资源模型只证明了到逻辑连接池的前向模拟，是有限连接资源的精化而不是有界内存实现的精化（请求列表、提交日志、活动连接的历史与在途队列仍增长），清除不要求后端已处理完已交付数据，清除之后的后端不再推进，清除后队列中的请求不再得到响应，跨连接（跨槽位）没有顺序保证；一条连接只承载一次尝试，同一连接上的重试没有建模；重试的具体实例用 `nat` 载体；`BoundaryOK` 与 SD 语义层的对应只是解释；观察信息（交付反馈、关闭、提交确认）按可信建模；O2 的精确判定与两种最大性的一致需要读方接受每个完整请求（`AccAll`）；反向可达性 O-a′ 按层级已证：合同层可达的是 `ExactRep`（严格小于 `H1Rep`），RFC 参考模型可达集合的精确刻画与正方向“不写空请求”前提的最弱形式仍开放；`AccAll` 不能无条件删除，是否最弱待研究 | [`execution-semantics-v18.md`](execution-semantics-v18.md) 第 10–12 节、[`execution-semantics-v17.md`](execution-semantics-v17.md) 第 12 节、[`execution-semantics-v16.md`](execution-semantics-v16.md) 第 6、7 节、[`execution-semantics-v15.md`](execution-semantics-v15.md) 第 8 节、[`execution-semantics-v14.md`](execution-semantics-v14.md) 第 8 节、[`execution-semantics-v13.md`](execution-semantics-v13.md) 第 8 节、[`execution-semantics-v12.md`](execution-semantics-v12.md) 第 7 节、[`execution-semantics-v11.md`](execution-semantics-v11.md) 第 9 节、[`execution-semantics-v10.md`](execution-semantics-v10.md) 第 7 节、[`execution-semantics-v9.md`](execution-semantics-v9.md) 第 9、10 节、[`execution-semantics-v8.md`](execution-semantics-v8.md) 第 9 节、[`execution-semantics-v6.md`](execution-semantics-v6.md) 第 11 节，以及 v1–v7 各自的限制一节 |
| PF | 只在抽象轨迹语义上；尚未实例化到 SD、ES 的具体结论；与 Profile 的连接只到接受语言与只依赖输入的解析层性质，请求边界等解析结果的性质不随 `Upper` 迁移；障碍标签是元数据，不是定理；部分证明状态只在固定路线内比较，跨路线的信息比较未定义；「剩余义务 ⇒ 目标」在有义务被否定后空真；「一致 ⇒ 可满足」在有限可判定框架之外需要 DNE；路线压缩的 VViolated 只承诺 ¬Safe；迁移所需的覆盖与欠近似是关于真实系统的命题，理论内不能检查，必须由外部证据建立；保证表示（`PFAssure`）里外部证据的解除只能声明并列出，理论内不能检查；证据向量的维度与数值是人为设定的，定理只说明偏序的形状；具体定理的保证审计（`theories/AssureAudit.v`）是纵向抽样，`implementations/` 中的桥接定理需要 VST 构建，只能登记为外部工具证据；llhttp 与 HAProxy 的「代码 = 模型」逐点关系只有测试集上的证据，仍是 Assumed（nginx 请求行已改写到观察层）；有限差分测试对全输入合同只是 Supported；SD 主张的非空性是 Unknown，SD 定义的充分性待外部审阅；审计的证书没有一份五维可信基全部闭合；证据状态、来源与精化强度的登记本身是人的判断 | [`pf-v1.md`](pf-v1.md) 第 7 节、[`pf-v2.md`](pf-v2.md) 第 8 节、[`pf-v3.md`](pf-v3.md) 第 8 节、[`pf-v4.md`](pf-v4.md) 第 8 节、[`pf-v5.md`](pf-v5.md) 第 7 节、[`pf-v6.md`](pf-v6.md) 第 10 节、[`pf-v7.md`](pf-v7.md) 第 8 节、[`pf-v8.md`](pf-v8.md) 第 11 节 |
| IL | 只观察方法、请求目标与内容；语言是写出（`qwrite`）的集合；字节投影与观测饱和已建立（IL-IV-B）；接收语言的独立语法与 `ILp fam_spec` 和 `Sat qw_ok` 之差的七类分解已建立（IL-IV-C2），但只对 strict profile，七类是覆盖而非划分，完整性只相对于这七个子句；块长类（`ILSyntax.x_inc`）是否有可由 `qwrite` 表示的成员未判定；字段语义沿用 `Spec` 的函数，没有写成 ABNF；语法树可计算恢复，接收与发送语言（含 `qw_ok`）有精确码表并在线可实现（IL-IV-D1），但解码器缓存无界，有限状态与资源下界未研究，`ILp fam_spec` 作为字节语言的精确码表需判定 `Repr`、未完成，前缀性经 strict 解析器证明而非直接在语法树上证明；规范片段的方法、目标语法前提没有去掉后的反例；最大性与唯一性是展开定义即得的基础性质；没有不依赖定义展开的 IL 刻画（例如 `ILs fam_spec` 的语法描述）；可实现性（流式识别）未研究；后缀对全体字节串量化，比连接级所需更强；`ESObsDec.AccAll` 与 Strong 层未连接；严格性见证是抽象接收者；IL-II 的唯一性只是观察的唯一性，不是写出的唯一性；在线可实现性对任意语言已刻画为「非空、前缀、一致且存在精确码表」（IL-III-B），但 Persistent 离线可实现性的可计算版本仍只有这一充分条件；RFC profile 归约只对当前观察证明，扩大到字段需重新审计 `req_sim`；Weak 层在 `lenient` 等待更多输入时仍保留后缀量化，没有判定函数；最小状态数 = 剩余类数只在存在约化剩余表时证明；有限状态 ⇔ 剩余表只在有限字母表上证明，构造出的表不是约化的；离线/在线、在线/即时拒绝的严格分离以存在不可判定谓词为条件（这一存在性在不加公理的 Rocq 中不可证）；剩余等价没有判定算法；延迟、观察值的表示大小未研究；即时拒绝只对有限构造证明；在线完备性要求提交后回到初始状态；`qw_ok` 的在线解码器已由精确码表构造（IL-IV-D1） | [`il-v1.md`](il-v1.md) 第 7、8 节、[`il-v2.md`](il-v2.md) 第 7、8 节、[`il-v3.md`](il-v3.md) 第 7 节、[`il-v4.md`](il-v4.md) 第 11 节、[`il-v5.md`](il-v5.md) 第 11 节、[`il-v6.md`](il-v6.md) 第 8 节、[`il-v7.md`](il-v7.md) 第 7 节、[`il-v8.md`](il-v8.md) 第 10 节、[`il-v9.md`](il-v9.md) 第 11 节、[`il-v10.md`](il-v10.md) 第 10 节、[`il-v11.md`](il-v11.md) 第 9 节 |
| IP | 意图空间与解释是参数，与真实发送者意图的对应是外部建模决定；观察者只能是等价关系；授权改写（IP-III-B）用意图上的任意关系表达，授权精确不涉及一一对应、消息数量、来源与边界，逐字段授权的充要条件只对「一切相容授权」给出，`CompSpec.rewrites` 与逐字段授权的对应未形式化；IP-I 到 IP-III 的转换是单消息的静态关系，不含状态、拆分与合并（这正是 `CommitSemIntegrity` 边界部分所在，关系层不能表达）；IP-IV-A 的多消息模型只有有限序列与给定的归属关系，没有连接、流、时间与调度，只研究一跳，身份保持读作保序双射（未处理带流标识的重排），IP-IV-B 给出了与 SD 单段请求完整性的正式对应（三元归属上无前提，二元投影上需要 `WellAnchored`），但 `Exclusive`（锚点层）在归属层不可表达，IP69 的统一表达只把内容、存在、源有效写成意图保持，唯一与排他仍是授权关系的结构条件，且要求源与终点同一内容类型；IP-IV-C 把对应推广到 `SDTransMulti` 的多跳链（`Path`、`srcN`、`E2EOriginR`、`E2EExclusiveR`），逐跳请求完整性组合为端到端请求完整性，但逆命题不成立且只给出可恢复部分，`seq` 与关系复合相等只给出充分条件，多跳内容组合只处理 `Mid = eq`（提交内容），`chain_ri` 要求各跳载体为 `nat`（SD 冻结定义的类型）；IP-IV-D 的资源敏感保持只计「至多一次」（单射见证），没有一般的多重集/线性逻辑框架，Hall 型判据只给出存在饱和匹配的形式（Hall 定理未形式化），`RequestIntegrity ⇔ LinearSound` 需要 `WellAnchored`，不要它时写方唯一性不是资源性质、锚点排他不是归属的性质（锚点匹配的刻画接近定义），多跳链上的线性形式未单独对 SD 陈述。IP-V-A 在主线 H2/H3→H1 联合执行上的实例化只覆盖归属与计数、授权内容两层：内容保证恰是 `chain_spec` 的保持集合（方法、目标、正文与 `ngx_req_hidden` 之外字段的 `fnorm` 值）与各跳授权关系所给出的，被隐藏字段、字段顺序与原始分隔、版本、尾部字段、伪首部到 `host` 的映射、解码器本身的正确性、前端拒绝的正确性都不在保证内；单射匹配只适用于主线一条提交对应一条写的模型，不处理合并与拆分；中间方各段自己的 `LinearSound` 未单独陈述。IP-V-B 把这一范围逐项写成观察者：原始字段表示（OWS、SP 串）、不同名字之间的顺序、字段名大小写、伪首部与最终请求的对应都未建模（有不被观察的 Rocq 见证），版本、`host`、成帧、尾部字段只受具体 nginx 组合策略的授权约束；组合策略不保证 `content-length` 与最终正文一致（`IPFieldAudit.ngxa_framing_gap`，单跳成立）；`mid_spec` 固定原始值的充分条件只有反例方向。观察者组合（IP-II、IP-II-B）的充要条件（二元与任意有限族）需要观察者整体独立与可判定，两两独立不够；非独立字段上只有充分性方向，其充要条件未解决；非对称（可靠性）提升的充要条件（IP-III-A）不需要独立性，但接近定义展开，可实现性约束在意图层面给出；源侧完备性的刻画需要可判定 | [`ip-v1.md`](ip-v1.md) 第 12 节、[`ip-v2.md`](ip-v2.md) 第 13 节、[`ip-v3.md`](ip-v3.md) 第 13 节、[`ip-v4.md`](ip-v4.md) 第 13 节、[`ip-v5.md`](ip-v5.md) 第 13 节、[`ip-v6.md`](ip-v6.md) 第 15 节、[`ip-v7.md`](ip-v7.md) 第 15 节、[`ip-v8.md`](ip-v8.md) 第 13 节、[`ip-v9.md`](ip-v9.md) 第 14 节、[`ip-v10.md`](ip-v10.md) 第 9、13 节、[`ip-v11.md`](ip-v11.md) 第 10、11 节 |
| INV | 只有安全性（不变量、历史、事件），活性只以有限前缀上的义务表示（INV-VI），没有公平性；模拟只有前向形式（单步与多步都可复合），没有反向模拟与双模拟；观察相容需要逐个模型证明，框架不能自动给出；分类与依赖矩阵组织已有加强，不自动推导加强；事件对应只是有限前缀上的部分匹配，观察投影需要逐个模型给出；多段对应的复合只保持唯一归属，至多一次与终止唯一需要逐层条件；区间只在一维位置上，到 SD 的适配只覆盖足迹是区间的情形；接入了 `PStep`、`QStep`、`RStep`、`ZStep`、共享连接模型、统一模型、响应模型、生成来源模型与字节流模型，中止关闭的完成状态经 INV-VI 的义务状态接入（与字节层生命周期之间没有组合模型），观察决定模型未接入；多段终止传播只做两段；INV-VII 的联合不变量只在字节层联合模型上，只是任意有限前缀上的安全性质 | [`inv-v7.md`](inv-v7.md) 第 5 节、[`inv-v6.md`](inv-v6.md) 第 8 节、[`inv-v5.md`](inv-v5.md) 第 7 节、[`inv-v4.md`](inv-v4.md) 第 8 节、[`inv-v3.md`](inv-v3.md) 第 8 节、[`inv-v2.md`](inv-v2.md) 第 8 节、[`inv-v1.md`](inv-v1.md) 第 8 节 |
| DA | 独立性是语法上的（定义闭包不含 SD 定义）；所有候选共享载体假设 S1–S3；H1 上 DA 只证明了执行 ⇒ `H1Rep` 一个方向（反方向由 ES v9 分层解决：H_RFC ⊊ HContract = ExactRep ⊊ H1Rep，HContract 对合同实例存在量化，单个固定实例只有 ⊆ ExactRep；RFC 精确刻画等余项留在 ES）；文献读法沿用 SD 的载体表示（起点加足迹），外部充分性最高为条件对应（C 级），不能由定理担保作者原意 | [`da-independence-v1.md`](da-independence-v1.md) 第 8 节、[`da-h1-v1.md`](da-h1-v1.md) 第 7 节、[`da-external-v2.md`](da-external-v2.md) 第 4、10 节 |

## 6. 文档

研究过程中的阶段报告（`smuggling-definition-v*.md`、`smuggling-trans-v*.md`、`smuggling-claim-audit-v*.md` 等）保留原样，作为历史记录。其中的结论如果被后续阶段更正，以后续文档和本文为准；当前有效的清单是 [`theorems.md`](theorems.md)、[`smuggling-core-v1.md`](smuggling-core-v1.md) 与 [`profile-research-summary.md`](profile-research-summary.md)。
