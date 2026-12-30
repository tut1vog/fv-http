# 证据链与 Assurance Matrix

Rocq 定理全部通过，并不等于真实程序满足这些性质。本文把每一条安全结论拆成三部分来看：

1. **已证事实**：Rocq 定理，都不依赖公理（审计范围和含义见第 0.3 节）；
2. **模型与真实代码之间的关系**：方向是什么（精确、过近似、欠近似），证据是什么（C 层证明、对函数模型的全称精化、有限实测、只读源码）；
3. **未验证假设**：定理的前提里，没有任何机器证明或实测支撑的那部分。

真实系统得到的保证，只有在这三部分都成立时才成立。本文就是把第 2、3 部分逐条写明。框架定义见 `theories/Refine.v`，profile 集合见 `theories/ProfileSets.v`。

## 0. 可信基与证据的性质

### 0.1 四层

第一层由 Rocq 内核保证；后三层不是。后三层里的东西要么有独立证据（第 3、4 节），要么写明是假设。

| 层 | 内容 | 由什么保证 | 在哪里写明 |
| --- | --- | --- | --- |
| **逻辑** | Rocq 9.x 内核与其逻辑；定理实际依赖的公理 | 内核检查证明；`Print Assumptions`。主仓库定理不依赖任何公理（0.3 节）；VST/Clight 证明额外依赖 VST 用的排中律、函数外延、Dedekind 实数两条，以及 CompCert 外部调用语义的参数 | `scripts/check-assumptions.sh`、`scripts/check-assurance.sh`、`implementations/haproxy/README.md`、`implementations/curl/` |
| **规范** | RFC 自然语言被正确理解；`Spec.v`、`Response.v` 等忠实表达这种理解；安全性质（`NoSmuggle`、`faithful`、`waf_no_bypass` 的结论）就是想要的性质；范围外的东西已写明 | **不由内核保证**。证据：ABNF 与机械抽取文法的语言等价、RFC 示例、按文法生成的报文、HTTP Garden 对照、外部 Lean 规约对照、需求审计（`docs/validation.md`） | `docs/validation.md`、`docs/traceability.md`、`docs/modeling-gaps.md` |
| **实现** | 函数模型与真实代码一致：Clight 语义、clightgen、x86-64 LP64、prelude 宏替换、去 goto 改写、外部函数的规格；没有代码层证明的部分靠转写与实测 | VST/Clight 证明覆盖的部分由内核检查（相对于 CompCert 语义）；其余是第 3 节逐实现列出的人工判断 | 第 3 节；`docs/nginx-bridge.md`；`implementations/haproxy/README.md` |
| **部署** | 真实部署的版本、配置、拓扑与定理前提一致（默认配置、untrusted 加固、`proxy_request_buffering on` 等） | **不由任何证明保证**，是结论的适用条件 | 各 profile 文档的「配置」节；第 4 节末尾 |

用 AI 写证明不扩大逻辑层：证明仍要过内核。但 AI 写的定义、命题和模型是否正确，属于规范层和实现层，靠的是上表右边两列。

### 0.2 定义保证的、证明的、假设的

有几条定理在形式上是定理，内容却是定义直接给出的，不提供额外的 RFC 一致性证据：

| 定理 | 为什么成立 | 它不能说明什么 |
| --- | --- | --- |
| `Catalogue.every_profile_rfc` | `RfcProfile p := ∃c, p = build c`，而每条记录都是某个 `build c` | 记录的每个开关都对应 RFC 的一处自由；这是设计 `Profile` 时的判断，依据是 `docs/traceability.md` 逐条对应 RFC 条款 |
| `ProfileSets.every_rprofile_rfc` | `RfcRespProfile := True` | 同上：`RProfile` 的两个分量都对应 RFC 允许的选择，是设计判断，依据同上 |
| `ProfileSets.real_req_rfc` | 计算各 profile 的 `ws_colon` | 只检查一个开关；各 profile 的其他开关是否忠实于实现，见第 3 节 |
| `H3Wire.h3_at_most_one_request`、`H3Msg.h3_one_request_per_stream` | `h3_requests` 的输出至多一个元素 | 不说明多于一个报文的流会被拒绝；那是 `H3Wire.h3_second_message_rejected`（三个及以上 HEADERS 帧即 H3_FRAME_UNEXPECTED）。也不区分等待与出错：`H3Msg.h3_read` 只投影到「是否接受」，区分等待、帧错误、解码失败、畸形报文的是 `h3_outcome`（`h3_second_request_is_error`、`h3_outcome_progress`）。`h3_outcome_progress` 只对不会回答「阻塞」的解码器成立；QPACK 那样会阻塞的解码器用 `h3_outcome_q`，流结束后可能仍在等编码器流（`h3_q_ended_outcomes`）；`h3_q_final_stable` 的前提 `dec_later` 对具体 QPACK 连接由 `QpackH3.qc_dec_later` 证明，前提是 H3 读的是交付时解码并保存的结果，对重新解码不成立（`QpackH3.redecode_breaks_dec_later`） |
| `Qpack.too_many_blocked_streams` 等 `*_verdict` 的单步定理 | 判定函数按定义展开 | 判定函数本身是否忠实于 RFC；例如 `ric_verdict` 在 2026-12 前把「不行使 MAY」写成了「阻塞」（见 0.5 节）。`blocked_verdict` 的输入（阻塞流数）在第三轮复审（T05）前由驱动给定，现在由 `block_section` 从等待表算出 |

另外要区分 `⊢ A → B` 和 `⊢ B`。每条配对定理都是蕴含：`F` 对前端写出的每个请求成立、后端在某个类里，才推出不走私。定理本身不证明这些前提对真实程序成立；第 4 节「未验证假设」一列就是这些前提。

VST 与 Clight 证明是部分正确性：程序若终止，结果符合规格。终止、资源使用、进展都不在其中。

### 0.3 审计范围

`scripts/check-axioms.py` 检查 `theories/`、`implementations/nginx/model` 与 `implementations/nginx/bridge` 编译出的**每一个**常量（定理、定义、归纳类型，包括嵌套模块中的），不是挑选出来的名单。名字取自 Rocq 编译时写出的 `.glob` 文件，新加的定理自动在内。任何一条依赖公理、`Admitted` 或被关掉的内核检查，CI 都会失败（[`ci.md`](ci.md) 第 8 节）。

各审计脚本（`scripts/check-assumptions.sh`、各研究线的 `check-*.sh`）仍列出自己负责的定理。名单中的定理被改名或删除时，CI 失败。

以前另有一份按名字模式生成的 255 条清单（`check-assurance.sh`），要求新加的配对定理同时登记。整库检查覆盖了它的公理审计，所以已删除；新的配对定理仍须登记到 [`legacy-proof-audit.md`](legacy-proof-audit.md) 的清单中（`check-legacy.sh`）。

### 0.4 前提可满足与活性（`theories/NonVacuous.v`）

蕴含式的定理可能空真：前提没有任何对象满足，或者结论只被空的观察满足（空序列总是前缀）。`NonVacuous.v` 对代表性链路和每一个后端类排除这几种情形：

| 要排除的情形 | 定理 |
| --- | --- |
| 前端类为空 | `ngx_front_w0`、`hap_front_w0`、`ap_front_w0`：nginx、HAProxy、httpd 各转发两条具体请求（GET，以及带两字节内容的 POST） |
| 后端只在全部拒绝时才满足 | `live_ngx_hap`、`live_ngx_ngx`、`live_ngx_node`、`live_ngx_pg`、`live_ngx_tomcat`、`live_hap_ngx`、`live_hap_hap`、`live_ap_tomcat`、`live_ap_ngx`：可执行后端读出流水线上**全部**转发的请求，观察等于整个转发序列，而不只是某个前缀 |
| 代表性链路的前提与结论同时成立 | `ngx_hap_chain_nonvacuous`：`pair_ngx_hap` 的前提对这两条请求成立，结论给出的前缀就是整个序列 |
| 关系式后端类只含拒绝一切的后端 | `go_be_accepts`、`envoy_be_accepts`、`apache_be_accepts`：每个类里都有一个会接受非空输入的后端（按该类的关系读出偏差见证）；`tomcat_be_live`：`tomcat_be` 含 profile 自己的可执行读者，并且读出 nginx 转发的两条请求 |

配对定理本身只承诺前缀（后端随时可以关闭连接），所以活性是对这些具体输入的事实，不是一般定理。还没有覆盖的：Go、Envoy、Pingora 作**前端**的写出类（`go_front`、`env_front`、`pg_front`）的具体实例，它们的前提里有对客户端输入的关系式读法，需要手工构造推导。

### 0.5 规范层的修订与定理的适用范围

2026-12 的一次外部评审（基于 main `ece57b4`）逐条对照了 RFC 与 gRPC 协议文档，确认了几处规范层的翻译偏差，已修订，细目见 [`rfc-coverage.md`](rfc-coverage.md) 的「2026-12 外部评审之后的修订」：QPACK 的 Required Insert Count 与阻塞（F01）、H2/H3 响应缺少请求方法（F02）、gRPC 状态码优先级（F03）、临时响应与 101、「终响应头」与「完整响应」（F04）、gRPC Trailers-Only 与响应压缩（F06）、H3 trailer 之后的未知帧（F08）。这些修订**不涉及本文清单里的 242 条定理**：配对、组合、WAF、缓存键等结论用的是 H1 规约和 H2/H3 的请求方向（`H2Msg.accept`），修订改的是响应方向、QPACK 判定函数和 gRPC 层。改了签名的上层定理是 `DowngradeAgree.up_translate_accepted`（多了请求方法和「无内容响应不带内容」两个前提）与 `NgxGrpc.ngx_cl0_drops_status`（nginx 后面的客户端读出 UNKNOWN 而不是协议错误；两种读法下都不是 OK）。

几条定理的适用范围比名字窄，引用时要带上：

| 定理 | 成立的范围 | 不覆盖 |
| --- | --- | --- |
| `Hpack.f_layer_adds_no_point`、`Grpc.grpc_server_profile_free` | 一条流，HPACK 从新连接的空表开始，header 与 trailer 节各自从空表解码 | 任意历史压缩状态（用 `Hpack.pipeline_st_profile_free`、`Grpc.grpc_server_st_profile_free`，它们对任意起始状态成立，且 trailer 在 header 留下的表上解码）；整条多路复用连接；应用层的 metadata 与解压后的消息等价；整个 RPC 生命周期 |
| `H3Msg.h3_accept_refines_h2` | 报文投影层：同样的字段列表、数据和 trailer，H3 接受的 H2 也接受 | 流模型、压缩、错误传播、传输层：不是「HTTP/3 精化 HTTP/2」 |
| `Ambiguity.req_unique`、`Response.resp_unique` | 单条报文的边界与内容（字段值的 SP 串长度除外） | 结论里没有关闭标志相等：两个 profile 对连接生命周期可以不同 |
| `Ambiguity.allowed_accept_iff` | 接受分支，且 `ws_colon p = false` | 拒绝分支：413、414、431 对任意输入都被允许（有意过度近似，H1 的 `Profile` 没有上限字段） |
| QPACK 的定理 | 静态表是参数 `sget`，性质与条目内容无关 | 任意 QPACK 字节按 RFC 9204 附录 A 的具体静态表解出的字段 |
| `QpackH3.qc_dec_later`、`h3_qpack_final_stable`、`h3_qpack_decides` | 一个解码器连接模型 `qconn`：字段节在交付时按当时的表解码一次并保存；编码后的 Required Insert Count 在到达时解码一次；H3 读到的字段节按（流号, 序号）对应到连接上的字段节，`h3_qpack_decides` 要求本流的头部（与 trailer）字段节已到达 | 真实解码器是否只解码一次、是否按流内到达顺序认出字段节；对同一字节在更晚的表上重新解码（那样 `dec_later` 不成立，`redecode_breaks_dec_later`）；QUIC 层的流量控制与丢包（RFC 9204 §2.1.3 的死锁规避被排除） |
| `Observe.all_layers_well_behaved` 及 `Observe` 的通用定理 | 四个读者模型：H1 的 `Exec.spec`（加上输入结束标志）、H2 响应流 `Grpc.h2_resp_stream`、gRPC 客户端 `Grpc.grpc_client`、H3 请求流经 `QpackH3` 解码器连接 | 真实实现是否终局稳定；H1 的「结束后进度」由读者定义给出（`spec` 没有输入结束标志），不是解析器的性质；H2 请求方向与连接级（多流）没有实例 |

定理的证据强度也不同，同样是「定理」：由定义直接给出的不变量（上面 0.2 节）、局部代数性质（`Grpc.feed_concat`）、关系与可执行层的等价（`Main.spec_sound`、`Main.spec_complete`）、跨 profile 一致（`req_unique`）、跨层组合（`grpc_server_profile_free`）、代码精化（VST 证明）。前两类不提供 RFC 一致性证据。

## 1. 框架：观察、精化、具体化、组合

| 概念 | Rocq | 含义 |
| --- | --- | --- |
| 观察 `Obs` | `Refine.obs`、`observed`、`forwarded` | 一条后端连接上，后端按位置读出的（方法, target, 内容）。**不含字段值**：`backend` 的类型就不返回字段 |
| 系统性质 | `Refine.NoSmuggle F be` | 前端只写 `F` 里的请求时，后端的观察序列是前端转发序列的前缀（`obs_prefix`），不会多出、错位或改写任何一条 |
| 具体化 γ | `Refine.gamma W` | 在所有只写 `W` 的前端后面都安全的后端集合（`faithful_close_on W`）。各实现的后端类 `go_be`、`tomcat_be`、`envoy_be`、`apache_be` 都由各自的 faithful 引理落在某个 `gamma W` 里 |
| 组合 | `Refine.compose` | `F ⊆ W` 且 `be ∈ gamma W` ⇒ `NoSmuggle F be`。证明义务按组件拆开：n 个前端、m 个后端只需 n + m 个证明，不需要 n·m 个。现有的 `be_stream_prefix`、`be_stream_prefix_on`、`be_stream_prefix_close` 都是它的实例（`compose_faithful`、`compose_faithful_on`） |
| 前端精化 | `Refine.nosmuggle_front_refine` | 真实前端写出的东西 ⊆ 模型的写出类 ⇒ 结论保留。**前端模型必须过近似** |
| 后端精化 | `Refine.gamma_accept_subset` | 真实后端只在模型接受时接受，并且接受时读法与模型相同 ⇒ 仍在 `gamma W` 里。**后端模型的接受集合可以过近似，读法必须精确** |
| 写出类单调 | `Refine.gamma_antitone` | 对更宽的写出类安全的后端，对更窄的写出类也安全 |
| 两侧同时精化 | `Refine.nosmuggle_refine_both` | 上面三条合起来，就是这个组合下的 precongruence：把模型逐个换成真实程序，结论不变 |
| 欠近似不可靠 | `Refine.under_approx_front_unsound` | 前端模型如果漏掉真实会写出的请求，定理就推不到真实系统上：给了一个具体见证 |

响应方向的结构相同（`RPair.rfaithful`、`rd_stream_prefix`），读者同样要求「接受集合可以更小，读法必须一样」。

**观察粒度的限定。** 「不走私」定理只保证后端按位置读到同样的方法、target 和内容，不保证后端看到同样的 Host 或其他字段。字段层面的结论另有定理，观察对象也不同：路由用的 Host 见 `EnvoyPair.env_reads_hosts`、`env_pool_first_routing`，缓存键见 `CacheKey.v`，WAF 检查的对象见 `Waf.v`。引用某条配对定理时，要一并说明它观察的是什么。

### 1.1 通用组合理论（`theories/Comp*.v`，见 [`composition.md`](composition.md)）

上表的框架已经提升为与协议无关的理论，现有结论是它的实例：

- `Refine.compose` 用到的连接级归纳（`ReqFwd.be_stream_prefix`、`ReqFwdDev.be_stream_prefix_on`、`Expect.be_stream_prefix_close`、`TwoHop.fbe_stream_prefix`）现在由一条通用定理 `CompRefine.hop_safe` 证明，`Stream.stream_fuel_comparable` 由 `CompStream.mstream_comparable` 证明（`CompInst.pair_step_is_hop_safe`）。隧道、中止写出、读切分循环、按位置换 profile 与响应方向由 `CompSched.sched_safe`、`abort_safe`、`rloop_safe` 证明。179 条配对定理中有 175 条传递依赖这些通用定理（统计方法见 `composition.md` 第 3、4 节）；其余 4 条经 `NgxNode.node_reads_prefix`，Node.js 读循环的结果依赖读的切分，不满足 `rloop_safe` 的前提。
- 多路复用连接上的身份按流号匹配（`CompMux.mux_safe`），按位置匹配对正确的接收方也不成立（`mux_positional_fails`）。降级到 HTTP/1.1 时按位置命名保持身份，前提是每个流至多一个请求（`CompMux.h3_downgrade_id`）。
- QPACK 字段节按（流号, 序号）绑定（`QpackH3.dq_conn`），`h3_qpack_decides` 不再假设字节到字段节的 `bind`；只看字节的解码器在可达状态上必然对某个流给错答案（`QpackH3.bytes_binding_conflates`）。
- 新增的结论层次：任意时刻、任意交错下的不走私（`CompInst.h1_trace_safe`、`ngx_trace_safe`），多跳链路（`CompCompose.safe_trans`、`CompInst.h1_chain_ngx_hap`）。轨迹实例的后端读者保留解析器的等待、拒绝与关闭标志，增量读取与整段解析对应（`CompInst.h1_trace_batch`）。
- 请求身份唯一性由生成器证明（`CompIdent.generated_ids_unique`），不再是假设；但这是模型中的生成规则（HTTP/1.1 序号、流号递增、流内序号），实现是否按此规则命名请求仍属实现层假设。H2/H3 开流与提交分开建模，乱序提交可达（`CompIdent.out_of_order_commit_reachable`）。
- QPACK 解码结果属于请求流携带的字段节（`QpackH3.dq_conn_sound`），前提是字节与登记字段节的对应 `SectionCorrespondence`，其中线上解析器 `secof` 是参数，没有 Rocq 实现。
- `stateful_precompose_well_behaved` 用的 `lift_wait` 是保守抽象，合并两种等待，只保证决定稳定，不支持进度或等待原因的结论（`composition.md` 第 8 节）。`Identity` 等逐位置性质本身不蕴含唯一性（`identity_allows_duplicates`）。
- 组合的边界：关系组合（`safe_trans`）与纯输入翻译（`precompose_well_behaved`）已证明；带状态的翻译下 `WellBehaved` 不封闭（`stateful_precompose_breaks`），需把等待改报为等另一方；两个各有状态的读者的一般闭包未证明。
- 通用定理的前提就是未验证假设所在的位置。`faithful_*` 与 `accept_stable` 是实现层（模型与代码），`Relay`（中间件按顺序原样转发它读到的请求）与 `Compatible`（各跳的观察与改写可以复合）是部署层与组合层。`h1_chain_ngx_hap` 把 `Relay` 作为前提，不是对 nginx 转发行为的证明：nginx 写出的请求与它读到的请求在 `(方法, target, 内容)` 上相同，要由 nginx 前端类的模型给出，等级随写出器而定（第 4 节）。

- **协议实例化（I01–I05）**：H1 完整逻辑请求（`InstH1.h1_full`，七个维度，任意 RFC profile）、H2/H3 身份由协议状态机生成，开流、传输层结束与请求提交分开（`InstIdent.h2_reach_gen`、`h3_reach_gen`、`h2_committed_opened_ended`、`h3_committed_complete`；HTTP/3 提交要求提交时刻的 QPACK 状态上请求被接受：`h3x_commit_accepted`）、QPACK 到达/解码/当前三张表在同一执行历史中（`InstQpack.dq_conn_sound_arrival`）、gRPC 三种身份（`InstGrpc.v`）。每条顶层定理依赖的已证事实、模型前提与外部实现假设逐条列在 [`assurance-e2e.md`](assurance-e2e.md)，陈述、关键定义体与指纹表由 `scripts/check-e2e.sh` 在 CI 中核对。

按评审建议的五个维度对应：规约忠实度是第 5 节的 S，模型内部正确性是 M，实现精化是 I，**组合正确性**是 C，现在有 `Comp*.v` 的通用定理作依据；**部署假设**（版本、配置、拓扑、中继是否保序、连接中止后是否关闭）没有分数，只能逐条写在结论的前提里。一条 L4 的解析函数证明不消除其他维度上的假设。

## 2. Profile 的四个集合

| 集合 | Rocq | 与其他集合的关系 |
| --- | --- | --- |
| P_raw | `Profile` 的全部记录（2^24 个） | |
| P_RFC_req | `ProfileSets.RfcReqProfile`（`ws_colon = false`） | `P_RFC_req ⊊ P_raw`：`raw_not_rfc_req` 给出 `lenient` 接受、但 `Allowed` 不允许的输入（冒号前有空白，RFC 9112 §5.1 MUST 400）。`rfc_req_top`：`lenient_req` 是它的最大元。`allowed_accept_req_iff`：`Allowed` 的接受分支恰好是这个集合的并 |
| P_RFC_resp | `ProfileSets.RfcRespProfile` | 每个 `RProfile` 都属于它（`every_rprofile_rfc`），因为 `ws_colon` 是代理在响应方向上允许的读法 |
| P_real | `ProfileSets.real_req_profiles`、`real_resp_profiles` | `real_req_rfc`：`P_real ⊆ P_RFC_req`。`real_accept_allowed`：真实 profile 的每一个接受都在 `Allowed` 之内 |
| P_verified | 见下 | `P_verified ⊆ P_real` |

`Catalogue.RfcProfile` 对每条记录都成立（`every_profile_rfc`），所以它本身不区分 P_raw 和 P_RFC；按角色区分的不变量放在 `ProfileSets.v`。

**P_verified 与量词顺序。** `allowed_accept_req_iff` 的量词顺序是「对每个输入，存在一个 profile」，只说明某个读法被 RFC 允许，不能拿来描述一个具体实现。描述实现需要的是「存在一个固定 profile，对所有输入都成立」。仓库里各 profile 的证据强度不同：

| profile | 量词形式 | 依据 |
| --- | --- | --- |
| `hap_profile` | ∃p ∀x | `HapHeaders.hap_headers_refines`，重述为 `ProfileSets.hap_one_profile_all_inputs`（字段节） |
| `node_profile` | ∃p ∀x | `LlhttpHeaders.ll_headers_refines`，重述为 `ProfileSets.node_one_profile_all_inputs`（字段节） |
| nginx | ∀p∈类 ∀x | nginx 不用单个 profile：`ngx_req_agree` 对 `ngx_agree_profile` 里的每一个 p 都成立，比 ∃p ∀x 更强；`NgxFull.ngx_req_agree_full` 在同一前提下另给出版本与字段（nginx 保留的名字）一致 |
| `pingora_profile` | ∃p ∀x∈T | 只有若干 `Example`；Pingora 的配对定理用的是函数模型（`pg_req_agree`），不经过这个 profile |
| `envoy_profile`、`tomcat_profile`、`apache_profile` | ∃p ∀x∈T | 读源码，加上对生成器和语料的差分实测（T 是有限集合） |
| `go_profile` | ∃p（无 T） | 只读源码，没有实测 |

所以 P_verified = {`hap_profile`, `node_profile`}（都只在字段节上），再加上 nginx 那一类 profile。

## 3. 逐实现：模型与代码的关系

「方向」指模型的行为集合 M 和真实程序的行为集合 I 之间的关系。按第 1 节，前端需要 I ⊆ M（写出类），后端需要「接受集合 I ⊆ M，且接受时读法相同」。

| 实现 | 作为后端（读请求） | 作为前端（写请求） | 模型 ↔ 代码 | 实测 |
| --- | --- | --- | --- | --- |
| nginx 1.31.10 | 函数模型 `ngx_req`；对 `XReq` 精确（`ngx_reqline_refines`、`ngx_headers_refines`、`ngx_refines`）；整条请求的接受集合是过近似（不含 URI 规范化、缓冲区上限），按 `gamma_accept_subset` 是可靠方向 | `Pair.ngx_fwd`，读 `ngx_http_proxy_create_request` 的源码写出 | 请求行、头部行、chunked、`validate_host`、`process_request_header` 五组桥接定理连到 `implementations/nginx/proofs` 的 VST 证明（`docs/nginx-bridge.md`），在单缓冲区上精确。写出器：`create_request_bridge` 连到 fv-nginx 对 `ngx_http_proxy_create_request` 的 VST 证明（默认配置，`proxy_request_buffering on`），C 写出的字节就是 `ngx_fwd` 的请求，只差每个字段值前一个 SP（「name: value」），后端把它当 OWS 读掉（`ReqFwdSp`）。`process_connection`、unique header、1xx、跨缓冲区续读：只核对过源码 | H2/H3 见证已复现 |
| HAProxy 3.5.0（untrusted） | 函数模型 `hap_req`；字段节对 `hap_profile` 精确 | `Pair.hap_fwd_req`，读源码 | VST：字符表、`hex2i`、chunk-ext、chunk-size 行、Content-Length 值；`h1_headers_to_hdr_list` 的 Clight 证明进行中（`implementations/haproxy/h1/`）；去 goto 的改写靠差分测试；**写出器**只读源码 | 见证已在编译出的 haproxy 上复现 |
| HAProxy trusted | `hap_headers_t`（字段节）；请求层没有模型 | 同上 | 只读源码，`diff/hap_hardening.py` 核对 | 部分 |
| Node.js 26.15.0 / llhttp 9.5.0 | 函数模型 `ll_req`；字段节对 `node_profile` 精确 | 不作前端 | 照 llparse 状态图手写，与生成出的 C 之间没有机器检查 | 十八条偏差已复现 |
| Pingora 0.9.1 | 函数模型 `pg_req`（httparse 加 Pingora） | `PingoraFwd.pg_fwd`，读源码 | 与 fv-httparse 的 Lean/Aeneas 抽取之间没有等价证明 | 部分偏差已复现 |
| Envoy 1.40.2 | profile 模型 `EnvReq`（`envoy_profile` 加 D1–D7），后端类 `envoy_be` | `EnvoyPair.env_fwd`，读源码 | 没有函数模型；C++ 到 Rocq 没有通道 | profile 有差分实测 |
| Tomcat 11.0.30 | `TcReq`（`tomcat_profile` 加 D1/D2），`tomcat_be` | 不作前端 | 没有函数模型；Java 没有通道 | profile 有差分实测 |
| Apache httpd 2.4.72 | `ApReq`（`apache_profile` 加 A1–A6），`apache_be` | `ApachePair.ap_fwd`，读源码 | 没有函数模型 | profile 有实测 |
| Go 1.27.5 net/http | `GoReq`（`go_profile` 加 G1–G9），`go_be` | `GoPair.go_fwd`，读源码 | 没有函数模型 | **无** |
| curl 8.24.0（读响应） | 函数模型 `curl_resp` | — | VST：`str_num_base` 及其调用方、`Curl_verify_header`、Content-Length 值循环；其余只读源码 | 偏差见证已复现 |
| 浏览器（Chromium、Firefox） | — | `Browser.br_write`，按 Fetch 标准和 Chromium 的禁用表写出；连接复用策略从源码读出 | 没有规范可依，只读源码 | **无** |
| WAF（ModSecurity v2/v3、Coraza） | 检查器模型 `waf_cfg`、`waf_body` | — | 只读源码 | **无** |

**配对定理的前端一侧（写出器）大多没有代码层证明。** 第 1 节说明前端模型必须过近似，而写出器模型是读源码得来的，这条方向多数只是人工判断。例外是 nginx：`BridgeProxyRequest.create_request_bridge` 把 `ngx_fwd` 接到 `ngx_http_proxy_create_request` 的 VST 证明，在默认配置下两边逐字节相同，只差字段行冒号后的一个 SP；`ReqFwdSp` 证明 nginx、HAProxy 和 RFC 后端把这个 SP 当 OWS 读掉，配对定理在 C 真正写出的字节上成立（前提见 `docs/nginx-bridge.md`）。其余写出器（HAProxy、Envoy、httpd、Go、Pingora、浏览器、各降级写出器）仍只读源码，这是整条证据链里最均匀的一处薄弱点。

## 4. Assurance Matrix（按安全结论）

等级：**L4** 模型与 C 代码之间有机器证明；**L3** 对手写函数模型有全称精化，偏差见证在真实程序上复现过；**L2** profile 模型加有限实测；**L1** 只读源码。一条结论的等级取它所依赖各部分里最低的那个。

| 安全结论 | 已证事实（全部 closed） | 依赖的模型证据 | 未验证假设 | 等级 |
| --- | --- | --- | --- | --- |
| RFC 本身在已形式化片段内没有分帧歧义 | `Ambiguity.req_unique`、`no_rfc_framing_ambiguity`、`Stream.stream_comparable` | 规约忠实于 RFC：ABNF 与机械抽取的文法等价、72 个 RFC 示例、3 万多条生成报文、HTTP Garden 对照（`docs/validation.md`） | 规约覆盖面只到已形式化的片段；需求审计里有 21 条部分体现、9 条没有体现 | 规约层 |
| 可执行解析器就是规约 | `spec_sound`、`spec_complete` | — | OCaml 抽取和运行时属于可信基 | 规约层 |
| nginx → nginx / HAProxy / RFC 后端不走私 | `pair_ngx_ngx_x`、`pair_ngx_hap`、`pair_ngx_rfc` 等，经 `compose`；在 nginx 真正写出的「name: value」字节上：`ReqFwdSp.pair_ngx_ngx_sp`、`pair_ngx_hap_sp`、`pair_ngx_rfc_sp` | 后端 nginx：L4（解析器）；后端 HAProxy：L3，部分 L4 | 写出器：C 写出的字节就是 `ngx_fwd` 的请求、每个字段值前多一个 SP（`create_request_bridge`，L4）；后端把这个 SP 当 OWS 读掉，读出同样的方法、target 和内容（`ReqFwdSp.faithful_sp_ngx`、`faithful_sp_hap`、`faithful_sp_spec`，模型内已证）；`content_length_n` 等于读到的内容长度、`ctx->internal_chunked` 为 0；配置是默认配置加文档列出的那几项；后端 nginx 的 unique header 与连接处理和代码一致 | 默认配置（`proxy_request_buffering on`，只配 `proxy_pass`）：nginx 后端 L4，HAProxy 后端 L3，RFC 后端到规约层；其他配置（keep-alive、WebSocket、`proxy_set_header` 等）的写出器仍 L1 |
| X → Envoy / Tomcat / httpd 后端不走私 | `pair_ngx_env`、`pair_ngx_tomcat`、`pair_ngx_ap` 等 | 后端是 profile 模型 | 真实 Envoy/Tomcat/httpd ∈ `envoy_be`/`tomcat_be`/`apache_be`：接受集合 ⊆ 模型关系，且读法相同；证据只有有限实测 | L1–L2 |
| X → Go 后端不走私 | `pair_ngx_go`、`pair_hap_go`、`pair_env_go` 等 | 后端是 profile 模型 | 真实 Go ∈ `go_be`，没有任何实测 | L1 |
| X → Node.js 后端不走私 | `pair_ngx_node`、`pair_hap_node`、`pair_pg_node` | 后端 llhttp：L3 | llhttp 手写模型 = 生成出的 C；Node 读循环的切分以 `node_feed` 为准 | L1（前端）/ L3（后端） |
| H2/H3 → H1 降级后不走私 | `pair_v2_*`、`trans_pair_h2*` | nginx H2/H3 接收方实测过；HAProxy、Envoy 只读源码 | 降级写出器（`ngx_v2_fwd`、`hap_fwd_req`、`env_fwd`）过近似真实代码；HPACK/QPACK 解码正确 | L1 |
| 响应方向不拆分 | `rpair_*` | 读者：curl L3–L4，Node L3，Pingora L3，其余 L1–L2 | 后端写响应的模型 `rwrite` 过近似真实上游；读者接受时读法与模型相同 | L1–L3 |
| 浏览器 client-side desync 安全条件 | `pair_browser_*`、`browser_get_only_safe` | — | Chromium/Firefox 的复用策略与源码一致；`fetch_allowed` 与 Fetch 标准和实现一致 | L1 |
| WAF 不被绕过 | `waf_no_bypass`、`msn_*`、`msa_*`、`coraza_no_bypass_*` | 宿主解析器的等级同上 | WAF 检查的就是宿主解析出的请求；规则对内容的解析与后端一致（multipart、JSON 不在模型里） | L1 |
| 缓存键可靠 | `CacheKey.ngx_default_key_sound`、`hap_key_sound` | 只读源码 | 缓存键模型与代码一致 | L1 |
| 单跳 H1 请求走私定义（K3，`SDSpec.SmugglingFree`）在 nginx 连接池与请求响应模型上成立 | 请求方向 `ImplSD.pool_sd_free`、`pool_sd_k3`、`pool_sd_k5`；响应方向 `rr_sd_free_resp`、`rr_sd_k3_resp`、`rr_sd_k5_resp`；组合 `int_secure`；定义侧 `SDSpec.smuggling_iff`、`SDGenericH1.h1_conservative`（与协议无关的 `SDGeneric.StructIntegrity` 等价） | nginx 一侧同 `pool_isolation`、`rr_e2e` 的实现精化（第 3 节、`impl-refinement.md`） | K3 就是走私：写方意图可观察（A1），外部证据的编码与归约是人工的（L1–L2），独立复核 O22 未完成；部署假设 `HostCfg`、`Bound`、`Scope`、`part`；响应方向还要求后端读者满足 `ExchangeRefines`、`r_bad = false`。逐条关系见 [`smuggling-assurance.md`](smuggling-assurance.md)、[`integration.md`](integration.md) | L4（nginx 判定与写出器）；「K3 就是走私」属规范层 |
| 走私 / bypass 见证（反方向结论） | `*_smuggles`、`*_bypass`、`*_witness` | 见证在模型上可计算 | 见证在真实系统上成立需要实测；nginx、HAProxy、Node、curl 的已复现，Go、浏览器、WAF 的没有复现，**按项目决定不再做真实环境复现** | 见证在模型层成立 |

所有结论共有的假设（部署层与实现层，见第 0.1 节）：
- 版本与配置固定，就是各 profile 文档写明的那些；
- 输入一次读完（只有 nginx 的 `ngx_rd_prefix` 和 Node 的 `node_feed` 证明了任意读切分）；
- `be_stream` 的燃料是步数上界，不是活性；
- VST/Clight 证明都是部分正确性，针对 x86-64 LP64，可信基是 CompCert 的 Clight 语义、clightgen，以及各 README 列出的 prelude 替换。

## 5. 多维证据矩阵（S / M / I / V / C / R）

第 4 节的 L1–L4 把性质不同的证据排成了一条线：一个有大量实测、只有 profile 模型的实现，和一个有全称证明、但函数模型全靠手工转写的实现，单看一个数比不出高低。下表把证据拆成六个维度分开打分（0–4）。第 4 节的「取最低」原则仍然保留：它回答的是一条结论整体最弱在哪一环。

各维度的刻度：

| 维度 | 4 | 3 | 2 | 1 | 0 |
| --- | --- | --- | --- | --- | --- |
| **S** 依赖的规约部分 | 文法与机械抽取的 RFC 文法等价，且有真实 server 对照（HTTP Garden）没有发现规约错误 | 有独立评审和需求审计，发现的问题已修 | 有需求审计，仍有待做条目 | 依据的是非规范文档或源码约定（Fetch 标准、浏览器源码） | 没有规约 |
| **M** 模型内部的证明 | 函数模型对规约（加偏差）有全称精化（iff），并有与 RFC 接收方的一致定理 | profile 加偏差的关系模型，有读法、写法与 faithful 定理 | 有定义和部分定理 | 只有定义 | 无 |
| **I** 模型与代码的对应 | 用到的部分全部有机器证明（VST/Clight） | 部分有机器证明，其余是逐状态转写 | 按源码逐状态手工转写的函数模型 | 读源码得出的 profile | 无 |
| **V** 独立验证 | 偏差见证全部在真实程序上复现，并有随机差分在 CI 里跑 | 偏差见证全部复现 | profile 在语料上做过差分实测，或部分见证复现 | 只核对过个别行为 | 无 |
| **C** 组合 | 前端、后端两种角色都接入 `compose`，并有非空见证（`NonVacuous.v`） | 至少一种角色接入 `compose` 并有配对定理 | 有一致定理但没有配对 | 只有单组件定理 | 无 |
| **R** 可复现 | 从干净检出在 CI 里构建与检查 | 有脚本可构建，但不在 CI 里（VST/Clight） | 需要手工准备外部二进制 | 只有记录 | 无 |

| 组件 | S | M | I | V | C | R | 说明 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 规约核心（`Req`、`Exec`、`Allowed`） | 4 | 4 | – | 4 | – | 4 | `spec_sound`、`spec_complete`；Garden 对照与生成测试在 CI |
| nginx 1.31.10 | 4 | 4 | 3 | 4 | 4 | 3 | 解析器和默认配置下的写出器（`create_request_bridge`）都桥接到 `implementations/nginx/proofs` 的 VST；I 仍是 3，因为 `process_connection`、unique header、跨缓冲区续读和默认以外配置的写出器只核对过源码；H2/H3 随机差分在 CI；VST 证明在 CI 的 `nginx-vst` 任务中检查 |
| HAProxy 3.5.0（untrusted） | 4 | 4 | 3 | 3 | 4 | 3 | chunk 与 Content-Length 有 VST，主解析器 Clight 进行中；见证复现 |
| Node.js / llhttp | 4 | 4 | 2 | 3 | 3 | 4 | 十八条偏差复现；只作后端 |
| Pingora 0.9.1 | 4 | 4 | 2 | 2 | 4 | 4 | 部分偏差复现 |
| curl 8.24.0（读响应） | 3 | 4 | 3 | 3 | 2 | 3 | 响应规约经过独立评审；有一致定理，没有配对 |
| Envoy 1.40.2 | 4 | 3 | 1 | 2 | 4 | 4 | profile 差分实测 |
| Tomcat 11.0.30 | 4 | 3 | 1 | 2 | 3 | 4 | profile 差分实测；只作后端 |
| Apache httpd 2.4.72 | 4 | 3 | 1 | 2 | 4 | 4 | profile 实测 |
| Go 1.27.5 net/http | 4 | 3 | 1 | 0 | 4 | 4 | 没有实测；`go_front` 还没有非空见证 |
| 浏览器 | 1 | 3 | 1 | 0 | 3 | 4 | 复用策略没有规范 |
| WAF | 2 | 3 | 1 | 0 | 3 | 4 | 只读源码 |
| 缓存（RFC 9111 部分） | 2 | 3 | – | 1 | 2 | 4 | 第三次审计后仍有 6 条待做（`validation/results/requirements-audit-3.md`） |

按这张表，投入应当集中在一条链路上，而不是把所有组件拉齐：nginx→HAProxy 两端在 M、V、C 上已经最高，只差 I。nginx 写出器在默认配置下已经有 VST 证明，剩下的主要是 HAProxy 主解析器。其余组件保持现有等级，在结论里写明它们依赖的假设即可。

## 6. 提升等级的路线

按对矩阵的影响排序：

1. **写出器的代码层证据**：配对定理大多卡在 L1，原因就在这里。nginx 默认配置下的 `ngx_http_proxy_create_request` 已经完成（`implementations/nginx/proofs` 的 VST 证明 `Verif_pcr_main.body_pcr`，桥接 `create_request_bridge`，字段行空格 `ReqFwdSp`），nginx 前端的默认配置配对定理因此升到后端的等级。剩下的是 nginx 的其他配置（keep-alive、WebSocket、`proxy_set_header`、`proxy_request_buffering off` 的分块转发）和其他前端的写出器（`hap_fwd_req`、`env_fwd` 等，以及 H2/H3 降级写出器）。
2. **HAProxy 主解析器的 Clight 证明**（进行中）：完成后，HAProxy 作后端的结论升到 L4。
3. **profile 模型的全称精化**：Envoy、Tomcat、httpd、Go 没有通往 Rocq 的通道。可行的办法是先为解析器写函数模型，再像 HAProxy、Node 那样证明它恰好等于 profile 加偏差。这样把「∀x∈T」提升到对模型的「∀x」，模型与代码之间仍然是 L1。
4. **观察粒度扩展到字段**：把 `backend` 的返回值扩展到字段列表，就能把 Host 等路由相关字段也纳入「不走私」的观察。

## 7. 闭源实现：行为证据的边界

上面的等级都以读源码或代码证明为前提。只有外部行为可观察时（闭源实现），见 [`docs/profile-inference.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-inference.md)：

- 行为证据单独记为 B0–B4，不折算成 L 等级。B3 拆成 B3a（对给定观察集，候选集合刻画完备，已达到）和 B3b（观察集对假设空间辨识完备）；HTTP/1.1 请求 profile 在接受、分帧、带关闭标志的分帧和连接轨迹观察下两者都已达到：24 个探针分离全部 9,437,184 个等价类（`ProfileEquiv.probes_separate`、`ClassCount.classes_count`、`CloseCoverage.acc_iff_trace`），并且 24 是逐位观察的下界，自适应也一样（`ClassCount.probes_optimal`）。
- 推断只能在「某个 profile 表示该实现」的前提下缩小候选，不能确立这个前提：任何有限的黑盒观察，固定探针表或自适应探测都一样，都证明不了后端在 `gamma W` 里（`Limits.backend_certifier_silent`、`adaptive_backend_certifier_silent`）。
- 有限观察能支持的结论取决于观察维度与实现假设两者。对不受限制的实现，接受信息定不下边界或读法（`Coverage.acceptance_cannot_decide_semantic`），接受观察只传递接受覆盖（`H1Infer.impl_accept_covered`）。实现满足相应的结构约束时，接受相同能定下边界（`PrefixSufficient.cps_boundary`）；实现满足与目标无关的通用语义覆盖时，接受覆盖能提升到带关闭的读法层和连接轨迹层（`CoverDecomp.cover_decomp`、`trace_decomp`）。这些约束和前提本身都是关于实现的假设，行为证据确立不了。
- 在 profile 空间内部，接受包含、语义覆盖和连接轨迹覆盖是同一个关系，由 24 个探针的逐位比较判定（`BehaviourOrder.profile_cover_iff`、`obs_leb_spec`）；这只是模型内部的判定。用于闭源实现时，Confirmed 需要通用部分和上界表示两个前提，Refuted 和 Conflict 不需要任何表示前提（BE01–BE03，见下面的可信假设矩阵）。
- 候选为空（`InferResult.infer_r` 返回 `IConflict`）说明假设空间解释不了证据，不推出软件有漏洞。

每种结论已证明的表示前提（BB10，BC10 改写）。「表示前提」是关于实现的假设，行为证据确立不了它。「充要」表示前提与结论等价，「充分」表示只证明了一个方向；只有充要的一行可以说是最弱的：

| 结论 | 表示前提 | 性质 | 定理 |
| --- | --- | --- | --- |
| 接受覆盖 | 接受观察下由某个候选 profile 表示（`Represents semA`） | 充分 | `H1Infer.impl_accept_covered` |
| 读法覆盖（含边界） | `RepresentsFull I q`，且只在 24 个探针上 `q` 接受则实现接受（`ProbeFaithful`）；未观察输入上可以多拒绝 | 充分；严格弱于旧前提 | `Coverage.impl_semantic_covered_probes`、`probe_premise_strictly_weaker` |
| 带关闭的读法覆盖 `SemanticCloseCoverage I f` | 通用部分 `SemanticCloseCoverage I lenient` 加接受覆盖 `AcceptCoverage I f` | **充要** | `CoverDecomp.cover_decomp`、`decomp_le` |
| 连接轨迹覆盖 `TraceCoverage I f` | `TraceCoverage I lenient` 加接受覆盖 | **充要** | `CoverDecomp.trace_decomp`、`CloseCoverage.semantic_close_iff_trace` |
| 通用部分 | 逐点可表示 `PointwiseRep` | 充分，严格更强（不必要） | `CoverDecomp.pointwise_close_lenient`、`pointwise_strictly_stronger` |
| 带关闭的请求序列覆盖 | 带关闭的读法覆盖 | 充分 | `CloseCoverage.semantic_close_aware`、`CoverDecomp.close_aware_of_decomp` |
| 请求流覆盖（丢掉关闭标志） | 读法覆盖 | 充分；推不出连接轨迹覆盖 | `Coverage.semantic_stream`、`CloseCoverage.forget_separates` |
| 接受相同推出边界相同 | 后缀、稳定、消耗前缀充分（profile 都满足） | 充分；去掉消耗前缀充分则不成立 | `PrefixSufficient.cps_boundary`、`ParserSpace.wellformed_cannot_decide_boundary` |
| 接受相同推出读法、关闭相同 | 上一行的结构约束不够 | — | `PrefixSufficient.boundary_not_reading`、`boundary_not_close` |
| 不变性质给出 Confirmed / Refuted | 候选空间为 profile；二选一还需要性质本身可判定 | 充要（对 `S t ∨ ¬S t`） | `PropertyVerdict.verdict_iff_decidable`、`decide_verdict_correct` |
| 两个 profile 之间的接受、语义、带关闭、轨迹覆盖 | 无（模型内部）；四者等价，由探针逐位比较判定 | 充要 | `BehaviourOrder.profile_cover_iff`、`obs_leb_spec`、`cover_verdict_any` |
| 覆盖判定 Confirmed 推出实现的连接轨迹覆盖 | 通用部分 `SemanticCloseCoverage I lenient` 加上界表示 `UpperRepresented I`（某个与探针回答一致的 profile 接受 `I` 接受的全部输入） | 充分；对固定目标不必要，对所有目标统一传递在候选非空时充要 | `Approximation.impl_trace_of_confirmed`、`BestApprox.sound_plus_iff`、`fixed_target_not_necessary` |

逐点可表示与结构约束互相独立（`CoverDecomp.wellformed_plus_not_pointwise`、`refuse_pointwise_not_stable`）。

实现表示的可信假设矩阵（BE10，BF01 与 BF10 修订）。「上界」`Upper I p`：`I` 接受的 `p` 都接受；「下界」`Lower I p`：`p` 接受的 `I` 都接受。上界与下界是两个独立的维度：缺少一侧不影响另一侧已有的保证。这些都是关于实现的假设，行为证据只能否定它们，确立不了。

| 有上界 | 有下界 | 表示能力 | 能传递到实现的结论 | 定理 |
| --- | --- | --- | --- | --- |
| 是 | 是 | 双侧近似 | 向下封闭与向上封闭的性质都可传递；若上下界接受等价，则接受行为被精确定下 | `Approximation.down_transfer`、`up_transfer`、`sandwich_exact` |
| 是 | 否 | 仅上近似 | 向下封闭的性质（覆盖类：检查器 `q` 覆盖、不多接受）；加上通用部分后得到连接轨迹覆盖 | `Approximation.down_transfer`、`upper_cover` |
| 否 | 是 | 仅下近似 | 向上封闭的性质（服务类：发送方 `q` 产生的请求都被接受） | `Approximation.up_transfer`、`lower_serves` |
| 否 | 否 | 无 profile 上下界 | 只有不依赖表示的结论：Refuted 与 Conflict | `Approximation.refuted_sound_any`、`conflict_sound_any` |

有上界当且仅当 `lenient` 是上界，有下界当且仅当 `strict` 是下界（`Approximation.upper_exists_iff`、`lower_exists_iff`）。双侧近似内部再分三种：精确表示（某个候选与 `I` 接受相同，等价于候选同时是上界和下界，`BestApprox.exact_iff_two_sided`）；严格夹逼（上下界都有但不等价）；有界但不存在最优近似（`no_greatest_lower`：两个互不可比的极大下界，`BestApprox.maximal_lower_not_unique`）。

近似的五个方面要分开看（BF10，BG01 修订）。BG07 已证明 `meet` 恰是接受集合的交（`MeetClosure.meet_inter`），所以上界集合总对 `meet` 封闭，下表不再以它为前提：

| 性质 | 上近似 | 下近似 | 定理 |
| --- | --- | --- | --- |
| 存在（某个上界或下界） | 当且仅当 `lenient` 是上界 | 当且仅当 `strict` 是下界 | `Approximation.upper_exists_iff`、`lower_exists_iff` |
| 最优者存在 | 上界集合非空时，最小上近似在数学上存在且等于所接受输入的最小接受 profile 之并（`upper_iff_minacc_all`）；构造地得到它：有上界表示时直接取候选，或者上界可判定；在显式排中律假设下，非空上界集合总有最小元 | 有下界表示时该候选就是最大下近似；一般情形下最大下近似可以不存在；在显式排中律假设下，非空下界集合有极大元 | `BestApprox.candidate_upper_is_least`、`MeetClosure.least_upper_iff_exists`、`galois_em`、`BestApprox.candidate_lower_is_greatest`、`classical_maximal_lower`、`Approximation.no_greatest_lower` |
| 唯一 | 最小上近似在接受等价下唯一；极小上近似都是最小的（`minimal_upper_least`） | 最大下近似在接受等价下唯一；极大下近似可以有多个 | `Approximation.least_upper_unique`、`MeetClosure.minimal_upper_least`、`BestApprox.greatest_lower_unique`、`maximal_lower_not_unique` |
| 可计算 | 有上界表示时，最小上近似就是推断摘要解码出的 profile | 有下界表示时，最大下近似就是推断摘要解码出的 profile | `BestApprox.least_upper_computed`、`AcceptFilter.greatest_lower_computed` |
| 有限观察可辨识 | 不可辨识：对任意有限固定观察集和任意自适应观察策略，都有两个实现观察相同，一个有上界表示，另一个没有；两个实现都可以取在结构化空间里（`WellFormedPlus`、`SemanticCloseCoverage I lenient`、`PointwiseRep`） | 同上，对下界表示 | `ConstrainedSilence.upper_rep_structured_finite_silent`、`upper_rep_structured_adaptive_silent`、`lower_rep_structured_finite_silent`、`lower_rep_structured_adaptive_silent`；不受限制空间里的 `AcceptFilter.upper_rep_finite_silent` 等；固定 24 探针的实例 `BestApprox.upper_rep_not_identifiable`、`AcceptFilter.lower_rep_not_identifiable` |

不可能性结论的范围（BH06、G03）：对不受限制的实现空间，以及对满足上述结构约束的实现空间，任何预先给定的有限观察预算都无法普遍决定上下界表示性质；更强的先验（例如实现属于已知有限族）不在此列，属于实现可信证据（BI）。伽罗瓦连接是关系形式的（G01）：只有在上界可判定的语言空间（有限语言、profile 的接受集合）上才有可执行的抽象函数，`minacc` 与 `alpha_fin` 是参考语义，更快的算法要证明与之等价（G02，`ProfileClosure.v`）。Profile v1 的回归基线是 `ProfileV1.profile_v1_baseline`（[`docs/profile-v1.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-v1.md)）。

不依赖观察的证据路线（BI，`docs/impl-evidence.md`）：实现契约 `ImplContract.Contract`（逐输入的读法一致加逐决策点上界）推出通用部分（`reads_generic`）和接受上界，从而对上界之上的每个目标确认覆盖（`contract_confirmed`）；观察只能反驳契约（`contract_refuted`）。HAProxy、nginx 模型的边界一致这一半已由源码模型证明（`hap_boundary_agree`、`ngx_boundary_agree`），接受上界仍是外部前提。BJ（`ContractEvidence.v`）：在全部输入上契约等价于 `SemanticCloseCoverage`（`contract_iff_semantic`），所以契约只有在 `choice` 来自实现的决策记录、义务由局部证明给出时才是独立证据；`hybrid_contract` 是这样一个实例，证明中不假设任何覆盖结论。BK：`IndepParser.indep` 是不调用参考执行器的独立解析器，契约 `indep_contract` 无前提，`scripts/check-indep.py` 在证明项层面审计其独立性；`implementations/nginx/bridge/ImplContractEA.v` 把契约接到 EA3（`contract_fsim`、`contract_impl_secure`），`indep_impl_secure` 是首个从独立实现到实现状态安全的集成实例。BL：功能下界 `IndepService.service_complete`（`Required ⊆ A(indep) ⊆ A(strict)`），`indep_wfplus`，`indep_least_upper`、`indep_sound_plus`、`indep_inferred`；`implementations/nginx/bridge/ImplLifecycle.v` 的生命周期安全 `indep_life_secure`、非空见证 `nonvacuous` 与集成基线 `indep_baseline`。BM：`IndepFamily.fam` 是参数化的独立实现族，两个成员最小上界不同（`fam_nontrivial`），探针答案辨识成员（`fam_identify`），并且一般地，探针答案相同当且仅当最小上界接受等价（`obs_iff_upper`）；`not_identified` 给出观测相同而完整语义不同的两个实现；`implementations/nginx/bridge/ImplFamily.v` 的 `fam_family` 是每个成员的总定理。BN（`UpperEvidence.v`）：`upper_rep_iff_infer` 把推断可信归结为一个命题（推断出的 profile 覆盖实现）；`consistency_not_coverage` 说明观测一致不推出覆盖；`shared_required_not_identified` 说明共享功能下界仍不可辨识；`class_inference`、`admissible_iff` 给出类级推断正确性；`conditional_guarantee`、`evidence_guarantee` 把归属拆成源码契约与 24 次观测（`probe_lowerb`）。BO（`ObsEvidence.v`）：观测记录与 oracle 分离，`observed_guarantee` 以实现证据、观测忠实性（显式外部假设）和可判定的适用、完整、充分检查为前提，给出由记录推断的最小上界；`unknown_inert`、`missing_insufficient` 保证未知结果不被当作接受。BP（`BlindCompare.v`）：安全入口 `infer_rec`；冻结的模型观测记录与盲推断对照 `blind_matrix`（`scripts/check-blind.py` 审计推断不读模型与 profile）；`hap_accept_bound_false`、`ngx_accept_bound_false` 说明 `AcceptBound` 在全部输入上对任何 profile 都不成立。BQ（`Expressiveness.v`）：Profile v1 的表达能力层级与残差（`rep_iff_no_residual`、`least_not_ur`、`ur_not_exact`），残差推翻域内一切契约（`residual_refutes_contract`），`scripts/check-vacuous.py` 审计 `hap_contract`、`ngx_contract` 没有下游使用，`classify` 显式区分不可表示，并区分记录冲突与模型冲突。BR（`CoreResidual.v`）：A(I) = Core ⊎ Residual（`decompose`、`canonical_unique`），扩展上界在 R 位于 A(lenient) 之外时拆成核心上的 v1 义务与残差义务（`extended_iff`），空残差时退化为 v1（`conservative_empty`）；只涉及接受集合，不推出契约或安全性质。`check-vacuous.py` 增加证明项依赖遍历。BS（`ResidualDomain.v`）：残差限制为有限类别的并，`galois`、`optimal_extended` 给出最优扩展上界；`core_parser_not_stable` 说明接受投影不保持流式稳定性。BT（`StreamRealize.v`）：`realizable_iff` 刻画可实现的接受语言，`optimal_not_realizable` 说明最优扩展语言未必可实现，`srefine_extup` 把结构化精化接到扩展上界，`zp` 是满足全部义务的独立实例。BU（`ExtContract.v`、`implementations/nginx/bridge/ExtLifecycle.v`）：`ext_life_secure` 把扩展契约经 EA3 迁移为扩展生命周期安全，`safelife_ext_empty`、`ext_life_v1` 在无类别时恢复 v1。BV（`StructOrder.v`、`implementations/nginx/bridge/ExtInstance.v`）：`ext_contract_iff` 刻画扩展契约，`struct_price` 给出保留结构的精度代价，`zq_life_secure` 是实现与参考不同的实例。BW（`StructSelect.v`、`implementations/nginx/bridge/ExtSelect.v`）：在固定有限类中，`fin_least_iff` 证明最小参考存在当且仅当极小候选构成唯一 `SEq` 类；`verdict` 以证书为输入返回无候选、唯一最优、多个极小或证据不足（`verdict_unknown_iff`），认证的参考经 `verdict_unique_life`、`verdict_many_life` 得到生命周期安全；`extat_no_least` 说明在固定 profile 的扩展参考类 `ExtAt` 中有候选不推出有最小参考（profile 可变时未定）。BX（Profile v2 的冻结基线）已退役，见 [`history.md`](history.md)。部署域的结构条件与运行时过滤见 `DeployDomain.v`。

证据需求不对称（BE03）：Refuted（某个探针上 `I` 接受而 `q` 不接受）对任意实现成立，不需要表示前提（`Approximation.refuted_sound_any`）；它否定的是所定义的覆盖性质，不推出真实软件有漏洞。Confirmed 是全称结论，有限观察确认不了（`Approximation.no_finite_confirmation`、`universal_never_confirmed`），必须依靠表示假设。准确的必要性是（BF01、BF06）：通用部分与上界表示一起是充分条件；对固定目标 `q` 它们不必要（`BestApprox.fixed_target_not_necessary`：`q = lenient` 时通用部分就够）；对「所有目标的 Confirmed 都可靠」这条统一规则，在候选非空时它们是充要条件（`BestApprox.sound_plus_iff`），候选为空时该规则空真（`sound_plus_conflict`）。
