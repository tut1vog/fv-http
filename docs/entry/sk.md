<!-- entry results-main 1897 -->
- **[事务来源 SK-I-A](sk-i-a.md)**　在两次顺序调用的 HTTP/1.1 报文模型中，当前响应的目标请求可确定，生成尝试、内容原始生产请求与状态变化执行者分别不可观察。许可与完成两个布尔值配合本地记录足以判断服务契约。普通调用对照有相同限制。
<!-- entry roadmap-done 2701 -->
| SK-I-A 事务来源（K3 归档） | L2a、L2b 不可观察，L2c 可确定，L3-Service 不可决定。L2d、L3-RFC、L3-Transaction 与 L4、L5 在该轮开放 | [研究裁决](sk-i-a.md) |
<!-- entry limitations-scope 4201 -->
- **[SK-I-A](sk-i-a.md)**　提前确认和撤权对照属于服务契约。任意计划均可对齐 HF 读方固定编号，未关联计划与报文内容，未证明完整连接可达或实现对应。
<!-- entry architecture-relations 7715 -->
| SK-I-A 服务执行与 HF 顺序关联 | 独立计算回调、生成与完成，给定 HF 读方推导后对齐槽号 | `theories/SKService.v`、`theories/SKAssociation.v` | 完整 HF 执行、程序对应、HTTP 特异性 |
<!-- entry guide-paths 9130 -->

### 事务来源 SK-I-A

从[对照表](sk-i-a.md)读起，沿 SKService 的 handle、worker、consume 检查 Q，再看 SKAssociation 的 HF 前提。
<!-- entry theorems-lines 4395 -->

## HTTP/1.1 事务来源 SK-I-A

`SKService.delivery_slot` 与 `SKService.use_observable` 给出关联和使用的正面结果。`SKService.l2`、`SKService.origin_hidden`、`SKService.l3` 分别检验处理尝试、结果来源和契约。`SKService.transfer` 比较普通调用，`SKService.bits_restore` 证明许可与完成两项联合充分。`SKAssociation.hf_slots` 在 HF 读方前提下对齐编号。见[研究范围](sk-i-a.md)。
<!-- entry results-main 1898 -->
- **[事务归属 SK-I-B](sk-i-b.md)**　两个不同目标的 GET 返回相同字节时，按完成顺序写出的模型可有同一 HF 历史和不同目标交付。按票号排序后所有调度都正确。
<!-- entry roadmap-done 2702 -->
| SK-I-B 事务归属（K3 归档） | 已对齐两次 GET 的完整 HF 历史与 SD 2.1 裁决。交叉交付的 RFC 合规性与独立安全影响仍开放 | [证明范围](sk-i-b.md) |
<!-- entry limitations-scope 4202 -->
- **[SK-I-B](sk-i-b.md)**　直接写方的 L2d 和 L3-Transaction 不可决定，固定目录的 L3-Value 可决定。L3-RFC、L3-Security、L4、L5 开放。HF 可达没有证明交叉交付符合服务器发送义务。
<!-- entry architecture-relations 7716 -->
| SK-I-B 双请求交付与 SD 2.1 | 由实际取值任务和回调产生逐字节登记 | `theories/SKTransaction.v`、`theories/SKTransactionSD.v` | 单一主机、静态目标、无缓存 |
<!-- entry guide-paths 9131 -->

### 事务归属 SK-I-B

对照[两个调度](sk-i-b.md)，先看目录选择和写出顺序，再看完整 HF 历史与 SD 2.1 对应。
<!-- entry theorems-lines 4396 -->

## HTTP/1.1 事务归属 SK-I-B

`SKBoundary.same_messages_different_contract` 限定前一轮 Q 的解释。`SKTransaction.integrity_hidden` 与 `SKTransaction.ordered_domain` 区分两种执行域。`SKTransactionSD.complete_history` 和 `SKTransactionSD.transaction_sd` 给出 HF 可达性与 SD 双向对应。`SKTransaction.value_vs_target` 对照两种契约，`SKTransaction.ordered_settles` 与 `SKTransactionSD.sd_domain_boundary` 给出收紧执行域后的决定性。见[适用前提](sk-i-b.md)。
<!-- entry results-main 1899 -->
- **[nginx 双端提前响应与交付](sk-ii-a.md)**　在单客户端、定长正文、首条上游连接的 HTTP/1.1 函数模型中，已使用且实际取自上游的内容不会在不同请求间错交，也不会混合两份上游响应。该保证无需另加客户端连接保持条件。
<!-- entry roadmap-done 2703 -->
| SK-II-A HTTP 组合安全（P0） | nginx 双端已用响应内容的交付隔离与复用前提，K2。SK-I-C 暂停 | [验收标准与优先级](sk.md)、[条件与边界](sk-ii-a.md) |
<!-- entry limitations-scope 4203 -->
- **[SK-II-A](sk-ii-a.md)**　只考察实际取自上游的已用字节。完整 SD 2.1 整链证明仍需客户端连接保持条件。未覆盖共享连接池、跨连接重试或真实程序的缓冲区对应。
<!-- entry architecture-relations 7717 -->
| SK-II-A nginx 双端交付 | 将客户端使用、代理写出步骤与源站响应区间对齐 | `implementations/whole/SKDelivery.v` | 单客户端、定长请求正文、第一条上游连接 |
<!-- entry guide-paths 9132 -->

### HTTP 组合安全 SK-II

先读[验收标准](sk.md)和[代理与源站的责任](sk-ii-a.md)，再从 SKDelivery 的 delivered_for 追溯一次真实取材，沿 before_reuse 检查前一次请求和响应何时完成。
<!-- entry theorems-lines 4397 -->

## HTTP/1.1 提前拒绝与交付 SK-II-A

`SKDelivery.configured_delivery` 证明已用字节的上游取材对应原请求，`SKDelivery.delivery_isolation` 排除拼接与分送。`SKDelivery.before_reuse` 给出追加尝试前的条件，`SKDelivery.refusal_last` 刻画拒绝响应的位置。`SKDelivery.after_refusal` 给出拒绝后不再读取的保证。见[限定域与假设](sk-ii-a.md)。
<!-- entry results-main 1900 -->
- **[共享连接交付 SK-II-B](sk-ii-b.md)**　两跳分别对齐响应边界与请求归属时，先后借用同一上游连接的不同客户端不会分到同一份响应，前一客户端断开后仍成立。两项逐连接条件已由 [DELTA-V-C](delta-v.md#v-c) 对模型的每个执行证明，计入 [SK-Q3](research-goals.md#verdicts)，总裁决仍为 OPEN。
<!-- entry roadmap-done 2704 -->
| SK-II-B 共享连接（P0） | 交付隔离的条件定理、归还与再次借出、断开后的归属保持，K2。逐连接条件已由 DELTA-V-C 证明 | [交接与断开](sk-ii-b.md) |
<!-- entry limitations-scope 4204 -->
- **[SK-II-B](sk-ii-b.md)**　两跳的局部条件由 DELTA-V-C 在多客户端模型内证明，模型只含严格客户端。取材限于本次写出注解，复用见证没有实例化全部交付前提。模型不含拒绝请求与分块的上游请求，机制前提 `PoolView.Alone` 来自源码阅读。
<!-- entry architecture-relations 7718 -->
| SK-II-B 共享连接交付 | 客户端读取、代理写出注解和 DELTA-V 借用记录 | `implementations/whole/SKPool.v` | 逐连接响应解释与实际程序对应 |
<!-- entry guide-paths 9133 -->

### 共享连接交付 SK-II-B

先看[相对已有结果的增量](sk-ii-b.md#increment)，再从 SKPool 的 DownAgree、UpAgree 读到 isolation，沿 open_return 和 reloan 检查连接交接。
<!-- entry theorems-lines 4398 -->

## HTTP/1.1 共享连接交付 SK-II-B

`SKPool.delivered_for` 从本次写出取材追到具体事务，`SKPool.across_close` 在不同历史截点证明交付隔离。`SKPool.open_return` 和 `SKPool.reloan` 分别刻画归还与再次借出。见[条件与见证](sk-ii-b.md)。
<!-- entry results-main 1901 -->
- **[HTTP/1.1 直连的无失步保证 SK-Q7](sk-q7-t4.md)**　部分正式解释允许服务器在请求到达前生成空闲超时响应，客户端按顺序关联规则会把它归给随后到达的请求，所以无条件保证不成立（S₂-生成单独为 OPEN）。没收到请求就不生成答案，并且三项内容契约成立时，任何时刻都没有 SD 2.2 失步。
<!-- entry roadmap-done 2705 -->
| SK-Q7 HTTP/1.1 直连（P0） | 合规推出线上无失步与两端计数一致，端点责任下的条件保证，空闲 408 的反例，K2。HTTP/3 待推进 | [责任与裁决](sk-q7-t4.md) |
<!-- entry limitations-scope 4205 -->
- **[SK-Q7 HTTP/1.1](sk-q7-t4.md)**　只有直连的一条连接，不含代理与连接共享。条件保证依赖端点契约：调用者只用交给自己的内容，答案来自对应请求的处理过程，来源登记忠实（`Grounded`，来源解释假设）。反例不依赖额外的来源假设（`SKH1Born.no_source`），只用到既有执行规则：来源不能指向尚未启动的请求。失步的充要条件不含 S₀ 且客户端仅达到 MUST 级的情形。没有核对任何真实服务器是否满足。
<!-- entry architecture-relations 7719 -->
| SK-Q7 HTTP/1.1 合规与 SD 2.2 | 由合规推出边界与次序，由端点责任推出来源与使用 | `theories/SKH1Ends.v`、`theories/SKH1Duty.v`、`theories/SKH1Born.v` | 直连；端点契约没有对应到真实程序 |
<!-- entry guide-paths 9134 -->

### HTTP/1.1 协议的无失步保证 SK-Q7

先看[四项责任](sk-q7-t4.md#conditions)，再从 SKH1Ends 的 ends_sent 读到 wire_fine。然后在 SKH1Duty 中对照 duty_safe 与 no_any，viol_exact 在客户端达到 SHOULD 级或采用 S₂ 时，说明两者之间只差生成的时机。
<!-- entry theorems-lines 4399 -->

## HTTP/1.1 直连的无失步保证 SK-Q7

`SKH1Ends.formal_fine` 从合规推出连接上没有失步、两端计数一致，覆盖全部正式解释，只除去 S₀ 下仅达到 MUST 级的客户端；那一种由 `SKH1Duty.heard_straight` 承担。`SKH1Duty.slot_is` 与 `SKH1Duty.queue_files` 从两端各自的事件得到答案的序号与归档。`SKH1Duty.duty_safe` 是条件保证，`SKH1Duty.viol_exact` 给出失步的精确条件（客户端达到 SHOULD 级，或采用 S₂ 的任一正式解释），`SKH1Duty.make_safe` 是 S₂-生成下的形式。`SKH1Duty.no_any` 与 `SKH1Duty.no_server` 是执行层与服务器层的反例，其中用到的 `Grounded` 由 `SKH1Born.no_source` 与 `SKH1Born.no_server_source` 去掉。`SKH1Born.unborn_viol` 说明请求启动之前生成的内容用于该请求，总是失步；它使用既有执行规则 `RR_make`（`TRMade1.RRun`）。`SKH1Duty.used_safe`、`SKH1Duty.used_pending` 与 `SKH1Duty.make_there` 说明条件不空。见[适用范围](sk-q7-t4.md)。
<!-- entry results-main 1902 -->
- **[HTTP/2 直连的无失步保证 SK-Q7](sk-q7-t15.md)**　流标识与 END_STREAM 排除了全部边界与次序上的失步，任何时刻都不会停在未定状态。客户端按流使用、服务器按流写出并如实登记时，失步恰好是用到了在请求开始之前就绑定到它的响应实例的内容；再加上绑定时机条件，每个前缀都是 `Safe`。没有找到条文描述的反例，无条件裁决为 OPEN。
<!-- entry roadmap-done 2706 -->
| SK-Q7 HTTP/2 直连（P0，S2-A 闭合） | 合规推出没有边界失步、没有未定状态、发送在读到请求之后；端点责任下的条件保证与失步的充要条件；无条件裁决 OPEN，K2 | [责任与裁决](sk-q7-t15.md) |
<!-- entry limitations-scope 4206 -->
- **[SK-Q7 HTTP/2](sk-q7-t15.md)**　只有直连的一条连接，不含推送、CONNECT 隧道、0-RTT 与缓存复用。条件保证依赖客户端按流使用的接口契约、服务器按流写出的绑定契约、来源登记忠实（`Label_by`，D9 的 R-实例，Unresolved）与响应实例的绑定时机条件；不限制预先计算内容。去掉绑定时机条件的反例只证明了模型的自由度，没有独立的行为依据。对已确认满足合规语义的执行，边界与次序不再是 SD 2.2 的证明义务，实现本身仍须验证。没有核对任何真实程序是否满足。
<!-- entry architecture-relations 7720 -->
| SK-Q7 HTTP/2 合规与 SD 2.2 | 由合规推出边界、未定状态与发送时刻，由端点责任推出来源与使用 | `theories/SKH2Duty.v` | 直连；端点契约没有对应到真实程序 |
<!-- entry guide-paths 9135 -->

### HTTP/2 协议的无失步保证 SK-Q7

先看[三项责任](sk-q7-t15.md#conditions)，再读 SKH2Duty 的 never_pending 与 said_heard，了解合规已经给出的部分。然后对照 duty_safe 与 timing_needed，viol_exact 说明两者之间只差响应实例的绑定时机。
<!-- entry theorems-lines 4400 -->

## HTTP/2 直连的无失步保证 SK-Q7

`SKH2Duty.never_pending` 与 `SKH2Duty.viol_stays` 说明合规的 HTTP/2 连接任何时刻都没有未定的边界，失步不会撤销。`SKH2Duty.said_heard` 从流状态规则推出服务器在读到请求之后才在它的流上发送。`SKH2Duty.filing_is` 与 `SKH2Duty.source_is` 把客户端与服务器的条件分解为协议规则与端点契约。`SKH2Duty.duty_safe` 是条件保证，绑定时机可以用 `Grounded2` 或 `SKH2Duty.prompt_safe` 的次序策略；`SKH2Duty.servers_safe` 是服务器层的形式。`SKH2Duty.viol_exact` 与 `SKH2Duty.viol_client` 给出失步的精确条件，`SKH2Duty.timing_needed` 与 `SKH2Duty.no_timing_server` 说明绑定时机条件在模型中不能去掉，`SKH2Duty.right_safe` 说明条件不空。见[适用范围](sk-q7-t15.md)。
<!-- entry results-main 1903 -->
- **[HTTP/2 响应实例的绑定时机 SK-Q7](sk-q7-t25.md)**　HTTP/2 现有的否定见证依赖执行模型允许把响应绑定到尚未开始的请求，HTTP/1.1 的模型不允许；同样的字节只改变绑定时刻，就在失步与 `Safe` 之间切换。采用 HTTP/1.1 的登记规则后只需两项内容契约，每条合规连接都能满足服务器责任。无条件裁决保持 OPEN。
<!-- entry roadmap-done 2707 -->
| SK-Q7 HTTP/2 绑定时机（S2-B 闭合） | 提前绑定来自模型设计；HTTP/1.1 登记规则下的条件保证与精确条件；条件不排除合规连接 | [差异与裁决](sk-q7-t25.md) |
<!-- entry architecture-relations 7721 -->
| SK-Q7 HTTP/2 两种登记规则 | HTTP/1.1 的绑定规则移用到 HTTP/2 后，时机条件不再是额外的端点策略 | `theories/SKH2Bind.v` | 直连；只比较登记规则，FS 定义未改 |
<!-- entry theorems-lines 4401 -->

## HTTP/2 响应实例的绑定时机 SK-Q7

`SKH2Bind.h1_begun` 说明 HTTP/1.1 的每次绑定都指向已经开始的请求，`SKH2Bind.bound_free` 说明 HTTP/2 的执行模型没有这条规则。`SKH2Bind.begun_safe`、`SKH2Bind.begun_servers` 与 `SKH2Bind.begun_exact` 是采用这条规则后的条件保证与精确条件。`SKH2Bind.rebind` 给出同样字节只差绑定时刻的对照，`SKH2Bind.every_conn` 说明服务器责任不排除任何合规连接。见[适用范围](sk-q7-t25.md)。
<!-- entry results-main 1904 -->
- **[HTTP/3 直连的无失步保证 SK-Q7](sk-q7-t31.md)**　SD 2.2 对 HTTP/3 的判定只需要连接规则与完成义务，不需要消息规则；任何时刻都没有未定的边界，失步不会撤销。服务器按流写出、客户端按流使用时，失步恰好是用到了被绑定到尚未打开的流的响应内容。本轮审查的提前作答见证中，有独立 RFC 解释依据的那一条（客户端先写出未知类型的完整帧）在 SD 2.1 下是失步，在 SD 2.2 下不是；`Opened` 是判定事实，与 QUIC 的流状态、是否到达、是否看到 HEADERS 和消息语义起点分别处理。独立服务器的可达域没有排除任何一条否定见证，服务器层裁决与执行层一致。无条件裁决保持 OPEN。
<!-- entry roadmap-done 2708 -->
| SK-Q7 HTTP/3 无失步保证（S3-A，评审通过） | 判定只需连接规则与完成义务；前缀保持与失步的充要条件；提前绑定见证与未知类型帧上两判据的分界；`Bound` 未排除任何否定见证 | [裁决与剩余义务](sk-q7-t31.md) |
<!-- entry architecture-relations 7722 -->
| SK-Q7 HTTP/3 的三个执行域 | 合规执行、独立服务器可达域、端点额外义务三层分别裁决，`Bound` 与 `Filed` 不混为同一前提 | `theories/SKH3Duty.v` | 直连；SD 2.2 与 FS 定义未改 |
<!-- entry theorems-lines 4402 -->

## HTTP/3 直连的无失步保证 SK-Q7

`SKH3Duty.conf22_verdict` 说明判定只需要连接规则与完成义务，`SKH3Duty.never_pending3`、`viol_stays3` 与 `prefix_safe3` 给出三种状态的前缀保持关系。`SKH3Duty.open_safe` 与 `SKH3Duty.servers_safe3` 是条件保证及其服务器层形式，前提比 `FSH3DutyEx.filed_safe` 弱（`SKH3Duty.filed_weaker`、`filed_strict`）。`SKH3Duty.viol_exact3` 给出失步的充要条件，`SKH3Duty.used_begun` 与 `opened_frame` 说明执行规则已经给出的部分。`SKH3Duty.early_record`、`rebind3` 与 `bound_early` 说明提前绑定来自执行模型、并且在独立服务器的可达域内，`SKH3Duty.ahead_split` 给出未知类型帧上 SD 2.1 与 SD 2.2 的分界（它的前提是 `Conf21` 与 `Read_out`，不含完整消息合规与 `Bound`，证据边界见报告第七节），`SKH3Duty.right_safe3` 说明条件不空。见[适用范围](sk-q7-t31.md)。
<!-- entry results-main 1905 -->
- **[三个版本的事务安全保证与目标域审计 SK-Q7](sk-q7-t41.md)**　严格实现 HTTP 之外，还需要三件本地行为：客户端把内容只用于读到它的位置对应的请求，服务器把响应只写到它所答复的请求的位置，服务器看到请求之后才为它创建响应。HTTP/2 上带隧道数据的 CONNECT、请求先于服务器首次写出到达，各有一条安全实例；完整覆盖与 TLS 对应没有证明。304 之后复用存储内容在 SD 2.2 下判为失步，已初步裁定为判据的潜在误报，不计作 NO，完整证明由 SK-Q7-E3 承接。
<!-- entry roadmap-done 2709 -->
| SK-Q7 目标域审计（FINAL-A，有条件通过并整改） | 三个版本的证明域、额外责任、解释与缺口；共同的三项工程条件；缓存复用的判据边界 | [审计与交付](sk-q7-t41.md) |
<!-- entry limitations-scope 4207 -->
- **[SK-Q7 三个版本](sk-q7-t41.md)**　保证只谈论连接上交付的内容，不含缓存复用；HTTP/2 的推送见 [SK-Q7-T52](sk-q7-t52.md)，HTTP/3 的推送没有覆盖。普通 CONNECT 只有 HTTP/2 的实例，完整对应没有证明；扩展 CONNECT 没有覆盖。0-RTT 的 TLS 对应没有证明，HTTP/3 另缺沿用非零动态表容量的情形。SHOULD 级只形式化了一部分。没有核对真实实现是否兑现三项条件。
<!-- entry theorems-lines 4403 -->

## 目标域缺口的三条见证 SK-Q7

`SKH2Reach.tunnel2_safe` 与 `SKH2Reach.early2_safe` 各给出一条安全实例：带双向隧道数据的 HTTP/2 普通 CONNECT，以及服务器还没写出任何内容时请求已经到达。它们不证明 CONNECT 的完整覆盖，也不证明 TLS 早期数据的对应。`SKH2Reach.held2_viol` 把收到 304 之后的复用登记为再次使用原线路位置：服务器责任全部满足，客户端的使用条件不满足，SD 2.2 判为失步。它标出判据没有表达授权复用，登记为潜在误报，不计作 NO；缓存的选择与验证过程没有形式化。见[审计](sk-q7-t41.md)。
<!-- entry results-main 1906 -->
- **[HTTP 事务安全：给外部读者的摘要](sk-q7-summary.md)**　在允许空闲时生成 408 的规范解释下，仅靠 HTTP/1.1 的响应顺序，不能保证响应是为当前请求生成的。三项端点充分条件在限定域内为三个版本提供保证。[验收报告](sk-q7-t48.md)给出目标域与证明域的差集、前提的三种性质和每项缺口的裁决。限定域成果已验收，原始协议层 P0 部分完成，正在补齐目标域。
<!-- entry roadmap-done 2710 -->
| SK-Q7 协议层验收（FINAL-B，限定域闭合，原始 P0 部分完成） | 冻结目标域、证明域与差集；区分 RFC 义务、工程契约与对应假设；限定域验收表与外部摘要 | [验收报告](sk-q7-t48.md) |
<!-- entry limitations-scope 4208 -->
- **[SK-Q7 的限定域](sk-q7-t48.md)**　比目标基线小，原始 P0 因此只是部分完成。HTTP/2 的推送由 [SK-Q7-T52](sk-q7-t52.md) 补上条件保证，HTTP/3 的推送由 [SK-Q7-T72](sk-q7-t72.md) 在候选接口上给出条件保证；扩展 CONNECT、经授权的缓存复用与沿用非零动态表容量没有结论；普通 CONNECT 与早期数据的完整对应没有证明。缺口全部按 P0 继续，由 SK-Q7-E1 至 E5 承接。
<!-- entry results-main 1907 -->
- **[HTTP/2 服务器推送下的无失步保证 SK-Q7](sk-q7-t52.md)**　推送的响应属于 `PUSH_PROMISE` 中的请求，不属于承诺所在流上的客户端请求。客户端按流使用、服务器按流写出并如实登记、读到客户端的请求之后才为它创建响应，则带推送的合规连接在每个前缀都没有失步。较晚解释下协议保证推送承诺先于响应发送，证明因此不需要限制推送响应的创建时机（[服务器层](sk-q7-t62.md)）。这些结论已迁移到 SD 2.3，写成 `Trusted_of`，责任没有增加（[迁移](sk-q7-e1-c.md)）。把推送内容用于另一个请求仍判为失步，留给缓存复用的研究。
<!-- entry roadmap-done 2711 -->
| SK-Q7 HTTP/2 推送（E1-A，已评审） | 带推送的合规连接；承诺的事务身份；条件保证与失步的精确条件；五个实例；三项 FS 维护需求 | [审计与证明](sk-q7-t52.md) |
<!-- entry roadmap-done 2712 -->
| SK-Q7 HTTP/2 推送的服务器层（E1-B，已闭合） | 较晚解释下无需限制推送响应的创建时机；逐步核对的服务器责任；独立服务器的条件保证与可达性；任意使用的登记；混合执行 | [证明与报告](sk-q7-t62.md) |
<!-- entry roadmap-done 2712 -->
| SK-Q7 HTTP/2 推送迁移到 SD 2.3（E1-C，已评审） | 正式合规域与候选域的对应；“发送”与“使用”两种归属时刻的全部差别；`Trusted_of` 条件保证；正式合规的独立服务器与登记；六个实例；迁移审计 | [迁移报告](sk-q7-e1-c.md) |
<!-- entry limitations-scope 4209 -->
- **[SK-Q7 的 HTTP/2 推送](sk-q7-t52.md)**　条件保证已按 SD 2.3 给出。没有覆盖推送内容的存储、匹配与复用，也没有覆盖代理转发或终止推送。SD 2.3 按“使用”判断承诺是否已存在；客户端不按流使用内容时，它与“发送”的裁决可以不同。即使每个前缀都满足 SD 2.3 的 `Trusted_of`，也不能据此推出服务器始终按事务写入正确的流，或者客户端始终按流使用内容：`SKH2Push23Ex.gap23` 违反这两项责任，最终归属仍一致（SK-Q7-O6）。来源登记是否如实仍是对应假设。没有核对真实软件。
<!-- entry theorems-lines 4404 -->

## HTTP/2 服务器推送 SK-Q7

`SKH2Push.pconf_old` 与 `SKH2Push.conf_no_promise` 说明带推送的合规连接是原有合规连接的保守扩展，原有连接中没有完整的承诺。`SKH2Push.said_standing`、`promise_parent`、`promise_once` 与 `promise_apart` 只用协议事件给出推送的归属。`SKH2PushDuty.push_exact` 与 `push_desync` 在冻结的核心上给出扩展事实提取的等价，`SKH2PushDuty.old_exact` 与 `old_kept` 说明普通请求的裁决不变，`SKH2PushDuty.old_wrong` 标出 SD 2.2 的提取在哪里不够。`SKH2PushDuty.push_safe` 是条件保证，`push_exactly`、`late_exactly` 是失步的精确条件，`late_safe` 说明在较晚的登记解释下推送不需要时机条件。`SKH2PushEx.push_normal`、`push_before`、`push_reused`、`push_refused` 与 `plain_kept` 是五个实例。见[适用范围](sk-q7-t52.md)。

服务器层：`SKH2PushServe.serves_step` 说明服务器的责任可以逐步核对，`SKH2PushServe.timing_exactly` 说明在较晚解释下协议保证承诺先于响应发送，证明无需限制推送响应的创建时机，只有客户端自己的请求还有时机条件。`SKH2PushServe.push_servers_safe` 与 `SKH2PushServe.push_conn_servers` 是独立服务器的条件保证，`SKH2PushServe.rserved` 是可达性。`SKH2PushServe.push_every_use` 为每条合规连接、任意一部分被使用的内容构造满足责任的登记，`SKH2PushServe.mixed_exactly` 逐字节给出混合执行的条件，`SKH2PushServe.old_again` 恢复没有推送时的结论。`SKH2PushServeEx.mixed_served`、`SKH2PushServeEx.late_ask` 与 `SKH2PushServeEx.misfiled` 是一个安全实例和两个去掉责任的实例。这些结论使用候选事实提取。见[服务器层](sk-q7-t62.md)。

迁移到 SD 2.3：`SKH2Push23.full_trusted23` 说明在正式合规域上，三项端点责任使每个前缀都是 `Trusted_of`，`SKH2Push23.timing23_exactly` 与 `SKH2Push23.untimed23` 是失步的精确条件。`SKH2Push23.full_there`、`SKH2Push23.full_back` 与 `SKH2Push23.nums_keeps` 给出候选执行与正式执行的对应，`SKH2Push23.viol_same` 说明裁决逐前缀等价，`SKH2Push23.late_less` 与 `SKH2Push23Ex.gap23` 说明没有按流使用这个前提时，按“使用”的裁决只会更少，而且确实可以更少。`SKH2Push23.full_servers23`、`SKH2Push23.full_served23` 与 `SKH2Push23.full_every_use23` 是正式规则下的独立服务器与登记。`SKH2Push23Ex.full_push23` 是一条满足全部正式规则的实例。见[迁移报告](sk-q7-e1-c.md)。
<!-- entry results-main 1907 -->
- **[HTTP/3 服务器推送的事务身份与条件保证 SK-Q7](sk-q7-t72.md)**　HTTP/3 推送的事务身份只由 Push ID 确定，父请求只是关联。推送数据可以先于承诺到达和读出，客户端读到承诺帧之后才使用即可。按用户裁决以“使用”（`RUse`）为候选主解释，此时推送响应的创建时机不需要限制；候选模型允许先发推送流、后发承诺，按“发送”判定会把它判为违反，这一顺序是否合规仍待 FS 核对。结论是候选来源判定（`~ QAstray`），使用 SK 候选接口，等待 FS-VI-B 的正式定义。
- **[HTTP/3 推送的服务器层与登记存在性 SK-Q7](sk-q7-t82.md)**　四种时刻解释构成偏序，`RUse` 最宽，`RSend` 与 `RTold` 不可比较。客户端先读承诺再使用（`ToldFirst`）保证推送事务已经存在、客户端已知 Push ID，但不保证它已解码被承诺的请求或核对过使用资格。时序责任可由任一端承担：客户端先读承诺，或服务器先发承诺（后者属于 PromiseFirst 研究域）。与 HTTP/2 不同，并非每条合规连接都有满足当前候选服务器责任的登记：恰在服务器读到请求之后才作答（`AnswerAfter`）的连接上才有，提前作答的合规连接没有。这项限制来自候选接口，在正式判据下不再需要（[迁移](sk-q7-e2-c.md)）。客户端的登记对独立定义、不排除推送内容的使用资格成立。
- **[HTTP/3 提前作答与推送在 SD 2.3 下的安全条件 SK-Q7](sk-q7-e2-c.md)**　服务器不必先读到请求：客户端的流上到达过一个字节之后才创建响应，就不会造成事务失步，而且这是独立服务器在全部执行上保证“创建时流已打开”所需的最弱条件，不是一切事务安全策略的最弱条件。推送与普通请求由同一个定理给出 `Trusted_of`，推送响应的创建时机不需要限制。在已认可的作答时刻解释下，每条合规的 HTTP/3 连接都有安全的登记，与 HTTP/2 没有差别。只有在仍未决的最宽解释下，服务器可以在作答时客户端尚未写入内容的流上作答；客户端随后使用这份内容时，存在任何登记都是失步的使用历史。
<!-- entry roadmap-done 2712 -->
| SK-Q7 HTTP/3 推送（E2-A，整改后闭合） | 条文审计；Push ID 事务身份；四种时刻解释；执行层条件保证与时机责任的消除；无推送时恢复 `TRMade3.Astray`（不是 SD 2.2 的完整裁决）；十一个实例；六项 FS 维护需求 | [审计与证明](sk-q7-t72.md) |
| SK-Q7 HTTP/3 推送的服务器层（E2-B，整改后闭合） | 四种解释的偏序；服务器的逐步责任；客户端读到、解码、核对三层；独立服务器的条件保证；服务器登记存在的精确条件；客户端登记；混合执行与完整实例 | [服务器层](sk-q7-t82.md) |
| SK-Q7 HTTP/3 推送迁移到 SD 2.3（E2-C，整改后闭合） | 请求起点差异的精确刻画；服务器的最弱责任；G-字节及更严时每条合规连接的登记，G-流下的精确条件；`Trusted_of` 条件保证；正式合规域中的完整实例；迁移审计 | [迁移报告](sk-q7-e2-c.md) |
<!-- entry limitations-scope 4209 -->
- **[SK-Q7 的 HTTP/3 推送](sk-q7-e2-c.md)**　条件保证已按 SD 2.3 给出，五项候选协议义务改由正式合规推出。按流使用、按流登记、流上有字节到达后才为普通请求创建响应，以及推送的时序，仍是端点责任。登记存在性依赖作答时刻的解释（[D8](fs-i-a.md)）：G-流维持未决，若采用它则要加上精确条件（`SKH3Push23Serve.hist_exact`）。承诺与推送流的先后（[D14](fs-i-a.md#d14)）也维持未决，两种顺序分别给出结论。来源登记与使用登记是否如实是对应假设；登记存在性的构造按帧补登记，没有证明同一份多帧响应共享唯一的真实处理实例。解码忠实只针对已经交出的解码结果，实际 QPACK 阻塞与恢复归 E4。独立服务器的量化只到连接规则，没有含消息规则。没有覆盖推送内容的使用资格、存储与复用（E3），没有覆盖代理推送，没有核对真实软件。[E2-A](sk-q7-t72.md) 与 [E2-B](sk-q7-t82.md) 中标注候选接口的陈述保留原来的范围。
<!-- entry theorems-lines 4404 -->

## HTTP/3 服务器推送 SK-Q7

`SKH3Push.tx` 以 Push ID 为推送事务的身份，`SKH3Push.tx_stream` 说明一个事务只有一个承载流，`SKH3Push.stands_blind` 说明判定与父请求无关。`SKH3Push.push_safe3` 在按流使用、按流登记、普通请求的创建时机与所选解释的推送责任下给出每个前缀满足 `~ QAstray`，`SKH3Push.qastray_stays` 说明失步不可撤销。`SKH3Push.timing_exactly3` 与 `SKH3Push.push_untimed3` 说明按“使用”判定时推送响应的创建时机不进入失步条件。`SKH3Push.old_same3` 说明没有推送时执行恢复、候选裁决恢复 `TRMade3.Astray`；它以 `Begun` 为普通请求的起点，SD 2.2 的正式判据 `FSJoinGap.Astray_open` 以 `Opened` 起算，所以这不是与 SD 2.2 完整裁决的等价，只有 `Astray_open` 推出 `Astray` 一个方向（`SKH3PushServe.open_old`）。`SKH3PushEx.data_first_late` 与 `SKH3PushEx.data_first_strict` 说明先发推送流、后发承诺在两类解释下的不同裁决。见[审计与证明](sk-q7-t72.md)。

服务器层：`SKH3PushServe.astray_order` 与 `SKH3PushServe.use_weakest` 给出四种解释的偏序，`SKH3PushServeEx.made_early_split` 与 `SKH3PushServeEx.send_told_apart` 说明包含严格。`SKH3PushServe.serves3_step`、`serves3_act` 与 `serves3_iff` 说明服务器责任只看自己的历史、可以逐步核对，`SKH3PushServe.server_carries` 说明服务器先发承诺时客户端不必等待。`SKH3PushServe.known_first_told`、`SKH3PushServeEx.blocked_not_known` 与 `known_not_vetted` 区分读到、解码与核对。`SKH3PushServe.push_servers_safe3` 是独立服务器的条件保证，`old_again3` 在没有推送时给出 `~TRMade3.Astray`，`old_again_open` 由此给出 SD 2.2 的 `~Astray_open`。`SKH3PushServe.every_conn3` 是满足当前候选服务器责任的登记存在的精确条件，`SKH3PushServeEx.ahead_no_record` 是没有这种登记的合规连接（SD 2.2 下它仍安全，见 `SKH3Duty.ahead_split`），`SKH3PushServe.every_use3` 是客户端登记。`SKH3PushServeEx.mixed_safe` 与 `full3_all` 是混合执行与完整实例。见[服务器层](sk-q7-t82.md)。

迁移到 SD 2.3：`SKH3Push23.astray_exact` 说明候选裁决只比正式裁决多判一种情形，即客户端打开了流但还没有写出消息帧时创建的响应，`SKH3Push23.cand_trusted` 说明候选接口下安全的都是 `Trusted_of`。`SKH3Push23Serve.comes_weakest` 说明“流上到达过字节”是独立服务器保证“创建时流已打开”的最弱局部要求。`SKH3Push23.conf_trusted` 与 `SKH3Push23.viol_when` 是条件保证与失步的精确条件，`SKH3Push23Serve.servers_trusted` 与 `SKH3Push23Serve.pulled_trusted` 是独立服务器的版本。`SKH3Push23Serve.every_conn23` 与 `SKH3Push23Serve.every_hist23` 给出登记存在性，使用保持原来的时刻；`SKH3Push23Serve.hist_exact` 是任意作答时刻下的精确条件，`SKH3Push23Ex.late_none` 是 G-流下一段没有安全登记的使用历史。`SKH3Push23Ex.gap_regression` 是提前作答的回归，`SKH3Push23Ex.full_formal` 与 `SKH3Push23Ex.usual_both` 是正式合规域中被实际使用的实例。见[迁移报告](sk-q7-e2-c.md)。
<!-- entry architecture-relations 7722 -->
| SK-Q7 HTTP/3 推送的候选登记 | 在冻结的 HTTP/3 传输上加 Push ID 事务身份与推送流的登记，四种时刻解释作为参数；无推送时映射回 HTTP/3 的登记执行与 `TRMade3.Astray` | `theories/SKH3Push.v`、`theories/SKH3PushEx.v` | 候选接口，FS-VI-B 给出正式定义；直连；没有服务器层 |
| SK-Q7 HTTP/3 推送的服务器层 | 在 SKH3Push 之上给出服务器的逐步责任、独立服务器的执行域、客户端的三层知情与两种登记的构造 | `theories/SKH3PushServe.v`、`theories/SKH3PushServeEx.v` | 候选接口，E2-C 迁移到 FS-VI-B；复用 FSEarly 的视图与 `SKH2PushServe` 的通用责任 |
| SK-Q7 HTTP/3 推送到 SD 2.3 的迁移 | 把 SD 2.3 的执行映射为候选执行并比较两种裁决；候选义务由正式合规推出；从保留原时刻的历史构造登记 | `theories/SKH3Push23.v`、`theories/SKH3Push23Serve.v`、`theories/SKH3Push23Ex.v` | 直连；不改动两端定义；安全结论写作 `Trusted_of` |
<!-- entry guide-paths 9135 -->

### HTTP/3 服务器推送 SK-Q7

先看[条文审计](sk-q7-t72.md)中“承诺先于推送流”没有 MUST 的发现，再读 SKH3Push 的 tx、Stands3 与四种解释。然后对照 push_safe3 与 timing_exactly3，最后用 SKH3PushEx 的 data_first_late 与 data_first_strict 看两类解释的分界。

服务器层先读 [SK-Q7-T82](sk-q7-t82.md) 第一节的结论与第四节的三层知情，再看 every_conn3 与 ahead_no_record 的对照，并与 SKH3Duty.ahead_split 一起读：前两者刻画当前候选服务器责任，后者说明同一连接在 SD 2.2 下安全。

最后读 [SK-Q7-E2-C](sk-q7-e2-c.md) 第一节，它回答这项限制从何而来。证明从 SKH3Push23 的 astray_exact 开始，再看 SKH3Push23Serve 的 comes_weakest 与 every_hist23，最后对照 SKH3Push23Ex 的 gap_regression 与 late_none。
<!-- entry results-main 1907 -->
- **[授权的缓存复用 SK-Q7](sk-q7-e3-a.md)**　为一个请求产生的响应，后来经缓存回答另一个请求：RFC 9111 的授权与连接没有失步合起来，保证内容与每个 304 都为登记的请求产生。在已形式化的规则下两个条件互不蕴含：授权可以与验证响应的事务错配同时成立。SD 2.3 不必扩展，复用应记为读取存储的表示，而不是再次使用线路字节。组合定理对三个版本成立
- **[缓存历史上的内容保证 SK-Q7](sk-q7-e3-b.md)**　连接没有失步、缓存按实际状态选择响应、源站生成时如实，则经强标签 304 确认后复用的正文，与源站生成这个 304 时的表示一致，三个版本都成立。它不说明最终使用时内容仍是最新的。三项责任不能互相代替：源站如实、缓存守规时，交付错误的 304 仍会让从未对应当前资源的正文通过验证。失效之前发出的请求，其响应在失效之后到达时，可以把旧内容带回缓存
- **[部分响应的安全合并 SK-Q7](sk-q7-e3-c.md)**　同一资源、同一强标签、如实的范围位置与明确给出的总长度，四项同时成立时，合并内容就是该资源的同一份内容；去掉强标签、同一资源或总长度中的任一项，都有各响应均如实而合并内容错误的反例。在正文一致性方面，具有共同强标签的补全提供与强标签 304 验证相似的时间保证，授权、字段更新与失效解除不在此列。写后一致性不能只依赖失效标记：在所限定的模型中，仅凭写入前发出的交换，无法排除写入后内容已经改变
- **[中断响应与推送的写后内容 SK-Q7](sk-q7-e3-c2.md)**　在所限定的观察中，连接事件与时刻不足以判断一份推送响应是否早于某次写入；携带承诺的请求在写入之后发起，而推送在它开始之后才生成；写入之后另有一次由客户端发起的强标签验证；或如实的 `Date` 晚于写入。三者任一即可恢复保证。未读完的响应是否为该请求产生，在 HTTP/2 与 HTTP/3 中由没有失步与取用登记推出，在 HTTP/1.1 中由两端已有的责任推出。以日期代替强标签合并时，还要求源站如实维护修改时间、时钟可靠，以及各请求选中同一份表示
- **[未完成响应的续传与复用 SK-Q7](sk-q7-e3-c3.md)**　HTTP/1.1 连接中断后，缓存继续使用已收到的部分，并用另一次请求补全时，只要两端合规、服务器遵守原有的责任（先读到请求再生成响应，并放在该请求的位置上），内容的归属就正确，不需要新的责任。服务器放错位置时，合并的内容可以属于另一个请求，而连接看上去没有失步。来源保证只需要加在实际使用的内容上。按日期合并时，保留原始响应的日期证据足以保证正确；仅凭 304 更新后的存储字段，不能普遍推出两部分属于同一份内容
- **[中断与重置之后的内容归属 SK-Q7](sk-q7-e4-a.md)**　三个版本中，连接关闭、丢失或流重置都不改变客户端已收到内容的归属（HTTP/2 限合规的执行）。缓存已经登记的内容，不会因为连接随后中断或出错而失去归属，仍可支撑之后获得授权的答案；新增的使用要重新检查，授权、源站与验证器条件不变，也不保证资源仍为最新。HTTP/3 中，服务器重置流与客户端得知重置是两件事，客户端不能从自己的观察判断前者
- **[早期数据的接受、拒绝与重发 SK-Q7](sk-q7-e4-b.md)**　在传输层按序交付被接受的早期数据、客户端在读到服务器数据之前得知结果的前提下，接受早期数据不改变事务归属的分析，原有条件保证可以原样引用（HTTP/3 限记住的 QPACK 容量为零）。早期数据被拒绝后，只有重新开始的客户端，其连接记录才如实；沿用原有状态时，记录会把被拒绝的请求当作已经收到并作答。被拒绝的尝试是服务器什么也没有收到的一类中断，不是普通中断。重发的事务身份要带上第几次执行，位置会重复。恰好执行一次不在结论之内
<!-- entry roadmap-done 2712 -->
| SK-Q7 授权的缓存复用（E3-A，整改后闭合） | 独立于 SD 的复用授权；与 SD 2.3 的组合保证；304、推送复用、错归的 304 与 `gap23` 的 HTTP/2 实例；不启动 SD 2.4 的裁决 | [证明与报告](sk-q7-e3-a.md) |
| SK-Q7 缓存的动态状态与授权历史（E3-B，整改后闭合） | 带时间的缓存历史；独立的资源状态；生成时真实性与归属分开；写后失效；三个版本的提取与实例；部分响应保留为 P0 义务 | [证明与报告](sk-q7-e3-b.md) |
| SK-Q7 完整的动态授权与部分响应安全（E3-C，有条件通过并整改） | 统一的授权与多候选选择；当前交付与后续复用；写后保证及其下界；部分响应的合并条件、反例与缓存历史；中断响应的连接提取由 E3-C2 完成 | [证明与报告](sk-q7-e3-c.md) |
| SK-Q7 中断响应、联合合并与推送写后保证（E3-C2，整改后闭合） | 三个版本的中断响应提取；同一 HTTP/1.1 连接上合并两个 206；中断的多部分响应与日期强验证器的使用条件；推送写后保证的三项充分条件与证据不足的证明 | [证明与报告](sk-q7-e3-c2.md) |
| SK-Q7 HTTP/1.1 未完成响应的归属与缓存历史闭合（E3-C3，整改后闭合，E3 阶段验收通过） | 归属由已有端点契约推出；三个版本统一的来源与内容定理；中断的多部分响应与日期条件进入缓存历史；三个版本的续传合并实例 | [证明与报告](sk-q7-e3-c3.md) |
| SK-Q7 中断、关闭与重置之后的内容归属（E4-A，整改后闭合） | 三个版本的归属保持；到达、读取、使用与丢弃分开；对已登记的内容，连接一级的可信条件只需在最后一次登记之前成立；HTTP/3 的迟到数据与得知时刻 | [证明与报告](sk-q7-e4-a.md) |
<!-- entry limitations-scope 4209 -->
- **[SK-Q7 的缓存复用](sk-q7-e3-b.md)**　SD 2.3 不会发现客户端从缓存里取错了内容，这由独立的授权关系检查。内容一致的结论只到 304 生成的时刻，要求源站如实、强实体标签与没有失步，不推出最终使用时内容仍是最新的；以新鲜度为理由的复用只有过去时刻的结论。写后保证另需两个次序条件，RFC 9111 §4.4 没有明文规定它们。时钟由实例选定，推送窗口是参数。部分响应的合并结论见 [E3-C](sk-q7-e3-c.md)、[E3-C2](sk-q7-e3-c2.md) 与 [E3-C3](sk-q7-e3-c3.md)：HTTP/1.1 中未完成响应的归属依赖服务器遵守端点契约，SD 2.3 的事实提取只为完整读出的响应登记取用，不会报告这类错误使用；中断的多部分响应与日期条件的历史使用 SK 自己的定义，HF 的存储规则还没有对应的情形（FS-S13 至 FS-S15，P0），它们的实例没有接到具体连接；HTTP/3 推送响应没有合并实例。日期的结论假设源站如实维护修改时间。推送的写后保证取决于服务器的生成次序与父请求的时刻、写入之后的验证或如实的时钟，没有核对任何软件。弱标签、共享缓存与代理，以及具体软件没有覆盖
- **[SK-Q7 的中断与重置](sk-q7-e4-a.md)**　只覆盖直连。最后一次登记之后新增的使用没有保证，需要重新检查连接条件。HF 没有 HTTP/3 客户端得知重置的事件，也不允许重置之后有数据到达；这两点由 SK 自己的定义补充，与 RFC 9000 §3.2 的对应来自规范阅读（FS-S17，P0）。补充执行到原有执行的转换不保持到达历史，也没有证明合规与 SD 2.3 裁决普遍保持。早期数据、TLS 对应、记住的非零动态表容量、SETTINGS 次序、只写出半个帧与 CONNECT 没有覆盖
- **[SK-Q7 的早期数据](sk-q7-e4-b.md)**　只覆盖直连。传输层的四项保证（决定先于处理、得知先于读取、接受则按序全部交付、拒绝则全部不交付）与 TLS 接口告知上层都是假设。会话模型以抽象参数表达，只在到达字节的命名上接到 HF，形式对应由 FS-S18（候选）承接。HTTP/3 记住的非零 QPACK 容量属于 G6。不判断重放与重复执行，没有核对任何软件
<!-- entry architecture-relations 7722 -->
| SK-Q7 缓存复用与 SD 2.3 的组合 | HF 的 RFC 9111 规则给出复用授权，SD 2.3 给出每次交换的来源；经“已取用的交换”连接 | `theories/SKReuse.v`、`theories/SKReuseSD.v`、`theories/SKReuseEx.v` | 登记忠实；源站如实；执行中没有时钟 |
| SK-Q7 缓存历史与 SD 2.3 的组合 | 缓存的状态转移作用于实际存储；每个版本从连接读出交换与生成时刻；资源状态独立于两者 | `theories/SKCacheRun.v`、`theories/SKCacheLink.v` | 登记忠实；源站生成时如实；时钟为参数；不含部分响应 |
| SK-Q7 部分响应与缓存历史的组合 | 存储单元扩展为一组响应；HF 的范围语义给出字节位置；同一资源与强标签把各部分连到一份内容 | `theories/SKCacheGrant.v`、`theories/SKPart.v`、`theories/SKPartRun.v`、`theories/SKPartLink.v` | 与上一行相同；连接上只读出完整收到的响应 |
| SK-Q7 中断响应与缓存历史的组合 | 交换在连接的某个时刻读出，完整与开头互斥；HTTP/3 的流末尾先于使用；推送的生成次序作为单独的条件 | `theories/SKCut.v`、`theories/SKCutOne.v`、`theories/SKCutLink.v` | 与上一行相同；HTTP/1.1 的未完成响应另需为该请求产生，由端点契约推出 |
| SK-Q7 未完成响应的归属与统一的缓存历史 | 来源保证加在一次使用上，不加在整条连接上；HTTP/1.1 由端点契约提供，HTTP/2 与 HTTP/3 由没有失步与取用登记提供；日期以收到时的响应为准 | `theories/SKTurn.v`、`theories/SKPartSide.v`、`theories/SKHistRun.v`、`theories/SKHistLink.v` | 端点契约、源站与日期如实、登记忠实 |
| SK-Q7 连接生命周期与缓存历史的组合 | 每条连接的执行分成最后一次登记之前与之后两段，可信条件只加在前段；HTTP/3 的接收侧事件先投影回原有执行，再接到同一保证 | `theories/SKStay.v`、`theories/SKStop3.v`、`theories/SKLife.v` | 早期数据、传输层对应、代理、具体软件 |
| SK-Q7 早期数据与连接记录 | 一条带早期数据的连接按四个时刻分段；记录是一条或两条执行，按全连接的写出次序判断是否如实；如实的记录再接到原有定理 | `theories/SKEarly.v`、`theories/SKEarlyHF.v`、`theories/SKEarlyEx.v` | 传输层保证为假设；与 HF 事件的形式对应（FS-S18）；G6；代理与具体软件 |
<!-- entry guide-paths 9135 -->

### 授权的缓存复用 SK-Q7

先读[报告](sk-q7-e3-a.md)第一节与第四节。证明从 SKReuse 的 AuthorizedReuse 开始，再看 SKReuseSD 的 two_uses 与 reuse_whole，最后对照 SKReuseEx 的 checked_reuse 与 crossed_304。

缓存随时间变化的部分读[E3-B 报告](sk-q7-e3-b.md)第一节。证明从 SKCacheRun 的 step 与 checked_content 开始，再看 SKCacheLink 的 reads 与 history_checked，最后对照 SKCacheLinkEx 的两个实例。

部分响应读[E3-C 报告](sk-q7-e3-c.md)第一节与第五节。证明从 SKPart 的 one_body 与 merged_whole 开始，再看 SKPartRun 的 grant_answers 与 fill_while_waiting，最后对照 SKPartEx 的三个反例。授权与写后保证从 SKCacheGrant 的 Grant 与 read_after_write 开始。

中断的响应与推送的写后保证读[E3-C2 报告](sk-q7-e3-c2.md)第一节与第八节。证明从 SKCut 的 verdict 与 SKCutLink 的 cut_own 开始，再看 push_after_write，最后对照 SKPushWriteEx 的 pushed_early 与 no_telling。中断的多部分响应与日期分别从 SKPartMany 的 many_true 与 SKPartDate 的 dates_agree 开始。

未完成响应的归属与续传读[E3-C3 报告](sk-q7-e3-c3.md)第一节至第六节。证明从 SKTurn 的 turned_server 与 put_own 开始，再看 SKHistLink 的 all_at_once，最后对照 SKTurnEx 的 mended_right 与 mended_wrong。日期条件看 SKHistRun 的 Date_link 与 SKHistEx 的 date_lent。

中断与重置之后的归属读[E4-A 报告](sk-q7-e4-a.md)第一节与第八节。证明从 SKStay 的 cut1_still 与 cut2_reset 开始，再看 SKLife 的 life_at_once，最后对照 SKStayTwoEx 的 two_life。HTTP/3 的得知时刻看 SKStop3 的 early_run 与 SKStayThreeEx 的 unseen_reset。

早期数据读[E4-B 报告](sk-q7-e4-b.md)第一节与第五节。证明从 SKEarly 的 acc_one 与 rej_fresh 开始，再看 rej_carry 与 faithful_follows，最后对照 SKEarlyHF 的 one_named 与 SKEarlyEx 的 carried_wrong、refused_resent。
<!-- entry theorems-lines 4404 -->

## 授权的缓存复用 SK-Q7

`SKReuse.AuthorizedReuse` 只由 RFC 9111 规则定义复用授权，`SKReuse.kept_from` 说明内容始终来自最初的交换。`SKReuseSD.two_uses` 说明把复用记成线路字节的再次使用，在三个版本中都不可信任。`SKReuseSD.reuse_whole` 是授权与没有失步的组合保证，`SKReuseSD.reuse_current` 在归属正确的交换如实、强标签与 304 验证下，给出正文与那次条件请求所选的表示一致，`SKReuseSD.reuse_whole2` 是 HTTP/2 形式。`SKReuseEx.crossed_304` 与 `SKReuseEx.pushed_refused` 说明两个条件互不蕴含。

缓存的历史：`SKCacheRun.real_permit` 说明历史中的使用都有上述授权关系中的许可（`SKReuse.Permit`），不含多候选选择，`SKCacheRunEx.not_this_cache` 说明反过来不成立。`SKCacheLink.all_own` 从没有失步得到归属，`SKCacheLink.history_checked` 是三个版本的主要结论，`SKCacheLink.history_content` 与 `SKCacheLink.history_after_write` 分别给出其他使用理由与写入之后的保证。`SKCacheLinkEx.confirmed_then_written`、`SKCacheOneEx.confirmed1` 与 `SKCacheThreeEx.confirmed3` 是三个版本的实例，`SKCacheThreeEx.pushed3` 是推送的复用，`SKCacheLinkEx.true_but_crossed` 说明源站如实不能代替归属。`SKCacheRunEx.stored_after_write` 与 `SKCacheRunEx.lifted_after_write` 说明写后保证的两个次序条件不能去掉。见[适用范围](sk-q7-e3-b.md)。

完整的动态授权：`SKCacheGrant.Grant` 是三种使用理由的统一关系，`SKCacheGrant.grant_authorized` 说明它与 `SKReuse.AuthorizedReuse` 只差候选的次序。`SKCacheGrant.own_check` 与 `SKCacheGrant.read_after_write` 给出等待期间的内容与写后内容，`SKCacheGrant.no_evidence` 是限定模型中的必要性下界；写后保证只适用于客户端发起的交换。

部分响应：`SKPart.one_body` 与 `SKPart.merged_whole` 是合并定理，`SKPartEx.mixed_weak`、`SKPartEx.mixed_targets` 与 `SKPartEx.guessed_length` 说明条件不能去掉。`SKPartRun.grant_answers`、`SKPartRun.fill_while_waiting` 与 `SKPartRun.pread_after_write` 把它放进缓存历史，`SKPartLink.linked_answers`、`SKPartLink.linked_fill` 与 `SKPartLink.linked_after_write` 接到三个版本的连接。`SKPartThreeEx.short_as_whole` 说明 HTTP/3 的响应必须读到流的末尾。见[适用范围](sk-q7-e3-c.md)。

中断的响应：`SKCut.verdict_apart` 说明四种接收状态互不重叠，`SKCutLink.cut_own` 给出三个版本中已收到内容的归属，`SKCutLink.grant_ended` 说明 HTTP/3 的流末尾先于使用。`SKCutLink.cut_answers`、`SKCutLink.cut_fill` 与 `SKCutLink.cut_after_write` 是缓存历史中的结论，`SKPartOneEx.merged1` 是同一连接上合并两个 206 的实例，`SKCutOneEx.cut_unturned` 说明 HTTP/1.1 的归属条件不能由没有失步代替，它不是错误交付的实例。`SKPartMany.many_true` 与 `SKPartMany.cut_whole` 处理中断的多部分响应，`SKPartDate.dates_agree` 与 `SKPartDate.dated_whole` 处理日期验证器，`SKPartDateEx.other_variant` 说明日期不区分同一资源的不同表示。

推送的写后保证：`SKCutLink.push_after_write`、`SKCutLink.asked_after_write` 与 `SKPartDate.making_after` 是三项充分条件，`SKPushWriteEx.no_telling` 说明在指定的观察中，连接事件、取用与时刻不足以判断。见[适用范围](sk-q7-e3-c2.md)。

未完成响应的归属与统一的缓存历史：`SKTurn.turned_server` 由合规与服务器的三项责任推出 HTTP/1.1 中未完成响应的归属，`SKTurn.put_own` 说明来源保证只需要加在登记使用的内容上。`SKPartSide.cut_part` 与 `SKPartSide.side_use` 说明把这样的使用登记到 `TRPart1.part_side` 后，失步恰好是原有的失步或用错了请求。`SKHistRun.hist_answers` 是含中断的多部分响应与日期条件的缓存历史结论，`SKHistLink.all_at_once` 把授权、来源、完整与内容接到三个版本的同一组执行。实例为 `SKTurnEx.mended_right`、`SKMendTwoEx.two_mended`、`SKMendThreeEx.three_mended` 与 `SKHistEx.many_kept`、`SKHistEx.dates_kept`。`SKTurnEx.mended_wrong` 说明服务器违反责任时没有失步的判断不能代替归属，`SKHistEx.date_lent` 说明仅凭 304 更新后的日期字段不够，`SKHistEx.lent_apart` 说明日期条件拒绝这次合并。见[适用范围](sk-q7-e3-c3.md)。

中断、关闭与重置之后的归属：`SKStay.cut1_still`、`SKStay.lost_unread` 与 `SKStay.cut2_reset`、`SKStay.whole2_reset` 说明 HTTP/1.1 与 HTTP/2 的客户端已有的开头或完整响应保持不变。`SKStop3.early_run` 把含迟到数据的 HTTP/3 执行对应到“写出后立即到达”的原有执行，保持读取结果而不保持到达历史，`SKStop3.told_reads_no_more` 与 `SKStop3.verdict_told` 给出客户端得知重置之后的结论。`SKLife.life_at_once` 只对最后一次登记之前的连接要求 `SKTurn.Backed`，其余条件与结论同 `SKHistLink.all_at_once`。实例为 `SKStayOneEx.one_life`、`SKStayTwoEx.two_life`、`SKStayThreeEx.three_life`；`SKStayThreeEx.unseen_reset` 说明客户端看不到服务器的重置。见[适用范围](sk-q7-e4-a.md)。

早期数据的接受、拒绝与重发：`SKEarly.acc_one` 与 `SKEarly.acc_any_run` 说明接受且客户端继续原有状态时，记录就是原有执行。`SKEarly.rej_fresh`、`SKEarly.attempt_silent` 与 `SKEarly.rej_no_use` 说明拒绝后重新开始的记录如实，被拒绝的尝试中没有到达、读取与使用；`SKEarly.silent_attempt` 与 `SKEarly.not_attempt` 说明这类尝试恰好是服务器什么也没有收到的执行。`SKEarly.rej_carry`、`SKEarly.carry_names_rejected` 与 `SKEarlyHF.one_named`、`two_named`、`three_named` 说明沿用原有状态的记录把被拒绝的字节当作已到达，`SKEarly.faithful_follows` 说明有字节到达时如实的记录恰好在拒绝时重新开始。`SKEarly.resent_use` 给出重发的身份。实例为 `SKEarlyEx` 的六条会话。见[适用范围](sk-q7-e4-b.md)。
