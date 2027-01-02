<!-- entry results-main 2085 -->

- **HTTP/3 推送的乱序到达本身不造成失步，在承诺存在之前使用才会（FS-VI-B）。** 被承诺的请求以 Push ID 为身份，与承载响应的流、父请求分开表达；同一 Push ID 的多次承诺仍是一个事务（`FSH3PushConf.one_stream`、`FSH3PushConf.told_same_`）。候选以客户端使用响应的时刻为界，它恰好是最宽的读法加上“不能事后修复”（`FSH3Push23.use_is`）。连接层合规且已送达的内容读完（`Linked`）、服务器如实归档（`Filed`）并只为已到达的请求创建响应（`Timely_open_`）、客户端按流使用（`By_lane`）时，客户端等待承诺与服务器先发承诺，有一项就能保证安全（`FSH3PushMsg.linked_safe`）。同一读法用于 HTTP/2 时，合规且按流使用的执行判定不变（`FSPush23Use.verdict_use2`）；跨版本的统一设计已获接受，正式统一的判据见 FS-VI-C。三种状态与五项核心都不需要改变。RFC 9114 是否允许服务器先发推送流、后发承诺，维持 Unresolved（D14），候选的定义不依赖答案。SD 2.3 已于 2027-01-02 发布，见 [`sd2-3.md`](sd2-3.md) 与 [`fs-vi-b.md`](fs-vi-b.md)。

<!-- entry theorems-lines 4585 -->
## HTTP/3 推送与 SD 2.3 候选（FS-VI-B）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSH3PushConf.units_alike`、`FSH3PushConf.sections_alike` | 含推送流与承诺时，两端读法一致；解码结果与到达顺序无关 | `FSH3PushConf.PushConf` |
| `FSH3PushConf.one_stream`、`FSH3PushConf.frame_after_id`、`FSH3PushConf.told_same_` | 一个 Push ID 只在一条推送流上；Push ID 先于帧；重复承诺的字段相同 | 同上 |
| `FSH3Push.exact23`、`FSH3Push.lawful23` | 候选提取下，冻结的核心 ⇔ 没有失步；满足组合框架的要求 | 登记执行 |
| `FSH3Push23.astray_chain`、`FSH3Push23.use_is` | 四种登记时刻的强弱；使用时的读法恰好是最宽读法在每个前缀上的判定 | 登记执行 |
| `FSH3Push23.astray_stays`、`FSH3Push23.viol_stays` | 归属错误不可撤销；完整的失步不可撤销 | 登记执行；后者另需两端读法一致 |
| `FSH3PushMsg.push_verdict`、`FSH3PushMsg.push_settled_` | 失步恰好是归属错误；没有 `Pending` | `FSH3PushMsg.Linked` |
| `FSH3PushMsg.linked_safe` | 客户端等待承诺（`Waits`）或服务器先发承诺（`PromiseFirst`），则安全 | `Linked`、`Filed`、`Timely_open_`、`By_lane` |
| `FSH3PushOld.full_new`、`FSH3PushOld.full_old`、`FSH3Push23.split22` | 没有推送时与 SD 2.2 的正式域一致；归属错误恰好分为旧有的与推送的 | 见陈述 |
| `FSH3PushServe.conn_servers`、`FSH3PushServe.full_servers`、`FSH3PushServe.server_safe` | 对始终合规的独立服务器量化，分连接层与完整消息层；服务器责任加客户端责任推出安全 | 消息层要求 `qr <> SentR`；`Read_out` 是外加的共同执行条件；安全结论另需 `By_lane`，以及客户端等待承诺或服务器先发承诺 |
| `FSPush23Use.same_use2`、`FSPush23Use.verdict_use2`、`FSPush23Use.same_use3` | HTTP/2 上使用时与发送时两种读法相同；HTTP/3 上服务器先发承诺时也相同。这是对照结果，HTTP/2 的正式切换见 FS-VI-C | 合规，客户端按流使用 |

<!-- entry limitations-scope 4265 -->
- **HTTP/3 推送与 SD 2.3 候选（FS-VI-B）**：本阶段的安全判定使用当时的候选事实提取，正式的定义见 [SD 2.3](sd2-3.md)。RFC 9114 是否允许服务器先发推送流、后发承诺，维持 Unresolved（F-H3-5，D14），两种顺序都已覆盖；只在先发承诺时成立的结论须写明条件，只在另一种顺序下出现的违反不能作为 RFC 允许失步的证据。HTTP/2 在本阶段仍以发送时刻为界，切换与精确差异见 FS-VI-C。没有推送的一般旧执行须满足 `FSH3Push23.No_stray_frame` 才能直接对应。推送流的编号由参数给出。两条推送流使用同一 Push ID、或同一 Push ID 的字段不同，属于合规域之外，判定是否可信见 FS-VI-C（F-H3-3，归入 SD23-O1，已闭合）。判定为安全不表示客户端已解码或核实承诺；等待承诺的状态本身也不能推出没有失步。不含推送内容的存储与复用，也不含代理怎样处理承诺；代理提前取用尚无承诺的推送字节，没有完整的组合语义。具体执行只用 QPACK 静态表。来源登记是否如实，仍是对应假设。

<!-- entry roadmap-done 2865 -->
| FS-VI-B：HTTP/3 推送与 SD 2.3 候选扩展 | RFC 9114 推送条文审计；以 Push ID 为身份；含推送的合规域与 QPACK 乱序；四种登记时刻的精确关系；与 SD 2.2 的对应；分层的服务器对应；HTTP/2 与 HTTP/3 的统一设计获接受，正式统一的判据见 FS-VI-C；已闭合 | [报告](fs-vi-b.md) |

<!-- entry architecture-relations 7896 -->
| SD 2.2 的 HTTP/3 判定 ↔ SD 2.3 的推送候选（FS-VI-B） | 已证：原合规域上失步等价；任意执行上归属错误恰好分为旧有的与推送的 | `theories/FSH3Push23.v`、`theories/FSH3PushOld.v` | 身份冲突的域外裁决见 FS-VI-C（F-H3-3，SD23-O1，已闭合）；发送顺序的规范解释（F-H3-5，D14，Unresolved） |

<!-- entry guide-paths 9315 -->
- 想知道 HTTP/3 推送乱序到达时怎样判断归属，以及 SD 2.3 怎样统一两个版本的设计：读 [`fs-vi-b.md`](fs-vi-b.md)，身份与事实在 `theories/FSH3Push.v`，时刻与判定在 `theories/FSH3Push23.v`，合规域在 `theories/FSH3PushConf.v` 与 `theories/FSH3PushMsg.v`，服务器在 `theories/FSH3PushServe.v`，具体连接在 `theories/FSH3Push23Ex.v`。
