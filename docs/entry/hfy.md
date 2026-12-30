<!-- entry results-main 1508 -->

- **HTTP/3 直连早答**。从同一次执行的输出帧找回生成时的本地决定。两种 POST 正文续接共享早答，生成来源可在相同通信观察下不同。见[报告](hf-y-i.md)。

<!-- entry results-proved 1708 -->
- HTTP/3 早答的可见历史与生成来源分别核验。固定策略时已决定部分不随隐藏后缀变化（`HYDirect3.two_runs`）。双流观察保留原安全判定（`HYStream3.same_extraction`）。

<!-- entry theorems-lines 3908 -->
## HTTP/3 直连早答

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYDirect3.from_frame` | 从帧恢复决定和本地输入 | 带策略的连接执行 |
| `HFYLocal.suffix_independent` | 两次决定的全部分量相等 | 同环境、策略、目标和本地历史 |
| `HYDirect3.independent_wrong` | 独立早答仍可错源 | 两个已解码请求 |
| `HYInterpret.interpretation`、`HYInterpret.zero_interpretation` | 修订 408 保留原解释矩阵，区分只收到和已使用 | HSD 两等级，含零输入三种解释 |
| `HYUse.at_decision` | SD 2.1-A 的 Right 等价于生成时的策略来源与当时已经开始的请求相符 | 直连执行，按生成序号索引 |
| `HYUse.use_contrast` | 错源响应被使用和未使用的判定不同 | 流 0，偏移 8，实际 WTake |
| `HYStream3.same_extraction` | 生成来源不同，冻结观察相同 | 固定双流次序 |

<!-- entry limitations-scope 3799 -->
- [直连早答](hf-y-i.md)只检查所用流、消息和静态 QPACK 路径。零字节解释分别给出结果，未覆盖完整协商和接收交付。

<!-- entry roadmap-done 2308 -->
| HTTP/3 直连早答 | 带生成决定的 POST 执行和双流来源对照 | [报告](hf-y-i.md) |

<!-- entry architecture-relations 7368 -->
| 本地决定 → HTTP/3 连接 | 擦除策略及应用事件后恢复 G10 | `theories/HYDirect3.v` | 生成来源与安全判定分开 |

<!-- entry guide-paths 8628 -->
- 要从 HTTP/3 输出帧追到服务器当时所知，先读[直连报告](hf-y-i.md)，再看 `HYDirect3.from_frame` 和 `HYDirect3.positions`。

<!-- entry results-main 1509 -->

- **增量请求与早答**。HTTP/1.1 从同一非空发送历史继续或中止，HTTP/2 从同一早答继续发送两种正文。见[报告](hf-y-h12.md)。

<!-- entry results-proved 1709 -->
- HTTP/1.1 正常终止恢复严格请求，已写字节在任意扩展中保留（`HFYUpload.complete_wire`、`HFYUpload.stable`）。HTTP/2 决定投影到原 early 入口（`HFYWire2.early2`）。

<!-- entry theorems-lines 3909 -->
## H1 与 H2 的增量发送和决定

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HFYUpload.fixed_fork`、`HFYUpload.chunk_fork` | 同一前缀续接不同正文或取消 | 单发送槽位 |
| `HFYHead.head_independent` | H1 早答与操作不变 | 同策略、环境、序号和请求头 |
| `HFYWire2.suffix2` | H2 决定不变 | 同策略、环境、流及已解码消息前缀 |

<!-- entry limitations-scope 3801 -->
- [H1/H2 早答](hf-y-h12.md)使用请求头或保留的消息单元作为策略输入。H1 增量发送只覆盖单请求槽位，未接任意流水线的读取归属。

<!-- entry roadmap-done 2309 -->
| H1 增量发送和 H2 早答 | 分叉、取消与旧域投影 | [报告](hf-y-h12.md) |

<!-- entry architecture-relations 7369 -->
| 发送历史 → 严格请求 | 正常结束重建正文 | `theories/HFYUpload.v` | 取消只保留前缀 |

<!-- entry guide-paths 8629 -->
- 要区分 H1 发送中已经生成的部分与将来正文，读[增量发送报告](hf-y-h12.md)和 `HFYUpload.live_sent`。

<!-- entry results-main 1510 -->

- **空闲 408 的两次取证**。从同一次执行分别取得记录空闲前与生成响应前的输入，修订原 GET 和 408 的实际字段后复验解释判定。见[报告](hf-y-408.md)。

<!-- entry results-proved 1710 -->
- 空闲后新到达可以改变生成时的依据（`HY408Run.two_times`）。修订见证在两个宽松解释下通过所列字段检查，收到与使用在冻结判定下仍有别（`HY408Audit.changed`、`HY408Audit.revised_desync`、`HY408Audit.arrival_alone`）。

<!-- entry theorems-lines 3910 -->
## 空闲 408

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYIdle.recover_idle`、`HYIdle.before_answer` | 从本次连接重算两次输入 | 第二项中间无 Take 或 Pass |
| `HYIdle.initial_blank` | 从连接开始的全空行输入只能为空 | 联合严格发送 |
| `HY408Audit.changed` | 原见证被字段检查排除，修订后两方宽松时通过 | 单个 GET 和固定媒体契约 |

<!-- entry limitations-scope 3802 -->
- [空闲 408](hf-y-408.md)只复验指定七步时序的解释入口、时钟和字段。连接起点的空行结论未推广到所有残余输入。

<!-- entry roadmap-done 2310 -->
| 空闲 408 | 记录与生成的依据、字段修订、收到和使用 | [报告](hf-y-408.md) |

<!-- entry architecture-relations 7370 -->
| HF-X 事件 → 空闲 408 审计 | replay 取证，冻结判定复核 | `theories/HY408Audit.v` | 仅固定解释与字段子域 |

<!-- entry guide-paths 8630 -->
- 要核对 408 记录和响应生成之间的新到达，从[空闲报告](hf-y-408.md)和 `HYIdle.before_answer` 开始。

<!-- entry results-proved 1711 -->
- HTTP/1.1 消费和丢弃分别记账。进入下一请求前，所有已解码内容都已处置（`HFYConsume.before_next`）。见[部分消费](hf-y-consume.md)。

<!-- entry theorems-lines 3911 -->
## HTTP/1.1 接收

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HFYConsume.balance` | 四队列字节串守恒 | 有序接收路径 |
| `HFYConsume.closed` | 关闭后无新提交 | 终止式关闭 |

<!-- entry results-proved 1712 -->
- 同一早答后源站可立即关闭，也可调用丢弃处理并读完。所列状态的代理观察和已写响应相同。见[联合执行的首个不同动作](hf-y-delta.md)。

<!-- entry results-proved 1713 -->
- HTTP/3 提前声明后，最终终点可能相同，也可能不同。两者都保留当时的证据缺口。见[声明依据](hf-y-done3.md)。

<!-- entry theorems-lines 3913 -->
## HTTP/3 接收完成

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYBasis3.immutable` | 后续事件不改变声明时证据 | 流 0 的声明 |
| `HYReceive3.back_projection` | 用核验位恢复旧观察 | 静态表逐段处理 |
| `HYBlocked3.log_paths` | 插入后仍须解码，取消无法完成 | 单动态段 |

<!-- entry results-proved 1714 -->
- HTTP/2 接收方按降序处理 GOAWAY 仍容许发送方在途通知出错。HTTP/3 可以在控制流设置到达前检查当前压缩预算。见[流和协商](hf-y-lifecycle.md)。

<!-- entry theorems-lines 3914 -->
## 关停与设置

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYBye.separation` | 在途 GOAWAY 可违反发送单调性 | H2 单元执行 |
| `HYSettings.restore` | 恢复完成域预算 | 默认起点和终局义务 |

<!-- entry results-proved 1715 -->
- HTTP/1.1 的严格客户端可发送含可选空白和分块扩展的请求。组合编码的分帧和实际变换须分开验证（`HYSend.cases`、`HYSend.framing_only`）。见[发送范围](hf-y-send.md)。

<!-- entry results-proved 1716 -->
- 分块响应的末块写出、写方结束、读尽和接受可以分别核对。给定定长见证的同一读入前缀，任何可解析的完成都恰好再用两字节（`HYBoundary.same_input`）。见[响应与边界](hf-y-response.md)。

<!-- entry results-proved 1717 -->
- 三种版本的客户端与源站各有共享执行，另有双连接代理与跨版本网关见证。接入的消息与生成检查仍允许错源（`HYJoint.witnesses`、`HYJoint.two_sources`）。见[角色入口](hf-y-entry.md)。

<!-- entry theorems-lines 3917 -->
## 端点与中继的执行证据

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYJoint.direct1_input` | 读取归属、唯一生成来源及延伸保持 | G4 双端子域 |
| `HYJoint.direct2_input` | 从同一执行恢复请求、决定与交付 | 流 1，第 8 步前缀 |
| `HYJoint.direct3_input` | 逐次恢复本地决定，核对双端消息 | 双流子域中的生成事件 |

<!-- entry results-proved 1718 -->
- 空闲标记后即使再有零消费的 Pass，也可从全部到达恢复生成时输入（`HYIdleStep.at_generation`、`HYIdleStep.nonquiet`）。见[生成时重新取证](hf-y-entry.md)。

<!-- entry results-proved 1719 -->
- HTTP/1.1 客户端可以先接受 200，随后才写出正文。H1 和 H2 的同步回调若提前到解码之前，后续输入不能补足证据（`HYHandoff.reached`、`HYHandoff.premature`）。见[同步交接](hf-y-handoff.md)。

<!-- entry theorems-lines 3919 -->
## HTTP/1.1 与 HTTP/2 应用交接

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYHandoff.local_one` | 从生成前缀恢复请求头和策略结果 | XRun 同步调用 |
| `HYHandoff.local_two` | 从生成前缀恢复解码字段段和决定 | WRun 单初始字段段 |
| `HYHandoff.fork_one` | 两种续接共享决定，固定策略排除换源 | 首个 POST 和固定环境 |

<!-- entry results-proved 1720 -->
- 在同一执行上复核 H2 双 103 与最终响应、H1 消费和读取区间、H3 阻塞字段交付、重试、协商、408 与角色入口。见[联合报告](hf-y-joint.md)和[累计验收表](hf-y.md)。

<!-- entry theorems-lines 3920 -->
## HF-Y 联合执行

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYGroups.unique` | 每个响应组的首次生成及决定唯一 | 同一策略、环境、流与组号 |
| `HYArchive.recover` | 恢复按序请求和未完成前缀 | 四队列接收执行 |
| `HYSequence.rebuild_all` | 保留双向区间与实际归属 | 按序完成且重建满足旧步骤 |
| `HYRelease.safe` | 声明有据并满足 Prompted | 单响应本地检查路径 |
| `HYSignals.safe_retry` | 明确拒绝下保持未处理与新尝试身份 | 已送达的保证、处理记录与连接执行 |
| `HYResume.bound` | 同字段块在新连接重发 | 拒绝后选择重发 |
| `HYBlank.all_idle` | 任意联合空闲标记前没有未读输入 | 严格 H1 客户端 |
| `HY408Joint.timed` | 生成和读取分开判断 | 修订七步执行 |
| `HYGzip.separation` | 有效 gzip 加分块仍超出严格发送域 | 单个存储块 |
| `HYRoles.direct` | 三种双端检查子域均可达 | 固定配置 |
| `HYRoles.intermediaries` | 代理与跨版网关的双连接证据 | 固定程序与配置 |
| `HYRows.audit` | 两流两端日志满足 completed_set | 同一静态压缩通信 |

<!-- entry limitations-scope 3800 -->
- [联合执行](hf-y-joint.md)区分角色检查子域、环境契约与未接入项。按序投影、同步应用回调、单动态字段段、单尝试日志和固定控制流的条件分别适用。通过这些检查不蕴含所有角色入口合规或来源正确。
