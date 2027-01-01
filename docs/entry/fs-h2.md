<!-- entry results-main 2030 -->

- **HTTP/2 的合规域与来源执行域已统一（FS-II，已评审，整改待复验）。** 任意两端的执行中，两端都合规等价于去掉拒绝事件后属于 HF-X 的线路执行（`FSH2Dom.exact_own`），登记来源之后仍然成立（`FSH2Src.source_exact`），HS-F387 由此完成，引用时须写明[三项限定](fs-ii.md#hsf387)。每一端可以各选负窗口的读法与规范等级，流量控制、SETTINGS 与并发流上限已进入合规定义（`FSH2Conf.conf_exact`）。遵守已建模的全部规则仍不足以保证响应归属：同一条合规连接上，来源或使用任一项出错都会失步（`FSH2Use.conf21_open`），消息全部正确时也是如此（`FSH2Entry.msg_source`）。任一合规执行中，已使用的字节所属响应登记的来源不是使用它的请求，就有失步（`FSH2Reuse.other_source`）；只改一个来源时，裁决怎样变化也已完全确定（`FSH2Reuse.retag_exact`）。见[报告](fs-ii.md)。

<!-- entry theorems-lines 4530 -->
## HTTP/2 的多解释、合规与来源（FS-II）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSH2Dom.exact_own`、`FSH2Dom.exact_any` | 两端合规 ⇔ 去掉拒绝事件后是一次 `WRun` | 任意 `IRun` |
| `FSH2Dom.conform_needed`、`FSH2Dom.size_needed`、`FSH2Dom.refusal_needed` | 上面各项条件都不能去掉 | 具体执行 |
| `FSH2Src.source_exact`、`FSH2Src.move_plus` | 同一对应在登记来源之后成立，失步的判定可以搬动 | 任意 `RRun` |
| `FSH2Local.run_def`、`FSH2Local.flow_wider` | 默认读法等于已有的流量控制语义；读法放宽时允许的发送只增不减 | 一端的事件 |
| `FSH2Conf.conf_mix`、`FSH2Conf.conf_exact`、`FSH2Conf.conf_exact_sets` | 两端各选读法与等级；包含关系完全确定 | 联合执行 |
| `FSH2Conf.readings_joint` | 每一端上负窗口的各种读法严格嵌套，另一端取最窄读法时仍然如此 | 具体执行 |
| `FSH2Use.conf21_open` | 合规不蕴含没有失步，也不蕴含 `By_filing` 或 `Own_source` | 每种读法与等级 |
| `FSH2Use.all_formal21` | 对所有正式读法成立 ⇔ 两端都取 `Len` 时成立 | 固定等级 |
| `FSH2Msg.knows_request`、`FSH2Msg.method_known` | 服务器在流上作答之前已读完请求头部段；读到的方法就是客户端发出的方法 | 服务器合规；后者还要求两端合规、请求合法 |
| `FSH2Msg.answers_right`、`FSH2Msg.head_no_content` | 已结束的响应合乎同流请求的方法；对 HEAD 的响应没有内容 | 两端合规，消息格式正确 |
| `FSH2Resp.used_on` | 被使用的字节恰好在一条流上，客户端在该流上发过请求 | 连接合规 |
| `FSH2Resp.filing_split`、`FSH2Resp.exempt_marked` | `By_filing` 恰好等于按流关联加上按关联使用；使用 RFC 9110 §2.4 例外的流是标明的 | 见陈述 |
| `FSH2Resp.astray_server`、`FSH2Resp.astray_client` | 一端满足前提时，失步只取决于另一端 | 两端帧一致 |
| `FSH2Resp.well_but_astray`、`FSH2Resp.fine_but_ill` | 响应的语义与来源互不蕴含 | 每种读法与等级 |
| `FSH2Resp.filing_from`、`FSH2Resp.filing_by_map` | 给定的关联满足两部分时推出 `By_filing`；取协议的流映射时与 `By_filing` 等价 | 见陈述 |
| `FSH2Resp.registered`、`FSH2Resp.reuse_judged` | 存在执行，其裁决只取决于登记的来源 | 合规连接，响应开始时请求已发出 |
| `FSH2Reuse.other_source`、`FSH2Reuse.content_strays` | 已使用字节的来源不是使用它的请求，则有失步 | 任一合规执行 |
| `FSH2Reuse.retag_same`、`FSH2Reuse.retag_exact` | 只改一个响应的来源时，其他事实不变；何时出现失步 | 任一合规执行；后者要求原来没有失步 |
| `FSH2Entry.msg_there`、`FSH2Entry.msg_source`、`FSH2Entry.msg_use` | 加上消息格式的入口非空，仍有只因来源或只因使用出错的失步 | 每种读法与等级 |

<!-- entry limitations-scope 4210 -->
- **HTTP/2 的合规域（FS-II）**：没有服务器推送、CONNECT 隧道、优先级，也不区分错误码。`By_filing` 与 `TRMade2.Own_source` 仍是端点前提。前者已拆成协议关联与按关联使用两部分，但这是逻辑分解，没有得到更弱的充分前提：模型不记录客户端的关联。SHOULD 级只多检查关闭前的 GOAWAY。消息格式只判断已结束的消息，不判断资源内容是否正确。没有接入缓存语义，所以没有证明哪次复用合法；各实现的来源登记采用哪一种约定还没有核对。见 [`fs-ii.md`](fs-ii.md)。

<!-- entry roadmap-done 2815 -->
| FS-II：HTTP/2 的解释、合规与来源执行 | HS-F387 完成；负窗口三种读法进入联合执行；流关联、响应语义与来源登记分开 | [报告](fs-ii.md) |

<!-- entry architecture-relations 7850 -->
| HF-X 的 HTTP/2 线路执行 ⇄ SD 2.1 的来源执行 | 已证：在两端合规的域上双向对应（`FSH2Dom.exact_any`、`FSH2Src.move_domain`） | `theories/FSH2Dom.v`、`theories/FSH2Src.v` | 不修改 HF 与 SD 的定义 |
| HTTP/2 每一端的合规 → 联合执行 → SD 2.1 | 已证：两端分别合规即可合成（`FSH2Use.ends_fit`） | `theories/FSH2Local.v`、`theories/FSH2Conf.v`、`theories/FSH2Use.v`、`theories/FSH2Msg.v`、`theories/FSH2Resp.v`、`theories/FSH2Reuse.v`、`theories/FSH2Entry.v` | 推送与隧道 |

<!-- entry guide-paths 9260 -->
- 想知道 HTTP/2 的“两端合规”准确指什么，以及它为什么不保证响应归属：读 [`fs-ii.md`](fs-ii.md)，定义在 `theories/FSH2Conf.v`，带消息格式的入口在 `theories/FSH2Entry.v`。
- 想知道怎样登记缓存复用的响应来源：读 [`fs-ii.md` 第六节](fs-ii.md#六语义来源与复用fs42)与 `theories/FSH2Reuse.v`。
