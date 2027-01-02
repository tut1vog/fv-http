<!-- entry results-main 2080 -->

- **HTTP/2 推送需要 SD 的新版本，但安全核心不必改变（FS-VI-A）。** 被推送的响应属于 `PUSH_PROMISE` 中的请求，它有独立的身份，不会与客户端的请求混淆（`FSPush23.one_identity`、`FSPush23.pushed_answers`）。`FSH2Push.PushConf21` 把推送纳入正式的合规域，没有推送时与原来等价（`FSH2Push.pushconf_old`）。响应字节发出之后，归属是否正确就固定了，之后补发承诺不能消除违反（`FSPush23.fixed_at_sending`）。SD 2.2 的登记只认客户端发出的请求，略去推送的使用会让安全与失步的执行变得相同（`FSPush23Ex.told_apart`）。已获批的 SD 2.3 候选只扩展登记与事实提取，在原正式合规域上保持全部裁决（`FSPush23.unpromised_same`、`FSPush23.distinct_same`）；合规域之外，同一条流有两种身份时，这一版候选的裁决可能改变（`FSPush23Ex.clash_there`），FS-VI-C 的正式候选已修正。SD 2.3 已于 2027-01-02 发布，见 [`sd2-3.md`](sd2-3.md) 与 [`fs-vi-a.md`](fs-vi-a.md)。

<!-- entry theorems-lines 4580 -->
## HTTP/2 推送与 SD 2.3 候选（FS-VI-A）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSH2Push.never_off` | 客户端关闭推送并得到确认之后，不会再读到承诺 | `SKH2Push.PConf` |
| `FSH2Push.done_quiet`、`FSH2Push.cut_quiet` | 响应完成之后，或服务器自己重置、已经读到客户端的重置之后，不再在该流上发送 | 服务器遵守流状态 |
| `FSH2Push.pushconf_old` | 没有推送时，与原有的 HTTP/2 合规域等价 | 执行中没有承诺 |
| `FSH2Push.pushconf_front`、`FSH2Push.push_servers` | 前缀封闭；对始终合规的独立服务器量化，后者只谈连接事件，不含来源与使用的登记 | 见陈述 |
| `FSPush23.conf_distinct`、`FSPush23.promise_own`、`FSPush23.pushed_answers` | 流编号确定唯一的请求身份；推送的响应属于被承诺的请求 | `SKH2Push.PConf`；最后一条另需来源如实登记 |
| `FSPush23.at_sending`、`FSPush23.fixed_at_sending` | 较晚的登记时刻恰好是“发送时已绑定且身份已建立”，之后不再改变 | 登记执行 |
| `FSPush23.two_readings`、`FSPush23.stays23` | 两种登记时刻的精确差别；失步都不可撤销 | 登记执行 |
| `FSPush23.exact23`、`FSPush23.lawful23` | 候选提取下，冻结的核心 ⇔ 没有失步；满足组合框架的要求 | 后者需要 `FSPush23.Distinct` |
| `FSPush23.old_split`、`FSPush23.distinct_same`、`FSPush23.unpromised_same` | 与 SD 2.2 的精确差别；共同域上三种状态相同 | SD 2.2 的登记执行 |
| `FSPush23Ex.told_apart` | 两条合规执行，略去推送的使用之后相同，候选一条判失步、一条判安全 | 具体执行 |

<!-- entry limitations-scope 4260 -->
- **HTTP/2 推送与 SD 2.3 候选（FS-VI-A）**：本阶段的安全判定使用当时的候选事实提取，正式的定义见 [SD 2.3](sd2-3.md)。本条只覆盖 HTTP/2，HTTP/3 见 FS-VI-B。不含推送内容的存储、匹配与复用，也不含代理怎样处理承诺。“客户端须重置不合规的承诺”只表达为不使用其内容。GOAWAY 之后“打开新的流”保留两种解释（D12），不影响判定；两者不可比的见证只到 `SKH2Push.PConf`。这一版候选在身份冲突时可能消去已有的违反，处理见 FS-VI-C（SD23-O1，已闭合）。来源登记是否如实，仍是对应假设。

<!-- entry roadmap-done 2860 -->
| FS-VI-A：HTTP/2 推送与 SD 2.3 候选 | 推送的合规执行域与消息语义；请求身份；两种登记时刻的精确差别；候选事实提取与 SD 2.2 的对应；方案 B 获批为 SD 2.3 候选设计；已闭合 | [报告](fs-vi-a.md) |

<!-- entry architecture-relations 7895 -->
| SD 2.2 的 HTTP/2 判定 ↔ SD 2.3 的推送候选（FS-VI-A） | 已证：两者的差别恰好是同一条流既由客户端请求又被承诺的执行；合规连接上三种状态相同 | `theories/FSPush23.v`、`theories/FSPush23Ex.v` | 身份冲突的域外裁决见 FS-VI-C（SD23-O1，已闭合） |

<!-- entry guide-paths 9310 -->
- 想知道 HTTP/2 推送的响应属于哪个请求，以及 SD 2.2 为什么不够：读 [`fs-vi-a.md`](fs-vi-a.md)，合规域在 `theories/FSH2Push.v`，身份、登记时刻与判定在 `theories/FSPush23.v`，具体连接在 `theories/FSPush23Ex.v`。
