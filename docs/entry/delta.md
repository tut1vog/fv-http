<!-- 独立的实现差分语义库 DELTA：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-proved 1471 -->
- DELTA-I（独立的实现差分语义库）：nginx 1.31.10 源站与 HAProxy 3.5.0 代理各有一个不加载对端、不依赖安全判定的执行模型，nginx 代理有一个部分模型。前两者的组合与 IV 的组合有可达状态的双向受限对应，主要通信观察一致：IV 的每个可达状态都有对应（`JointCorr.iv_there`）；限于 IV 的响应域与初态时，反向也成立（`JointCorr.iv_back`），多出来的只有源站更宽的响应与首次读取的分段。同一个源站模型不加改动就能接在 nginx 代理后面（`RoleRun.nginx_nginx`）。都是函数模型上的结论。见 [`delta-i.md`](delta-i.md)。

<!-- entry roadmap-done 2071 -->
| 实现差分语义库 DELTA-I（DELTA01–DELTA10） | 完成，结果 B：三个角色独立加载，各有正常通信的见证；HAProxy 与 nginx 源站的组合同 IV 的模型有可达状态的双向受限对应；通信事实接口；R、D、E、G、U 差分清单与 IV-XII-A 中 D6–D8 的重审。nginx 代理余下的部分登记为 DELTA-O6 至 DELTA-O10 | `implementations/models/`、[`delta-i.md`](delta-i.md) |

<!-- entry limitations-scope 3501 -->
| 实现差分语义库 DELTA-I | 三个模型都是函数模型：nginx 的 upstream、proxy、keepalive 模块与两个程序的控制流程由人工审查源码写出，没有证明 C 程序的执行落在模型里。HAProxy 不含随到随转发、分块与以关闭定界的响应、多条上游连接；nginx 源站不含 204、304 与分块响应；nginx 代理不含分块的请求正文、101、缓存、多个上游服务器，nginx 接 nginx 还没有完整的通信见证（DELTA-O10）。HAProxy 的桥接文件为几条引理加载五个关于 nginx 解析器的理论文件，模型与定理没有用到它们的定义（DELTA-O1）。与 IV 的对应只到可达状态，不是执行轨迹的对应（DELTA-O12）。通信事实不含字节生成的时刻，还不足以接 SD 2.0。清单见 [`delta-i.md`](delta-i.md) 第七节 |

<!-- entry architecture-relations 7088 -->
| IV 的 HAProxy 与 nginx 组合执行 ↔ 两个独立角色模型的组合（DELTA-I） | 一般定理，可达状态的对应，两个方向；IV 到独立模型无条件，反向限于 IV 的响应域与初态 | `JointCorr.iv_there`、`JointCorr.iv_back`、`JointCorr.same_view`、`HapCorr.hap_there`、`HapCorr.hap_back`、`NgxCorr.ngx_there`、`NgxCorr.ngx_back` | 同 IV-X-E1 的函数模型；不用任何安全判定，见 [`delta-i.md`](delta-i.md) |

<!-- entry guide-concepts 6021 -->
| 独立角色模型 | [`delta-i.md`](delta-i.md) | 固定版本与配置的一个程序在一个角色上的状态、初态、步骤与端口；不提对端，读到什么由组合规定。通信事实只说这个角色做了什么 |

<!-- entry guide-paths 8430 -->
- [`delta-i.md`](delta-i.md)：独立的实现差分语义库。先读第一节的范围与第三节的差分清单，再读第六节与 IV 的对应。代码先读 `implementations/models/common/Compose.v` 的端口与 `jo_step`，再读 `implementations/models/nginx/NgxOrigin.v`、`implementations/models/haproxy/HapProxy.v` 开头的说明与步骤，最后读 `implementations/models/joint/JointCorr.v`。

<!-- entry theorems-lines 3625 -->

## 实现差分语义库 DELTA-I（DELTA01–DELTA10）

见 [`delta-i.md`](delta-i.md)。证明不依赖任何安全定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JointCorr.iv_there` | IV 的组合的每个可达状态，在两个独立模型的组合中都有对应的可达状态 | 无另外条件 |
| `JointCorr.iv_back` | 反向 | 源站只给出 IV 的响应；HAProxy 首次读取拿到客户端已发送的全部字节 |
| `JointCorr.same_view` | 对应的状态在四个方向上字节相同，读写事件、响应与请求的记录相同 | 状态对应 |
| `JointCorr.more_responses` | 源站有 IV 的 nginx 不给出的响应 | 具体响应 |
| `HapCorr.hap_there`、`HapCorr.hap_back` | HAProxy 的两个模型逐步相同 | 状态对应 |
| `NgxCorr.ngx_there`、`NgxCorr.ngx_back` | nginx 的两个模型逐步相同 | 后者限于 IV 的响应 |
| `RoleRun.haproxy_nginx`、`RoleRun.nginx_nginx` | 每一时刻，每个程序读到的都是对方所写的前面一部分 | 无另外条件；不表示双方对消息边界看法一致 |
| `NgxOrigin.origin_grows`、`HapFacts.hap_grows`、`NgxProxyFacts.px_grows` | 通信事实沿每一步只增加 | 任意状态 |
| `HapFacts.hap_paired`、`NgxProxyFacts.px_paired` | 转发给一个请求的响应，回答的是由它生成的上游请求 | 可达状态 |
| `NgxProxyFacts.px_wire`、`NgxProxyFacts.px_request` | nginx 代理每条上游连接上是依次相接的完整请求，每个由一个读完整的客户端请求生成 | 可达状态 |
| `NgxNormal.origin_normal`、`HapNormal.hap_normal`、`NgxProxyNormal.proxy_normal`、`RoleRun.normal_run` | 三个角色与 HAProxy 接 nginx 的正常通信 | 具体执行 |
