<!-- 实现与代码层证明：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-main 1100 -->
- **从 C 代码到组合定理。** nginx 1.31.10 的请求解析与上游写出由 VST 证明计算函数模型，三个调用方状态机组合成实现层判定，实现连接状态机模拟到链模型，最终得到实现层的不走私定理（`ImplSecure.impl_no_smuggle`）。这条链并没有闭合成一个由内核检查的端到端证明：组合定理的证明项经七条桥接定理到达 nginx 函数的纯函数模型，但不引用任何 VST 定理，VST 证明与它只经同一份模型源文件相连（两个 Rocq 版本分别编译）；VST 合同的前置条件与组合定理的前提不在同一陈述中；调用顺序、分派与 unique 头处理是人工核对。因此「nginx 的部分 C 函数有 VST 正确性证明」与「nginx 实现模型有组合安全证明」都是有条件成立的，「已从真实 nginx C 程序完整推出组合安全性」尚未建立（EV-IV、EV-V：[`docs/ev-v4.md`](ev-v4.md)、[`docs/ev-v5.md`](ev-v5.md)）。 VL 之后（[`docs/vst-link.md`](vst-link.md)），接入这条链的七个 VST 单元与组合定理另在同一个 Rocq 9.1.1 内核中检查（`implementations/nginx/e2e/`）：模型只编译一次，决策的每类模型调用都是已证合同的实例（前置条件的 PROP 部分），`Link.nginx_c_no_smuggle` 同时引用七条 VST 定理与 `impl_no_smuggle`，`Joint.nginx_c_sat` 在同一次运行上给出两层前提的联合满足。这仍是合取：组合定理的结论不由 VST 定理推出，所以上面的结论不变。

<!-- entry results-proved 200 -->
- nginx、HAProxy、Node.js、Pingora、curl 的函数模型对各自 profile 的精化；

<!-- entry results-conditional 100 -->
- 模型与实现一致。nginx 的核心解析函数有代码层证明（函数级 L4），但组合定理与这些证明之间没有内核级连接（见上文与 [`docs/ev-v4.md`](ev-v4.md)），其余实现多是函数模型（L3）或读源码写的 profile（L1–L2）；

<!-- entry results-conditional 200 -->
- nginx 的 VST 证明假设 67 条被调函数合同（其中 7 条已由 `funspec_sub` 或同一合同与被调方的函数体证明连起来，见 CL、UL 与 CL2；请求行处理调用的 `alloc_large_header_buffer` 在扩充调用方的请求表示后连接（CL2-05）；这 7 条边的函数体证明都已放进同一个复合类型环境 `ShimEnv`（CL2-09）；按合同矩阵（CL2-10），主定理与端到端定理都不经过这些调用边，它们在 C 层面依赖的是 VL 的 7 个单元假设的 18 条被调合同，全部未链接；`parse_request_line`、`parse_header_line`、请求行处理与头部处理调用的 `read_request_header` 四条在统一结构体布局后连到调用方的类型环境或包含它的共享环境）、一个对齐参数 `base_aligned8`，并且在与主理论不同的 Rocq 版本下检查（七个接入组合定理的单元另与主定理的依赖在 Rocq 9.1.1 的同一内核中检查（VL），但主定理的结论仍不由 VST 定理推出，调用顺序仍是人工核对）；

<!-- entry results-coverage 200 -->
- 实现模型：nginx 1.31.10、HAProxy 3.5.0、Node.js 26.15.0（llhttp 9.5.0）、Pingora 0.9.1、curl 8.24.0 的函数模型；Envoy 1.40.2、Tomcat 11.0.30、Apache httpd 2.4.72、Go 1.27.5 net/http 的 profile 模型；浏览器（Chromium、Firefox）作客户端；

<!-- entry results-coverage 300 -->
- 配对定理：前端写出、后端读入，后端按位置读出的请求序列是前端转发序列的前缀（不走私），统一在 `theories/Refine.v` 的组合定理下；H2/H3 客户端经 nginx、HAProxy、Envoy 降级到 H1 后端也有同样的定理；

<!-- entry results-coverage 600 -->
- 代码层证明（`implementations/`）：
  - nginx：请求行、头部行、chunked、Host 校验、`process_request_header`、状态行与默认配置下的上游写出器 `ngx_http_proxy_create_request` 的 VST 证明，经桥接定理连到函数模型（`implementations/nginx/`）；
  - HAProxy：chunk 与 Content-Length 解析有 VST 证明，主解析器 `h1_headers_to_hdr_list` 在 Clight 上已证到请求行、头部段与 `http_msg_last_lf` 的组合，函数入口与收尾、与模型的对应还在做；
  - curl：数字解析、Content-Length 循环、`Curl_verify_header` 和 chunk 解码器 `httpchunk_readwrite` 有 VST 证明；

<!-- entry roadmap-done 600 -->
| 实现闭包与调用方组合（IC、CC、CPJ、CH），合同链接（CL），统一布局（UL） | nginx HTTP/1.1 路径主体完成；8 条移植内调用边中 7 条已链接（UL 完成 CL03、CL07a，CL2 完成 CL07b、CL08a） | [`impl-closure.md`](impl-closure.md)、[`caller-composition.md`](caller-composition.md) |

<!-- entry roadmap-done 700 -->
| nginx 代码层证明移植 | 完成，fv-http 不再依赖 fv-nginx | [`nginx-port.md`](nginx-port.md) |

<!-- entry roadmap-evidence 300 -->
| 被调方合同的蕴含 | CL 已连接 3 条；UL 定下最终布局 `ngx_http_shim.h`，完成 CL03 与 CL07a（L2，CL07a 含两个单元事件类型的对应与共享复合环境 `ShimEnv`，`impl-closure.md` CL、UL 节）；头部处理与 `parse_header_line` 迁移到最终布局，CL04 提到 L2；修正 CL07a：被调方字符串字面量与调用方同名，使实例化前置条件不可满足，已改为具名数组。CL07b 原先保留 A（调用方合同表达不了被调方的前置条件），CL2-06/07 扩充头部处理单元的合同（`conn_rep` 固定连接字段并持有 recv 句柄 `RF`，帧中的 `RX`，记录以 `|==>` 更新）后连接到 L2（`LinkReadHeaderB`）。alloc 单元迁到最终布局、合同逐字段（UL07），CL08a/b 需扩充调用方的请求表示，义务已登记。`parse_chunked` 与请求体 chunked 过滤器单元迁到最终布局，CL05 提到 L2（UL08）；已连接的边都是 L2。CL2（合同闭合与非空真性）：8 条边的两个单元程序都由 CompCert 的 `link` 机器检查（CL2-02，同名全局、私有符号、结构体一致；能发现 UL06 修正前的冲突），由此找出并修正头部处理单元引用 `parse_header_line` 私有符号的问题。CL2-01 把每条 L2 边调用点处的资源分成全局量、外部全局量、经指针交给的对象、抽象谓词四类；CL2-03 对全局量给出机器见证（链接后程序的初始全局量推出它们，逐字节一致），可满足性矩阵由 CI 检查。CL2-04/05 按义务扩充请求行单元的 `REQ`（持有 `r->header_in` 其余 17 个字段、`*hc`、busy 与空闲链、搬移后的旧缓冲区，`nbusy` 的不溢出不变式），`CONF` 取实例 `ACONF`，CL08a 连接到 L2（`LinkAlloc`，共享环境 `ShimEnv`），被调方合同未改。CL2-09 把 7 条 L2 边的被调方与调用方函数体都放进 `ShimEnv`（`contract-links.tsv` 的 `shared_callee`、`shared_caller` 列由 CI 检查）。CL2-10 生成合同矩阵（`contract-matrix.tsv`，CI 核对）：主定理与端到端定理都不经过 CL 边，它们在 C 层面依赖的 18 条被调合同全是假设（6 条只在 fv-nginx 有证明）；可信基 7 项列在 `impl-closure.md` CL2-10。下一步：按端到端定理的依赖先移植并链接那 6 条；CL08b（CL2-08）需要先给 `request_length` 建跨缓冲区的预算（随 `hc->nbusy` 递减），暂保留 A；程序级链接（L3，`semax_prog`/VSU）放在 CL2 之后 | 67 条被调方合同假设中的一部分；CH 的单元间字段对应 |

<!-- entry roadmap-evidence 350 -->
| 主路径合同闭合（MC） | 主定理与端到端定理在 C 层面依赖 18 条被调合同（CL2-10）。已闭合 5 条：`ngx_strlow`（MC03）、`ngx_http_process_header_line`（MC06）、`ngx_strcasestrn`（MC04）、两个调用方的 `ngx_strncasecmp`（MC05）。`ngx_log_error_core` 只能约化到无证明的通用日志合同（MC08），`ngx_http_set_virtual_server` 的闭包带出 37 条未证合同（含 OpenSSL、PCRE2，MC07），两条保留为假设，见 [`main-contracts.md`](main-contracts.md)。MC-F01 在端到端内核中核对每条闭合的合同就在调用方 `semax_body` 所用的 `Gprog` 中、函数体就是被调程序中该标识符的定义、函数体证明在调用方的复合类型环境中成立；MC-F02 由 CI 核对 `main-links.tsv` 与 `MainLinks` 的引用集合一致 | 主路径被调合同假设 |

<!-- entry roadmap-evidence 400 -->
| 工具链统一 | VL 已在 Rocq 9.1.1 中把七个单元与组合定理放进同一内核（`implementations/nginx/e2e/`，[`vst-link.md`](vst-link.md)）。下一步：VST 的可靠性已在请求行解析器上实例化到 Clight 执行，并给出显式的可达性与返回结果定理（EX、EX-II，[`ex.md`](ex.md)）；先证请求行解析器的终止性与其余可观察字段（EX-III），再推广到其余六个单元的调用，再把连接状态机的一步改写为 C 执行的结果，使主定理由 VST 定理推出而不只是与之合取；放宽 `parse_header_line`、`parse_chunked` 合同的非空缓冲区前提；在调用点检查 `create_request` 与 `process_request_header` 的配置前提；把前置条件完整可满足性（SAT，[`sat.md`](sat.md)）从请求行解析器推广到其余六个单元；VST 支持 Rocq 9.3 后去掉第二次编译 | 两个工具链；VST 与主定理只是合取 |

<!-- entry roadmap-evidence 500 -->
| nginx 剩余调用方 | `ngx_http_alloc_large_header_buffer` 的缓冲区搬移、`process_connection`、unique header 检查接到纯模型 | T3、T5、T7 的人工核对项 |

<!-- entry roadmap-evidence 600 -->
| HAProxy、curl 的桥接 | 把已有 VST 结论桥接到 `theories/` 中的函数模型；HAProxy 主解析器补上入口与收尾 | 代码层证明的未接部分 |

<!-- entry roadmap-evidence 700 -->
| `base_aligned8` | 从分配器合同推出对齐，或把它写成单元的显式前提 | VST 参数假设 |

<!-- entry limitations-trusted 400 -->
| 两个工具链 | nginx 的 VST 证明在 Rocq 9.1.1、VST 2.17 下检查；主理论与桥接定理在 Rocq 9.3 下检查。VL 之后，七个接入组合定理的单元与 `impl_no_smuggle` 的全部依赖另在 Rocq 9.1.1 中、在同一次编译的 `model/` 上检查（`implementations/nginx/e2e/`），端到端定理 `Link.nginx_c_no_smuggle` 在那里成立；两次检查的源文件只差 `Abbreviation`/`Notation` 一个关键字。仍然是合取：主定理的结论不由 VST 定理推出（VST 的可靠性没有实例化到 Clight 执行），调用顺序仍是人工核对，合同前提只检查了 PROP 部分；完整前置条件（含 SEP）只对请求行解析器给出了可满足性见证（SAT-B，`SatE2E.nginx_c_sat_mem`），其余六个单元未做；请求行解析这一次调用另有 Clight 执行级的定理：从初始状态到调用的可达性、安全，以及返回值、`b->pos`、`r->state` 的部分正确性（EX，`ExE2E.nginx_c_exec_rl`、`ExE2E.nginx_c_exec_rl_ret`，终止性未证） | [`nginx-port.md`](nginx-port.md) 第 4 节、[`vst-link.md`](vst-link.md) 第 5 节、[`sat.md`](sat.md) |

<!-- entry limitations-trusted 500 -->
| 被调方合同 | nginx 14 个 VST 单元假设 67 条被调函数合同：8 条有本仓库移植的证明，18 条在 fv-nginx 中有证明但没有移植，41 条没有证明。这三类在本仓库的定理里都是假设。8 条中的 7 条（`parse_chunked`、`validate_host`、`parse_header_line`，统一布局后的 `parse_request_line`，请求行处理、头部处理调用的 `read_request_header`，以及请求行处理调用的 `alloc_large_header_buffer`）已机器连接（`funspec_sub` 或同一合同，加被调方函数体证明）；这 7 条都是 L2：被调方函数体满足调用方合同，且在调用方类型环境或包含它的共享环境 `ShimEnv` 中成立（CL05 在 UL08 两个单元迁到最终布局后由 L1 提升）。CL07a 为此补充了调用方合同（`REQ` 持有 `r->srv_conf`，`CONF` 按 `r->srv_conf` 与全局量索引，`recv_spec` 改为被调方证明所用的形式），被调方的被调合同取对每次调用的交（`Gl`），它们的实现与 `CONF` 的初始化是 L3 义务。被调方 C 副本中的两个字符串字面量已改为具名数组：clightgen 按位置把字面量命名为 `___stringlit_<n>`，两个单元同名，原先实例化后的前置条件在同一名字上持有两个不同的字符串，不可满足（UL06 修正，`LinkReadHeader.rd_names_apart`）。头部处理调用的 `read_request_header`（CL07b）在 CL2-06/07 中连接：头部处理单元的合同加强为 `conn_rep` 固定 `c->read`、`pool`、`error` 并持有 recv 句柄（抽象参数 `RF`），帧持有被调方要的事件标志、日志结构、`client_header_timeout` 与格式串（抽象参数 `RX`），读、alloc 合同取还 `RW` 并以 `|==>` 更新记录；`RF`、`RX` 在连接建立时的来源，finalize、close 交回连接（`TERM`），以及处理函数类型理想和 `process_request_header` 的实现对新 `conn_rep` 的保持，是 L3 义务。请求行处理调用的 `alloc_large_header_buffer`（CL08a）在 CL2-04/05 中连接：请求行单元的 `REQ` 加入 `r->header_in` 其余字段、`r->http_connection`、`*hc`、busy 与空闲链、搬移后的旧缓冲区（不变式 `nbusy + |free| < PTRDIFF_MAX`），`CONF` 取实例 `ACONF`（核心服务器配置、ghost 记录，配置条件 `num < PTRDIFF_MAX`）；`ACONF` 与 CL07a 的 `RCONF` 由同一份 `CONF` 给出，以及被调方自己的被调合同，是 L3 义务。另 1 条未连接：头部处理调用的 `alloc_large_header_buffer`（CL08b）需要随 `hc->nbusy` 递减的 `request_length` 预算，保留 A，见 `impl-closure.md`「CL08b 的阻塞点」。头部处理单元迁移时合同改为只持有函数读写的字段（缓冲区 4 个字段、事件 2 个、核心服务器配置 3 个），连接仍整体持有；两个头部处理函数单元仍用 UL 之前的 shim；已迁到最终布局的是请求行、头部处理两条路径上的 6 个单元与 `parse_chunked`、请求体 chunked 过滤器单元。已连接的 7 条边的被调方函数体与调用方函数体都已放进同一个复合类型环境 `ShimEnv`（CL2-09），但还没有程序级链接（L3：`Vprog`、`Gprog` 未合并）；合同矩阵（CL2-10，`contract-matrix.tsv`）按证明项给出范围：主定理与端到端定理都不经过任何 CL 调用边，它们在 C 层面依赖的是 VL 的 7 个单元所假设的 18 条被调合同，全部未链接（6 条只在 fv-nginx 有证明，12 条没有证明）；CL08b 作为合同假设登记在 `sat-matrix.tsv`；MC 起，这 18 条中 5 条（`ngx_strlow`、`ngx_http_process_header_line`、`ngx_strcasestrn`，`process_request_header` 与 `proxy_create_request` 各一条 `ngx_strncasecmp`）已在各自单元的环境中有函数体证明（`main-links.tsv`），其余 13 条仍是假设；8 条边的两个单元的 Clight 程序都已由 CompCert 的 `link` 接受（CL2-02，同名全局、私有符号与结构体一致），但这不说明实例化后的合同可满足，可满足性见证（CL2-03）目前只覆盖全局部分：CL03、CL06、CL07a、CL04、CL07b 调用点处前置条件持有的全局量（CL07b 的 `ngx_rrh_fmt_closed` 除外）（字符串、表、格式串）由链接后程序的初始全局量机器推出（`SatReqLine`、`SatHeader`），外部全局量（`ngx_http_core_module`）、经指针交给的对象与抽象谓词仍未覆盖（`sat-matrix.tsv`）。各单元的精简 shim（包括统一的请求行 shim）与真实 nginx 布局的对应本身是可信基项（UL04：nginx 1.31.10、CompCert 3.18 arm64-macosx；字段名与相对顺序由 `layout-audit.py` 核对，最终布局各结构体的字段顺序与 nginx 一致，字段类型未做机器比较） | `implementations/nginx/callee-contracts.tsv`、`implementations/nginx/contract-links.tsv`、[`nginx-port.md`](nginx-port.md) 第 2 节、[`impl-closure.md`](impl-closure.md) CL 节 |

<!-- entry limitations-trusted 600 -->
| VST 参数 | `Verif_hash_find.base_aligned8`（哈希表基址按 8 字节对齐），`ngx_http_process_request_header-proof` 审计中的唯一额外假设 | [`nginx-port.md`](nginx-port.md) 第 5 节 |

<!-- entry limitations-trusted 700 -->
| CompCert | Clight 语义与 `clightgen` 3.18 的翻译（arm64-macosx 配置，一个单元用 x86_64-linux 的 clightgen） | [`nginx-port.md`](nginx-port.md) 第 4 节 |

<!-- entry limitations-trusted 800 -->
| 模型即规约 | H2 连接状态机、HPACK/QPACK 解码器、nginx 的 H2/H3 翻译、`CompTrace` 等模型定义本身 | [`trusted-base.md`](trusted-base.md) 第 6 节 |

<!-- entry limitations-trusted 900 -->
| 实现对应 | nginx HPACK/QPACK 解码与模型一致（A7、A9）、按 `qw_bytes_sp` 序列化、提交时转发且只用一条上游连接（A14） | [`trusted-base.md`](trusted-base.md) 第 6、7 节 |

<!-- entry limitations-code 300 -->
| nginx | 请求行、头部行、chunked、`validate_host`、`process_request_header`、状态行、默认配置下的 `ngx_http_proxy_create_request`；三个调用方（请求行、头部、请求体）的状态机由 VST 合同模拟 | `ngx_http_process_connection`、unique header 检查、`ngx_http_alloc_large_header_buffer`（缓冲区搬移）、1xx 处理、默认以外配置的写出器；调用方之间的部分仍有人工核对（T3、T5、T7） | [`impl-closure.md`](impl-closure.md)、[`caller-composition.md`](caller-composition.md)、[`modeling-gaps.md`](modeling-gaps.md) 第 12 节 |

<!-- entry limitations-code 400 -->
| HAProxy | chunk 与 Content-Length 解析的 VST 证明；主解析器 `h1_headers_to_hdr_list` 在 Clight 上证到请求行、头部段与 `http_msg_last_lf` 的组合 | 函数入口与收尾；与函数模型的桥接 | `implementations/haproxy/` |

<!-- entry limitations-code 500 -->
| curl | 数字解析、Content-Length 循环、`Curl_verify_header`、chunk 解码器的 VST 证明 | 与函数模型的桥接 | `implementations/curl/` |

<!-- entry architecture-graph 500 -->
    D["实现函数模型<br/>nginx、HAProxy、Node、Pingora、curl"] -->|已证：*_refines、*_agree| C1

<!-- entry architecture-graph 700 -->
    E["VST 代码证明<br/>implementations/"] -->|已证（VST 工具链）+ 桥接定理| D

<!-- entry architecture-relations 1400 -->
| VST 代码证明 → 函数模型 | 已证；七个单元另在同一内核中与组合定理连接（VL） | nginx：14 个单元（`implementations/nginx/proofs/`）+ 桥接定理（`BridgeReqLine`、`BridgeHeaders`、`BridgeChunked`、`BridgeHost`、`BridgePrh`、`BridgeStatusLine`、`BridgeProxyRequest`）；HAProxy、curl 见各自目录 | VST 证明在 Rocq 9.1.1 下检查，桥接在 Rocq 9.3 下检查，两边引用同一份纯模型源文件（`implementations/nginx/model/`）。接入组合定理的七个单元与主定理的全部依赖另在 Rocq 9.1.1 中、在同一次编译的模型上检查（`implementations/nginx/e2e/`，`Link.code_contracts`、`Link.*_call`，[`vst-link.md`](vst-link.md)），决策函数的每类模型调用都是已证合同的实例（PROP 部分）。被调方合同是假设，其中 5 条调用边已用 `funspec_sub` 或同一合同连到被调方证明（CL、UL，`contract-links.tsv`）；请求行处理、`parse_request_line`、`read_request_header`、头部处理、`parse_header_line` 五个单元共用最终布局 `ngx_http_shim.h`（`clight/_shared/`），共享复合环境为 `ShimEnv`；其余见 [`limitations.md`](limitations.md) 第 2 节 |

<!-- entry architecture-relations 1500 -->
| 实现调用方 → 判定函数 | 已证（请求行、头部、请求体三段，及段间交接） | `CallerCompose.callers_c_req`、`CallerCompose.callers_run_c_req`、`CallerHandoff.unified_c_req`、`ImplDecide.c_req_refines` | 交接两端是 VST 定理，单元之间的字段对应（多数单元的 shim 布局不同，UL 正在统一）与初始化函数的合同仍是前提（`docs/impl-closure.md` CH、CL、UL 节） |

<!-- entry architecture-relations 1800 -->
| 实现状态机 → 链模型 | 已证 | `ImplConn.csim`、`ImplConn.creach_jreach`、`ImplSecure.impl_chain_secure`、`ImplScope.impl_chain_secure_scoped` | nginx HTTP/1.1 路径的连接状态机单步模拟到 `ChainTrace.JStep` |

<!-- entry architecture-relations 4900 -->
| VST 合同 + 组合定理（同一内核） | 已证（合取，不是蕴含） | `Link.nginx_c_no_smuggle`、`Joint.nginx_c_sat` | 一个证明项同时引用七条 VST 定理与 `impl_no_smuggle`；同一次运行上主定理前提与每次 C 调用的合同前提（PROP 部分）联合满足。主定理结论不由 VST 推出、调用顺序人工核对，见 [`vst-link.md`](vst-link.md) 第 5 节 |

<!-- entry guide-paths 5600 -->

### 实现与代码层证明

<!-- entry guide-paths 5700 -->

1. [`assurance.md`](assurance.md)：逐实现的模型与代码关系、按结论的等级矩阵。

<!-- entry guide-paths 5800 -->
2. [`implementations/README.md`](../implementations/README.md)：代码层证明的组织原则。

<!-- entry guide-paths 5900 -->
3. [`nginx-port.md`](nginx-port.md)、[`nginx-bridge.md`](nginx-bridge.md)、[`impl-closure.md`](impl-closure.md)、[`caller-composition.md`](caller-composition.md)：nginx 从 C 到组合定理的每一环；`impl-closure.md` 的 CH、CL、UL 节讲调用方之间的交接、被调方合同的链接（链接等级 L1–L3）与结构体布局的统一。

<!-- entry guide-paths 5950 -->
   [`main-contracts.md`](main-contracts.md)：主定理实际依赖的 18 条被调合同，逐条的迁移闭包与闭合状态（MC）。

<!-- entry guide-paths 6000 -->
4. [`trusted-base.md`](trusted-base.md)：顶层定理每个前提的分类。

<!-- entry theorems-lines 300 -->

## 3. 实现函数模型与代码层证明

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `NgxReqLine.ngx_reqline_refines`、`NgxHeaders.ngx_headers_refines`、`NgxChunked.ngx_refines` | nginx 请求行、头部、chunked 的函数模型与 profile 关系精确对应 | nginx 对应的 profile 档 |
| `NgxChunked.nginx_rfc_agree` | nginx chunked 与 RFC chunked 在可接受输入上一致 | — |
| `HapHeaders.hap_headers_refines`、`HapChunked.hap_chunked_refines`、`HapReq.hap_req_agree` | HAProxy 函数模型对 profile 精化 | — |
| `LlhttpReq.node_req_agree`、`PingoraReq.pg_default_agree` | Node.js（llhttp）、Pingora 同上 | — |
| `BridgeReqLine`、`BridgeHeaders`、`BridgeChunked`、`BridgeHost`、`BridgePrh.prh_bridge`、`BridgeStatusLine.status_bridge` | nginx 的 C 函数（VST 证明）计算的就是函数模型 | VST 证明中的被调方合同假设（3 条已链接，CL）；桥接在 Rocq 9.3 中检查，与 VST 合同的同一内核连接见下方 `Link.*`（七个单元） |
| `BridgeProxyRequest.create_request_bridge` | nginx 上游请求写出器（默认配置）的 C 代码计算 `Pair.ngx_fwd` | 同上 |
| `CallerCompose.callers_c_req`、`CallerCompose.callers_run_c_req` | 请求行、头部、请求体三个调用方状态机的组合等于整条流上的判定 `c_req` | 调用方状态机由 VST 合同模拟（同一份纯模型） |
| `CallerHandoff.unified_c_req`、`CallerHandoff.unified_model` | 三个调用方按 nginx 的交接接起来（头部从请求行结束处、sw_start 开始；请求体从头部结束的 LF 之后开始），在它们读到的字节流上 `c_req` 接受同一请求 | 交接两端由 VST 定理给出；单元间字段对应与初始化仍是前提（`impl-closure.md` CH 节） |
| `LinkChunked.body_parse_chunked_caller_env`、`LinkHost.body_validate_host_caller_env`、`LinkHeader.parse_header_line_linked`、`LinkHeader.body_parse_header_line_caller_env`、`LinkReqLine.body_parse_caller_env`、`LinkReadHeader.body_read_shared_env`、`LinkReadHeaderB.body_read_header_shared_env`、`LinkReadHeaderB.body_process_headers_shared_env`、`LinkAlloc.alloc_link`、`LinkAlloc.body_alloc_shared_env`、`LinkReqLine.body_parse_shared_env`、`LinkHost.body_validate_host_shared_env`、`LinkHeader.body_parse_header_line_shared_env`、`LinkChunked.body_parse_chunked_shared_env`、`LinkChunked.body_chunked_filter_shared_env` | 七条调用边上，被调方的 C 函数体满足调用方证明所假设的合同（`funspec_sub` 或同一合同）；`LinkChunked`、`LinkHost`、`LinkReqLine`、`LinkHeader` 四条在调用方的复合类型环境中成立，`LinkReadHeader`、`LinkReadHeaderB`、`LinkAlloc` 在包含两个单元环境的共享环境 `ShimEnv` 中成立，调用方函数体也搬到了这个环境（`body_process_line_shared_env`、`body_process_headers_shared_env`）（链接等级 L2）。`LinkReadHeader` 把被调方的 `rec` 按每次调用实例化，`rd_of` 证明被调方的后置条件经事件翻译正是调用方的 `RD`；`LinkReadHeaderB` 对头部处理单元做同样的事（`R w`：终止事件前是请求其余部分，之后是连接字段、事件标志与日志），`RdRes.rd_res` 给出调用方的 `read_ok`；CL2-09 的 `*_shared_env` 把七条边的被调方函数体与三个调用方函数体都放进同一个环境 `ShimEnv`；`LinkAlloc` 在扩充后的 `REQ`（`brest_at`、`aux_at`）与 `CONF` 的实例 `ACONF` 上逐情形对应 alloc 的后置条件 | 程序级链接（L3）未做；`LinkChunked`、`LinkReqLine`、`LinkHeader`、`LinkReadHeader` 依赖统一布局 `ngx_http_shim.h`（UL），它与真实 nginx 的对应是可信基；`LinkReadHeader`、`LinkReadHeaderB` 的被调方被调合同（`Gl`）、`CONF` 与 `RF`/`RX` 的初始化仍是假设；`LinkAlloc` 的 `ACONF` 与 `RCONF` 的合成、被调方的被调合同仍是假设；其余 1 条边（CL08b）见 `contract-links.tsv` |
| `LinkStrlow.strlow_linked`、`LinkHl.hl_linked`、`Verif_hl.body_ngx_http_process_header_line` | MC：主路径合同闭合。`validate_host` 的 `Gprog` 中 `ngx_strlow` 的合同、`process_connection` 的 `Gprog` 中 `ngx_http_process_header_line` 的合同，在各自单元的同一环境中有函数体证明（后者从 fv-nginx 原样迁移），被调函数不再调用其他函数 | 主路径其余 16 条被调合同仍是假设（`main-links.tsv`、[`main-contracts.md`](main-contracts.md)） |
| `LinkStrcasestrn.body_strcasestrn_caller_env`、`LinkStrncasecmp.body_strncasecmp_caller_env`、`LinkStrncasecmpPcr.body_strncasecmp_pcr_env`、`StrncasecmpAdaptPcr.strncasecmp_pcr_sub` | MC04/MC05：`ngx_strcasestrn`（`process_connection`）与 `ngx_strncasecmp`（`process_request_header`、`proxy_create_request`）的函数体在调用方的复合类型环境中满足调用方合同；`ngx_strncasecmp` 的两种调用方形式（`"chunked"`、`"HEAD"`）都由同一份通用合同经 `funspec_sub` 推出，后者为本仓库新写 | 主路径其余 13 条被调合同仍是假设（`main-links.tsv`、[`main-contracts.md`](main-contracts.md)） |
| `MainLinks.main_links`、`MainLinks.nginx_c_no_smuggle_mc` | MC09：5 条闭合在端到端定理的同内核构建中陈述，并核对函数体证明针对的 funspec 就是 `Link.code_contracts` 所用 `Gprog` 的条目；`nginx_c_no_smuggle_mc` 是 `nginx_c_no_smuggle` 与它们的合取，公理经 `Audit.v` 审计 | 合取而非程序级链接：VST 的 `semax_func` 未在合并后的程序上实例化（[`vst-link.md`](vst-link.md)） |
| `SatParseLine.rl_pre_sat`、`SatE2E.rl_call_sat`、`SatE2E.nginx_c_sat_mem` | SAT：`ngx_http_parse_request_line` 合同的**完整**前置条件（直接从 funspec 读出，含 PROP、参数、全局量与 SEP）在真实内存中可满足：对每个长度小于 `2^64 - 1` 的字节串，在 `Link.rl_call` 的同一调用实例（`pos = 0`、新请求、`cap = |s| + 1`）上，有一个见证 Clight 程序的初始内存，在每个步数层级都满足前置条件（SAT-B）；端到端内核中对决策缓冲区 `xw` 实例化 | 见证程序的对象是静态变量（份额 `Ews`），不说明 nginx 运行到调用点时的内存就是它（SAT-C，留给 EX/L3）；其余六个单元未做（[`sat.md`](sat.md)） |
| `ExParseLine.ex_safe`、`ExE2E.nginx_c_exec_rl` | EX：请求行解析器的 Clight 函数体在一个经 VST 验证的整程序（`semax_prog`）中执行：程序由 SAT 的见证对象、单元原样的 `f_ngx_http_parse_request_line` 和调用它的 `main` 组成，`main` 检查返回码、`b->pos`、`r->state` 等于模型，否则卡死；实例化 VST 的可靠性定理，从 `Genv.init_mem` 给出的初始内存本身起任意步数安全（`VstInitSafe` 保留了 VST 顶层陈述丢掉的初始内存等式）；端到端内核中对决策缓冲区 `xw` 实例化 | 前提 `tcb.ec_mem_sub`（VST 顶层定理的假设）；终止性未证；对象是静态变量、调用方是 `main` 而不是 nginx；主定理的结论仍不由执行推出（[`ex.md`](ex.md)） |
| `ExRefine.reach_entry`、`ExRefine.entry_witness`、`ExRefine.parser_return_correct`、`ExRefine.parser_rc`、`ExE2E.nginx_c_exec_rl_ret` | EX-II：请求行解析器的显式执行精化。Clight_core 的多步关系上，初始状态经三步到达解析器入口（内存不变，实参与缓冲区即 SAT 的见证）；从初始状态可达的任何正常返回，返回值是 `Vlong (Int64.repr (r_rc))`（有符号读出即模型返回码），返回时内存中 `b->pos`、`r->state` 等于模型；端到端内核中对 `xw`、`rw` 实例化 | 部分正确性：不证明解析器会返回（终止性未证）；请求对象的其余字段未逐一检查；前提同上；新增 VST 公理 `Clight_core.ef_deterministic_fun`（[`ex.md`](ex.md)） |
| `LinkProgReqLine.prog_link_reqline`、`LinkProgHeader.prog_link_header`、`LinkProgChunked.prog_link_CL05` 与各边的 `prog_link_CLxx`；`LinkProgReqLine.ul06_clash_detected` | CompCert 的 Clight 链接接受 8 条调用边上调用方与被调方的程序（请求行组 5 个、头部组 4 个整体可链接），即同名全局定义相容、不引用对方私有符号、同名结构体相同；UL06 修正前的 `read_request_header` 副本与调用方链接失败 | 只是 L3 的前提，不是程序级验证；不说明合同可满足（CL2-03） |
| `SatReqLine.glob_wit_reqline`、`SatHeader.glob_wit_header` | 链接后程序全部全局变量的初始值（`globvars2pred`）推出 CL03、CL06、CL07a、CL04、CL07b 调用点处前置条件的全局部分（CL07b 的 `ngx_rrh_fmt_closed` 除外）（请求行的 `GLOB` 与 `read_request_header` 的格式串；`parse_header_line` 的 `lowcase` 表、"HTTP" 与头部处理的 6 个日志格式串），逐字节等于 C 初始化 | 只覆盖全局部分；外部全局量、经指针交给的对象、抽象谓词未覆盖（`sat-matrix.tsv`） |
| `LinkReqLine.reqline_layout` | 统一 shim 中 `ngx_http_request_t`、`ngx_buf_t` 的 CompCert 布局（大小、对齐、30 个字段偏移）在调用方与解析器两个环境中相同 | 是 shim 的布局，不是 nginx 的 |
| `ImplDecide.c_req_refines` | 实现层判定 `c_req` 精化模型判定 | — |
| `ImplConn.csim`、`ImplConn.creach_jreach` | nginx 实现层连接状态机单步模拟到链模型 `JStep` | — |
| `Link.code_contracts`、`Link.rl_call`、`Link.host_call`、`Link.hdr_call`、`Link.hdr_calls`、`Link.chk_call`、`Link.prh_call`、`Link.pcr_call`、`Link.conn_call`（`implementations/nginx/e2e/`，Rocq 9.1.1 单一内核） | 七个 VST 单元与主定理的全部依赖在同一次编译的 `model/` 上检查：七条 `semax_body` 原样成立；决策函数对模型函数的每类调用都是某个已证合同的实例，前置条件的 PROP 部分成立，合同的结果就是决策用的值（PROP 与返回值由 Ltac 从 funspec 对象读出，不复写合同）；`validate_host` 返回 `NGX_DECLINED` 当且仅当 fv-http 的 `validate_host` 拒绝；头部循环可能到达的每个位置都在 `parse_header_line` 合同范围内 | 主机名短于 `SIZE_MAX`；头部与 chunked 调用要求缓冲区非空；`process_request_header` 的配置前提（虚拟主机、日志）与 `create_request` 的前置条件不在调用点上检查；空间部分（SEP）只对请求行构造（下方 SAT）；见 [`vst-link.md`](vst-link.md) |

HAProxy、curl 的代码层结论以 VST 证明单元的形式在 `implementations/haproxy/`、`implementations/curl/`，尚未桥接到函数模型（[`limitations.md`](limitations.md) 第 2 节）。

<!-- entry theorems-lines 400 -->

## 4. 组合与端到端

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `Refine.compose` | 前端写出类 `F` 包含在后端已证忠实的写出类 `W` 中时，前端加后端不走私 | `F ⊆ W`；`gamma W be` |
| `Pair.pair_ngx_ngx`、`Pair.pair_ngx_hap`、`Pair.pair_hap_ngx` | 后端读出的请求序列是前端转发序列的前缀 | 前端写出满足 `ngx_front`/`hap_front` |
| `Pair.ngx_fwd_is_qser`、`ReqFwd.qser_roundtrip` | nginx 写出是通用发送器的输出；严格接收方原样读回 | Host 合法；分片拼回原文 |
| `Waf.waf_no_bypass` | 后端读出的是 WAF 检查过的请求序列的前缀，每条都通过规则 | 前端写出类上后端忠实（`faithful_on`）；WAF 看到全部字节 |
| `DownOrder.ngx_h3_downgrade`、`DownOrder.h2f_h1_identity` | H2/H3 → H1 降级：写出合法、与提交一一对应、顺序与身份保持 | nginx 翻译模型；不提前转发 |
| `XSpec.h1_xsecure`、`XSpec.h2_xsecure`、`XSpec.h3_xsecure` | 每个可达链状态都安全 | Host 合法、分片拼回、后端读方忠实且前缀稳定 |
| `SFChain.h2_chain_store_forward`、`SFChain.h3_chain_store_forward` | 存储转发链上的同一结论 | 同上 |
| `ImplSecure.impl_chain_secure`、`ImplSecure.impl_no_smuggle` | `ChainSecure1` 与不走私传递到 nginx 实现状态机 | 后端是 RFC 读者；`AllFwdable` |
| `Link.nginx_c_no_smuggle`、`Joint.nginx_c_sat`（`implementations/nginx/e2e/`） | 一个证明项同时引用七条 VST 定理、调用覆盖与 `impl_no_smuggle`；`impl_sat` 的同一次运行上，主定理的前提与结论和这次运行中每次已证 C 函数调用（请求行、头部循环每一次、`process_request_header`、上游写出）的合同前提同时成立 | 是合取：主定理的结论不是由 VST 定理推出的（VST 的可靠性定理没有实例化到 Clight 执行）；调用顺序仍是人工核对；PROP 部分；见 [`vst-link.md`](vst-link.md) 第 5 节 |
| `ImplScope.impl_chain_secure_scoped`、`ImplPool.pool_isolation` | 同上，限定作用域；连接池中每条上游连接读出的请求都来自某条客户端连接上实际收到的请求 | Host 合法、分片拼回、实现上限与作用域 |
| `ImplRI.guarded_xsafe` | 请求与响应交换：加守卫的 nginx 交换在每个可达状态上安全 | Host 合法、分片拼回；守卫拒绝覆盖域外的响应 |
