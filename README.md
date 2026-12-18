# fv-http

HTTP 报文分帧与请求走私的 Rocq 形式化。核心是 HTTP/1.1 报文分帧（RFC 9112，请求与响应两个方向）的主规范（master spec）和可执行的参考解析器；在它之上有：

- HTTP/2、HTTP/3（RFC 9113、7541、9114、9204）的线格式、帧层、流状态与报文层，以及 H2/H3 → H1 的降级翻译；
- 实现模型：nginx 1.31.10、HAProxy 3.5.0、Node.js 26.15.0（llhttp 9.5.0）、Pingora 0.9.1、curl 8.24.0 的函数模型，Envoy 1.40.2、Tomcat 11.0.30、Apache httpd 2.4.72、Go 1.27.5 net/http 的 profile 模型，浏览器（Chromium、Firefox）作客户端；
- 配对定理：前端写出、后端读入，后端按位置读出的请求序列是前端转发序列的前缀（不走私），统一在 `theories/Refine.v` 的组合定理下；H2/H3 客户端经 nginx、HAProxy、Envoy 降级到 H1 后端也有同样的定理；
- WAF（ModSecurity v2/v3、Coraza）作为检查器的不绕过定理，缓存（RFC 9111）与缓存键，PortSwigger（James Kettle）desync 工作的逐类映射；
- 模型中的走私与 bypass 见证（`*_smuggles`、`*_bypass`、`*_witness`）：在模型上可计算，说明某个前提一旦去掉结论就不成立；
- 代码层证明：nginx 解析器经 fv-nginx 的 VST 证明桥接；HAProxy 的 chunk 与 Content-Length 解析有 VST 证明，主解析器 `h1_headers_to_hdr_list` 在 Clight 上已证到请求行、头部段与 `http_msg_last_lf` 的组合（`rq_hdrs_ok`），函数入口与收尾、与模型的对应还在做；curl 的数字解析、Content-Length 循环、`Curl_verify_header` 和 chunk 解码器 `httpchunk_readwrite` 有 VST 证明（`haproxy-c/`、`vst/`）；nginx 的上游请求写出器 `ngx_http_proxy_create_request`（默认配置）经 fv-nginx 的 VST 证明桥接到 `Pair.ngx_fwd`（`bridge/theories/BridgeProxyRequest.v`）；
- 独立来源的用例对照：h2spec、gRPC 官方文档与互通测试、RFC 9204 附录 B、RFC 9114 §4.2–§4.3，以及 H3 请求流经 QPACK 解码器连接的组合用例，交给抽取出的模型，不运行任何实现（`validation/xcheck/`，见下文「独立用例对照」）。

设计文档：<https://claude.ai/artifact/2d5Enbz1v9etTDz4sY9STV>

## 可信等级：这些定理说明了什么

**先读 [`docs/assurance.md`](docs/assurance.md)。** 它按安全结论列出依赖的已证定理、模型与真实代码之间的精化方向、未验证假设，并给每条结论标等级（Assurance Matrix）。要点：

- **结论都是在模型里证明的。** `theories/` 下的定理不含 `Admitted`、不依赖公理（`scripts/check-assumptions.sh`、`scripts/check-assurance.sh`）。它们说的是模型的性质；推到真实程序，还要求模型与代码一致，而这一步的证据强弱不一。
- **等级**：L4 模型与 C 代码之间有机器证明；L3 对手写函数模型有全称精化；L2 profile 模型加有限实测；L1 只读源码。一条结论取所依赖部分里最低的等级。
- **配对（不走私）定理大多只到 L1。** 原因是前端一侧的写出器（`hap_fwd_req`、`env_fwd`、`ap_fwd`、`go_fwd`、`pg_fwd`、H2/H3 降级写出器，以及 nginx 默认以外的配置）都是读源码写出的模型，没有代码层证明；而组合定理要求前端模型过近似真实写出器，这一点目前只是人工判断。后端一侧可以更高（nginx 解析器 L4，HAProxy L3、部分 L4，Node.js L3），但整条结论受写出器限制。例外是 nginx 默认配置作前端：写出器有 VST 证明（`create_request_bridge`），后端把字段行冒号后的 SP 当 OWS 读掉也已证明（`ReqFwdSp`），所以 nginx→nginx 到 L4、nginx→HAProxy 到 L3。WAF 不绕过、浏览器 client-side desync、缓存键这几类结论也是 L1。
- **没有在真实环境复现。** 配对定理、WAF 不绕过等正向结论都没有在真实部署上验证。走私与 bypass 见证是模型上的结论；nginx、HAProxy、Node.js、curl 的部分偏差见证早先在编译出的程序上实测过（下表和各 profile 文档里写「复现过」「实测」的地方），Go、浏览器、WAF 的见证从未实测。**按项目决定，不再做真实软件或真实环境中的复现**，本仓库只做形式化证明和模型中的见证。
- 共同假设：版本与配置固定为各 profile 文档写明的那些；除 nginx（`ngx_rd_prefix`）与 Node.js（`node_feed`）外，输入按一次读完处理；不走私观察的是后端按位置读出的方法、target 和内容，不含字段值（Host 等字段另有定理，见 `TwoHop.v`、`EnvoyPair.env_reads_hosts`）。
- **可信基分四层**（`docs/assurance.md` 第 0.1 节）：逻辑层由 Rocq 内核保证；规范层（RFC 是否被正确理解和表达）、实现层（函数模型与代码是否一致）、部署层（版本、配置、拓扑与前提是否一致）都不由内核保证，各有写明的证据或假设。有几条定理是定义直接给出的（如 `every_profile_rfc`），不提供 RFC 一致性证据（第 0.2 节）。
- **端到端审计**：[`docs/assurance-e2e.md`](docs/assurance-e2e.md) 对 208 条顶层定理逐条列出已证依赖、模型前提与外部实现假设（I05），它们的陈述、125 个关键定义的定义体与文档中的指纹表由 `scripts/check-e2e.sh` 在 CI 中核对（不核对文档文字本身）。
- **可信基**：[`docs/trusted-base.md`](docs/trusted-base.md) 把新增顶层定理的前提分为已证 / 模型 / 外部 / 未建立（E06），列出 U1–U6 六处未建立的连接，其中 U1（降级写出顺序）已拆成 U1a（同步转发，已证）/ U1b（独立调度，仅 FIFO 保序）/ U1c（实现对应，外部假设）；Profile 精化审计见 [`docs/profile-refinement.md`](docs/profile-refinement.md)（E03）。
- **旧证明迁移审计**：[`docs/legacy-proof-audit.md`](docs/legacy-proof-audit.md) 把 180 条配对定理与 32 条基础或语义已变的定理分为 A 保留 / B 桥接 / C 补证 / D 重证（E01），`theories/Legacy.v` 证明旧观察是新规范 `ObsBy K_old` 的投影特例、`Full` 推出旧结论、反方向在 Host、边界、版本上各有反例（E02）；清单完整性、陈述快照与分类表由 `scripts/check-legacy.sh` 在 CI 中核对。
- **审计范围是固定清单**：`scripts/check-assurance.sh` 对 `scripts/assurance-manifest.txt` 里的 255 条定理逐条跑 `Print Assumptions`，条数写死在脚本里，清单外按名字模式新增的配对定理会让 CI 失败（第 0.3 节）。其余定理只经 `scripts/check-assumptions.sh` 扫描。README 里 `coq` 代码块引用的定理陈述由 `scripts/check-readme-theorems.py` 在 CI 中与源码逐条比对。
- **前提可满足**：`theories/NonVacuous.v` 说明配对定理不是空真：nginx、HAProxy、httpd 的前端类有具体实例，可执行后端读出全部转发请求，`go_be`、`envoy_be`、`apache_be` 都含会接受的后端（第 0.4 节）。Go、Envoy、Pingora 作前端时的具体实例还没有。
- **2026-12 外部评审后的修订**：按 RFC 与 gRPC 协议文档的逐条评审（F01–F10）修订了 QPACK 的 Required Insert Count、H2/H3 响应方向带请求方法、临时响应与 101、gRPC 状态优先级与 Trailers-Only 等；这些修订不涉及 242 条清单定理。几条定理的适用范围比名字窄（如 `grpc_server_profile_free` 只对新连接，任意压缩状态用 `grpc_server_st_profile_free`），引用时要带上（第 0.5 节，细目见 `docs/rfc-coverage.md`）。
- **多维证据矩阵**（第 5 节）：除了 L1–L4，每个组件按规约（S）、模型内部证明（M）、模型与代码对应（I）、独立验证（V）、组合（C）、可复现（R）六个维度分别打 0–4 分。nginx→HAProxy 这条链路在 M、V、C 上已经最高，差的是 I：nginx 写出器在默认配置下已经有 VST 证明并桥接到模型（`create_request_bridge`、`ReqFwdSp`），HAProxy 主解析器的 Clight 证明还没接到模型（**还在进行中**），整条链路的配对结论因此是 L3（HAProxy 后端的函数模型精化）。

## 结构

| 文件 | 内容 |
| --- | --- |
| `theories/Bytes.v` | 字节串与辅助函数（行切分、trim、分割） |
| `theories/Abnf.v` | L0：ABNF 深嵌入 `rule`、语义 `matches`、判定过程 `matchb` 及其可靠性与完备性 |
| `theories/Viable.v` | 可延展前缀判定 `viable`（`viable_spec`：某个词以它开头当且仅当为真），用于行内死前缀 |
| `theories/Grammar.v` | RFC 5234 / 9110 / 9112 的 ABNF 规则转写 |
| `theories/Spec.v` | `Pos`（报文位置）、`Profile`（24 个按位置索引的决策点）、`Req p`（L1–L3 关系）、`Allowed`（RFC 层非确定关系，等待分支在头部收齐后要求头部有效：`HeadEnded`、`HeadValid`）、`te_http10_closes` |
| `theories/Exec.v` | 可执行层 `spec p`（固定 Profile 的确定性解析器） |
| `theories/Mono.v` | `Req` 对 Profile 单调 |
| `theories/Sound.v` / `Complete.v` | 可执行层相对 `Req p` 的可靠性与完备性 |
| `theories/Prefix.v` | 前缀单调性 |
| `theories/SpRun.v` | SP 串等价 `sq`、`req_sim`：obs-fold 换成几个 SP 由接收方选，语义读字段值的每一处都与 SP 串长度无关 |
| `theories/Facts.v` | 用计算判定的文法事实（字节类、`conn_noctl_of` 等） |
| `theories/Early.v` | 头部收齐前的语义检查（`Exec.early`）：可执行层不在 `HeadEarlyBad` 的输入上等待（`exec_wait_not_early`） |
| `theories/Dead.v` | 行内死前缀的一致与活性（V6 续）：补全死前缀后解析器在行尾给出同一个 400，与输入切分无关；等待时输入既非 `HeadDead` 也非 `BodyDead`（`exec_wait_not_dead`） |
| `theories/Wait.v` | 等待的活性：可执行层只在头部未收齐、或头部已通过全部检查后读内容时等待（`exec_wait_head`），`spec_sound` 的等待分支由此成立 |
| `theories/Catalogue.v` | 决策点目录 `Point`、`RfcChoice`，与 `Profile` 记录互转 |
| `theories/Ambiguity.v` | 接受分支的完备性、边界唯一性、拒绝分支的宽松性反例 |
| `theories/Stream.v` | 一条连接上的请求序列 `stream`、`Agree`，以及跨 profile 的前缀一致性 |
| `theories/Deviation.v` | 偏差层：chunk 行与 trailer 节的 `ChunkDev`、`XChunked`（curl 式「读到 LF」「数据后 CR 串」由 `XChunkedL` 读），字段节的 `HeaderDev`、`XFields`（含保留坏名字、剥单独 CR、折行保留空白） |
| `theories/NgxChunked.v` | nginx 1.31.10 `ngx_http_parse_chunked` 的函数模型及其精化、偏差必要性、与 RFC 接收方的分帧一致 |
| `theories/NgxHeaders.v` | nginx 1.31.10 `ngx_http_parse_header_line` 的函数模型及其精化、四条偏差的必要性、与 RFC 接收方的字段节一致 |
| `theories/NgxReqLine.v` | nginx 1.31.10 `ngx_http_parse_request_line` 的函数模型、与偏差文法 `NgxRL` 的精化、四条偏差的必要性 |
| `theories/NgxReq.v` | nginx 1.31.10 整条请求的组合（请求行、头部行、chunked 与 `ngx_http_request.c` 里的检查）；`ngx_req_agree` 分帧一致，偏差见证 |
| `theories/NgxConn.v` | nginx 的客户端连接保持 `ngx_keep` 与 RFC 9112 §9.3 `persistent` 的对照（`ngx_keep_no_conn`、`ngx_keep_close_one`）；多行 Connection、子串匹配的偏差在 `NgxReq.v` |
| `theories/NgxResp.v`、`theories/NgxRespAgree.v` | nginx 作反向代理读上游响应的函数模型（状态行、HTTP/0.9 回退、长度判定）与五条偏差；`ngx_resp_agree`：与 RFC 客户端读出同一状态码和内容并停在同一字节 |
| `theories/NgxFwd.v` | nginx 写回客户端的响应（默认 proxy 配置）与 RFC 的对照，不拆分定理 |
| `theories/NgxCache.v` | nginx `proxy_cache` 作为 RFC 9111 缓存的实例 `ngx_cfg`，`ngx_store_sound` 与有效期偏差 |
| `theories/NgxH2.v`、`theories/NgxH3.v` | nginx 的 HTTP/2、HTTP/3 接收方（头部节与 DATA 帧的流状态视图）对照 RFC 9113/9114 模型，偏差只来自源码转写 |
| `bridge/theories/Bridge*.v` | nginx 的函数模型与 fv-nginx 的 VST 模型等价：请求行（含交给 `ngx_http_validate_host` 的主机）、chunked、头部行、`validate_host`，以及写出器 `ngx_http_proxy_create_request`（`create_request_bridge`，默认配置），所以 fv-http 的 nginx 定理说的就是 C 代码；见 `docs/nginx-bridge.md` |
| `bridge/theories/Impl*.v` | 实现精化（IR01–IR08）：nginx HTTP/1.1 路径的实现层连接状态机（`c->buffer`、`recv()` 任意分片、判定、写上游、关闭），请求判定 `c_req` 由 fv-nginx 的 VST 模型组合而成（`c_req_refines`），单步模拟到 `ChainTrace.JStep`（`csim`、`creach_jreach`），写出字节即 `qw_bytes_sp`（`cwrite_bridge`），`ChainSecure1` 传递到实现（`impl_chain_secure`，非空见证 `impl_sat`）；可信基逐项见 `docs/impl-refinement.md` |
| `bridge/theories/ImplScope.v`、`ImplRaw.v` | 假设消解与输入域（AD）：`AllFwdable` 拆成部署前提 `HostCfg` 与请求条件 `TargetFieldsOk`（`ok_of_split`），method 条件与长度界由 nginx 判定和连接推出（`c_req_method_token`、`conn_body_le`、`impl_chain_secure_scoped`），nginx 接受而超出范围的见证（`c_req_accepts_bad_target`、`c_req_accepts_ctl_value`）；客户端发任意字节（截断、分片、提前关闭）时 hop 2 不走私（`impl_raw_secure`、`raw_closed_frozen`）；输入域分类见 `docs/input-domains.md` |
| `bridge/theories/ReqLineUri.v`、`ImplTarget.v` | IR2-T4：nginx 转发的 target 由 C 代码算出：`uri_start .. uri_end` 与 `empty_path_in_uri` 等于模型 target 的 `uri_of`、`em_of`（`reqline_uri`、`c_uri_bridge`）；absolute-form 请求 nginx 只转发 path（`c_req_abs_target`），与原样转发的 `Pair.ngx_fwd` 不同，`impl_chain_secure_scoped` 因此只覆盖 origin-form，`impl_raw_secure` 按实际转发的请求陈述 |
| `bridge/theories/HeaderLowcase.v`、`ParseResume.v` | IR2-T6、T7：调用方填的 `lowcase_key` 在每个保留字段上就是小写名字，取自 VST 模型的 `lowcase_header`、`lowcase_index`（`parse_lowkey`、`hcaller_lowcase`）；头部行与 chunked 在 `NGX_AGAIN` 后从保存的状态续读，与一次读完相同（`parse_two_calls`、`chunked_two_calls`） |
| `bridge/theories/ImplTiles.v` | AD2：每个已提交请求是 nginx 在客户端字节一个连续区间上的判定（`WireSlice`），各次提交消费的区间按序首尾相接、不重叠（`Tiles`，`ngx_req_suffix`、`tiles_accept`，接入 `ImplScope.buf_inv` 与 `ImplRaw.impl_raw_secure`）；主定理的写出步用 C 模型算出的 `lowcase_key`（`HeaderLowcase.c_keys_bridge`、`ImplConn.cwrite_k_bridge`）；头部行与 chunked 的任意次续读（`ParseResume.parse_calls`、`chunked_calls`）；任意字节连接上不依赖 `RawScope` 的来源保证与严格推进（`ImplRaw.raw_tiles`、`raw_progress`，`ImplTiles.tiles_count`）；组合与依赖审计见 `docs/assurance-closure.md`、`scripts/impl-deps.py`（源码）与 `scripts/impl-deps-term.py`（证明项） |
| `bridge/theories/ImplPool.v` | 连接池（CP）：任意多个客户端与上游连接，上游连接按租用（`LIdle`、`LBusy`、`LGone`）在客户端之间复用（`keepalive`）；每个上游连接上后端读到的请求逐条是其上转发请求的像（`pool_secure`），第 k 条来自唯一一个客户端在它自己字节的一个连续区间上的提交（`pool_isolation`），不会混合或错归两个客户端的字节；转发记录、租用唯一、关闭后冻结（`pool_log`、`pool_lease_one`、`pool_gone_frozen`）；单连接模型 `ImplRaw` 是一客户端一连接的特例（`raw_embeds`）；两个客户端复用同一连接的非空见证（`Witness.pool_sat`）；见 `docs/connection-pool.md` |
| `bridge/theories/ImplRR.v`、`ImplRRWit.v` | 请求与响应关联（RR）：请求实例 id 与其客户端、提交序号、字节区间（`rr_instance`）；每个上游连接的等待队列（`rr_queue`）；响应按 RFC 9112 §9.2 交给最早等待的请求、交给发出它的客户端、不重复（`rr_owner`、`rr_unique`）；只读请求发出后到达的字节（`rr_read`）；一次交换止于最终响应（`rr_exchange_shape`）；归还须已有最终响应且无未读字节，停用的连接冻结（`rr_dead_frozen`）；后端合规时客户端收到的是对它自己请求的回答（`rr_e2e`）；两客户端复用一个连接各得其答的见证（`rr_sat`），以及把临时响应当最终响应时响应交给别的客户端的反例（`naive_leak`）。RRC：四个下标显式绑定的端到端定理（`rr_e2e_indexed`）；交换剩余是输入后缀且严格消费（`exchange_suffix`）；响应区间铺满连接字节（`rr_resp_tiles`）并与请求实例合并（`rr_instance_resp`）；FIN 与关闭后的冻结（`rr_fin_frozen`、`rr_bclosed_frozen`）与投递上界（`rr_deliver_bound`）；读者契约 `ExchangeRefines` 及端到端定理对满足契约的读者成立，`rfc` 满足而 `naive` 不满足（`naive_not_refines`）；见 `docs/request-response.md` |
| `bridge/theories/ImplSD.v`、`ImplSDWit.v` | 主线与请求走私定义的对接（INT）：把每个上游连接投影为 SD 的偏移配置，请求方向取 nginx 的写出终点与后端的读取记录，响应方向取后端的回答终点与 nginx 读出的交换终点；精确读者下读取记录即写出终点（`exact_runrec`）；请求方向不违反 K3 `MsgViolation`、K5、`Desync`（`pool_sd_k3`、`pool_sd_k5`），消息 `j` 恰是为第 `j` 条记录写出的字节（`pool_sd_instance`）；后端只写回答且读者满足 `ExchangeRefines` 时响应方向不违反 K3、K5（`rr_sd_k3_resp`、`rr_sd_k5_resp`）；两个方向与 `rr_e2e_indexed` 绑定到同一个 `j`（`int_secure`）；`rr_sat` 满足全部前提（`int_sat`），违约读者在响应方向违反 K3（`naive_resp_k3`）；见 `docs/integration.md` |
| `theories/ReqFwdSp.v` | 字段行写成「name: value」的转发请求 `qser_sp`（nginx 真正写出的形式）：严格读者读回 `qser_sp_roundtrip`，nginx、HAProxy、RFC 后端把冒号后的 SP 当 OWS 读掉 `faithful_sp_ngx`/`hap`/`spec`，配对 `pair_ngx_ngx_sp`、`pair_ngx_hap_sp`、`pair_ngx_rfc_sp` |
| `theories/HapReqLine.v` | HAProxy 3.5.0 `h1_headers_to_hdr_list` 请求行部分的函数模型 `hap_reqline`、与 `HapRL` 的精化、与 RFC `ReqLine`/`Head` 的对齐，以及 HAProxy 的 RFC profile `hap_profile` |
| `theories/HapHeaders.v` | HAProxy 3.5.0 字段节状态机与逐字段索引（Transfer-Encoding、Content-Length、Connection、Upgrade、Host、带 `_` 的名字）的函数模型；`hap_headers_refines`：模型恰好是 `Fields hap_profile` 再经 `index_all` |
| `theories/HapTrusted.v` | HAProxy 3.5.0 trusted 加固集合下的字段节函数模型 `hap_headers_t`（obs-fold 改写成空格、保留 CTL 与带 `_` 的名字、CL 前导零裁掉、相同的重复 CL 合并）；`hap_trusted_conservative`、`hap_trusted_fields`：untrusted 接受的字段节 trusted 以同样的标志与停止位置接受；各项放宽各有见证，`trusted_fold_htab` 说明 HTAB 开头的折行不是 RFC 的 obs-fold 读法 |
| `theories/HapChunked.v` | HAProxy 3.5.0 chunked 解析（chunk-size 上限 2^52、严格的 chunk-ext、trailer 过滤）的函数模型；chunk-ext 自动机与 RFC 文法等价，`hap_chunked_refines`，与任意 profile 的分帧一致 |
| `theories/HapReq.v` | HAProxy 3.5.0 整条请求的组合（URI/Host 检查、CL/TE 决策、版本、CONNECT 无内容、mux_h1 的 422/413/websocket 检查）；`hap_req_agree` 分帧一致，五条偏差的见证；所有见证都在编译出的 haproxy 3.5.0 上复现过 |
| `theories/HapConn.v` | HAProxy 的客户端连接保持：`hap_keep_rfc`、`hap_req_close`，两行 Connection 的见证 |
| `theories/HapResp.v` | HAProxy 作反向代理读服务器响应的函数模型（untrusted 加固集合）、与每个 RFC 响应 profile 的分帧一致、三条偏差 |
| `theories/HapFwd.v` | HAProxy `mux_h1` 写回客户端的响应与 RFC 的对照 |
| `theories/HapCache.v` | HAProxy cache 作为 RFC 9111 缓存的实例 `hap_cfg`，`hap_store_sound` 与偏差 |
| `haproxy-c/` | VST 证明（Rocq 9.1.1、VST 2.17、CompCert clightgen）：HAProxy 3.5.0 的 `http_char_classes` 表、`hex2i`、`h1_parse_chunk_ext` 和 chunk-size 行解析的 C 代码精化 `HapChunked.v` 的模型，接到规范关系 `CLine`；`http_parse_cont_len_header` 精化 `HapHeaders.cl_parse`；去 goto 改写由差分测试支撑，可信基见其 README；不在根目录的 dune 构建里 |
| `haproxy-c/h1/` | `h1_headers_to_hdr_list` 在 CompCert Clight 小步语义上的证明（不去 goto，**进行中**）：请求行与头部的各个标签、`http_msg_complete_header`（`step_complete`）、`http_msg_last_lf` 整块（URI 形式、scheme 与 authority、authority 与 Host 的一致性、补 Host、最后的 TE/CL 规则；`step_lastlf`，`LastLf.v` 等）、头部段的组合（`HdRun.v` 的 `hdrs_ok`），以及请求行 → 头部段 → `last_lf` 的整体组合 `rq_hdrs_ok`（`H1Run.v`：从任一请求行标签出发走到三台机器组合给出的出口，出口处的标志与 `hdr[]` 表由模型给出）已证；被调函数的契约落实、函数入口与收尾（包成 `Callstate`/`Returnstate` 的函数规范）、与 `HapReqLine.v`/`HapHeaders.v` 模型的对应还没做，见 `haproxy-c/README.md` |
| `theories/Llhttp.v` | llhttp 9.5.0（Node.js 26.15.0 的 HTTP 解析器）请求方向的函数模型：按 llparse 状态图逐状态转写的请求行、字段节（含 Content-Length / Transfer-Encoding / Connection / Upgrade 自动机）、chunked、一条消息 `ll_req` 与一条连接 `ll_stream`，Node.js 默认配置（不开 lenient 标志） |
| `theories/LlhttpHeaders.v` | Node.js 的 RFC profile `node_profile`；`ll_headers_refines`：llhttp 的字段节状态机恰好是 `Fields node_profile` 再经逐字段的 `lindex_all`（头部与 trailer 都成立） |
| `theories/LlhttpReq.v` | `ll_reqline_back`（llhttp 读完的请求行的形状）、`ll_chunked_agree`、`node_req_agree`：llhttp 与任何 profile 都接受时方法、target、版本、字段节相同，除升级提前退出外内容与边界也相同 |
| `theories/LlhttpResp.v` | Node.js 客户端方向（llhttp 读响应）：状态行 `ll_status`、Node 回调与 `after_headers_complete` 的分帧 `ll_resp`、1xx 交换 `ll_resps`；`node_resp_agree`、`node_exchange_agree`：llhttp 与任何 response profile 都接受时读法相同（CONNECT 非 2xx、Transfer-Encoding 非纯 token 列表、意外 101 除外，各有见证） |
| `theories/NodeReq.v` | Node.js 的十八条偏差（D1–D18）写成定理，带见证；Node.js 读循环 `node_feed`（同一串字节分几次读决定 Upgrade 之后的字节是否被丢掉）；所有见证都在 Node.js 26.15.0 上复现过（`validation/node/`） |
| `theories/TomcatProfile.v` | Apache Tomcat 11.0.30 的 profile `tomcat_profile`（只有定义，没有定理；依据与实测见 `docs/tomcat-profile.md`），抽取后可用 `fvh_server PORT tomcat` 运行 |
| `theories/NgxTomcat.v` | nginx 与 Tomcat 的配对（Tomcat 一侧是 profile 模型 `tomcat_profile` 加请求行偏差 D1/D2，不是代码级证明）：`xreq_write`（nginx 写出的请求上 D1、D2 不触发）、Tomcat 后端类 `tomcat_be`（含限制、懒读体后关闭）、`pair_ngx_tomcat`（默认、keep-alive、任意不碰分帧头的 `proxy_set_header`）、`pair_ngx_ws_tomcat`（WebSocket 隧道）、`pair_ngx_tomcat_abort`，见证 `ngx_set_cl_smuggles`；Tomcat 上的应用在前 `pair_tomcat_ngx`；relaxed 配置与 RFC 之外的 target：target 不透明引理 `xreq_write_vis`、`pair_ngx_tomcat_relaxed`；见 `docs/pair-nginx-tomcat.md` |
| `theories/NgxNgx.v` | nginx 串联 nginx 的细化：解析器不往后看 `ngx_req_ext`、截断请求不被接受 `ngx_req_cut`、nginx 读循环上的前缀定理 `ngx_rd_prefix`（任意读切分、提前回应后关闭、末尾截断、隧道）；配置与偏差合在一个前端类 `ngx_front_x`（默认、keep-alive、WebSocket、非分帧 `proxy_set_header`、字段值 CTL、不透明 target），`pair_ngx_ngx_x`、`pair_ngx_ngx_reads`、`pair_ngx_ws_ngx`；见证 `ngx_ngx_set_cl_smuggles`、`ngx_ngx_set_te_smuggles`、`ngx_ngx_uri_var_smuggles`（`$uri` 进 `proxy_pass`）、`ngx_ngx_ka_101_smuggles`；见 `docs/pair-nginx-nginx.md` |
| `theories/CurlProfile.v` | curl 8.24.0（libcurl 的 HTTP/1.1 客户端）的**响应** profile `curl_rprofile`，抽取后可用 `fvh_resp curl` 读响应；依据、定理与实测见 `docs/curl-profile.md` |
| `theories/CurlCore.v`、`theories/CurlResp.v` | curl 8.24.0 读响应的函数模型 `curl_resp`：状态行（含 `HTTP/` 回退成 200）、行收集与折行、`Curl_verify_header`、Content-Length / Transfer-Encoding / Connection 的处理、逐字节的 chunked 解码器、1xx 循环、字段节中途关闭时的处理 |
| `theories/CurlRespDev.v` | curl 的十三条偏差（C1–C10、C12–C14）、四条限制和说明 N6 都写成关于模型的定理，带见证；大多数对所有 `RProfile` 全称量化（curl 接受、每个 profile 都拒绝），C5、C9、C13 是两边都接受但切法不同 |
| `theories/CurlRespAgree.v`、`theories/CurlChunkAgree.v` | `curl_sl_agree`：curl 与 RFC 收方都接受的状态行读出相同的状态码和版本；`curl_chunked_agree`：两边都接受的 chunked 内容读出相同的数据并停在同一字节 |
| `theories/CurlRespFull.v` | `curl_resp_agree`：curl 与 RFC 收方都接受的整个响应读出相同的状态码和内容并停在同一字节；`curl_exchange_agree`：含 1xx 的整次交换；前提分别排除 C5、C7、C9、C13 |
| `theories/PingoraChunked.v` | Pingora 0.9.1 的 chunked 读取（httparse 1.10.1 `parse_chunk_size` 加 Pingora 的数据与 trailer 读取）的函数模型；`pg_chunked_agree` 与任意 profile 分帧一致，五条偏差与一条与 LF 结束读者的切分分歧 |
| `theories/PingoraReq.v` | Pingora 0.9.1 读请求的函数模型（httparse 请求行与字段节、URI 转义重解析、authority/TE/CL 校验、只读第一行 Connection）；`pg_req_agree` 分帧一致（字段节归约到 HAProxy 已证的 `XFields`），`esc_default_ok`，七条偏差，`pingora_profile`；见 `docs/pingora-profile.md` |
| `theories/PingoraResp.v` | Pingora 0.9.1 读上游响应的函数模型（状态行、1xx/101/204/304/HEAD、TE 只看最后一个元素、Content-Length、读到关闭、连接复用）；六条偏差的见证 |
| `theories/PingoraRespAgree.v` | `pg_resp_agree`：Pingora 与任何响应 profile 都接受的最终响应读出相同的状态码、字段节、内容和停止位置（前提排除 S1–S4） |
| `theories/PingoraFwd.v` | Pingora 0.9.1 的上游请求写出器 `pg_fwd`（是 `qser` 的实例）、Pingora 与 Node.js 作后端的 `faithful` 证明，以及 Pingora、nginx、HAProxy、Node.js 两两组合的配对定理；见 `docs/forwarding-models.md` |
| `theories/Browser.v` | 浏览器作 HTTP/1.1 客户端（client-side desync）：网页能让浏览器发什么 `fetch_allowed`（Fetch 标准、Chromium 禁用字段/方法表）、浏览器写出的请求 `br_write`（页面碰不到分帧，`br_write_framing`、`br_write_ok`）、Chromium 与 Firefox 的连接复用策略 `chrome_reuse`/`firefox_reuse`（从源码读出，没有规范）；浏览器与任何 RFC profile、nginx、HAProxy、Node.js、Tomcat 后端类、提前回应后关闭的服务器的配对定理 `pair_browser_*`，`BodyDev` 服务器的安全条件 `pair_browser_xspec`、`browser_get_only_safe`，见证 `csd_smuggles`、`csd_hijack`、`cors_options_smuggles`；见 `docs/browser-client.md` |
| `theories/NgxNode.v` | nginx 与 Node.js 的配对：D18 的精确范围 `node_req_agree_te`、llhttp 不往后看 `ll_req_indep`、Node 读循环上的前缀定理 `node_reads_prefix`，nginx→Node 默认与 WebSocket 配置的定理、无 `upgrade` 监听器时的读切分走私见证 `ngx_ws_split_smuggles`，Node→nginx `pair_node_ngx`；见 `docs/pair-nginx-node.md` |
| `theories/HapFwdPos.v` | HAProxy 把重新生成的 Content-Length 写在原分帧字段位置的转发模型与配对定理 |
| `theories/NgxUri.v` | nginx 1.31.10 的 URI 规范化 `ngx_norm`、`ngx_escape_uri`、`proxy_pass` 写给上游的 target，带 URI 部分时的配对定理，以及 nginx 路由路径与上游路径不同的三个见证 |
| `theories/EnvoyProfile.v` | Envoy 1.40.2（QUICHE BalsaFrame）的 H1 profile `envoy_profile`（依据与实测见 `docs/envoy-profile.md`），抽取后可用 `fvh_server PORT envoy` 运行 |
| `theories/EnvoyReq.v` | Envoy 作接收方（profile 模型 `envoy_profile` 加 D1–D7，不是代码级证明）：读法 `EnvReq`，中间件写法上偏差不触发 `env_write`，Envoy 后端类 `envoy_be` 与 `envoy_faithful`，体读法的限制 `env_body_te_cl` 等，七条偏差的见证 `env_d1_witness` … `env_d7_witness`；见 `docs/pair-envoy.md` |
| `theories/EnvoyPair.v` | Envoy 写给上游的请求 `env_fwd`（读源码写出）与 `env_fwd_is_qser`；Envoy 在前 `pair_env_rfc`/`ngx`/`hap`/`tomcat`/`env`，在后 `pair_ngx_env`、`pair_hap_env`、`pair_pg_env`；WebSocket 与通用升级 `pair_ngx_ws_env`、`pair_env_ws_rfc`、`pair_env_ws_env`；提前回应 `pair_env_abort`、`env_drops_expect`；路由 `env_reads_hosts`、`env_pool_first_routing`；走私见证 `env_set_cl_smuggles`、`env_generic_upgrade_smuggles`；见 `docs/pair-envoy.md` |
| `theories/GoProfile.v` | Go 1.27.5 net/http 服务器的 H1 profile `go_profile`（读源码得出，**未实测**；覆盖 Caddy、Traefik 等用标准库的程序），见 `docs/go-profile.md` |
| `theories/GoReq.v` | Go 作接收方（profile 模型加 G1–G9，不是代码级证明）：读法 `GoReq`，中间件写法上偏差不触发 `go_write`，Go 后端类 `go_be` 与 `go_faithful`，限制 `go_body_te_other`，九条偏差的见证 `go_d1_witness` … `go_d9_witness` |
| `theories/GoPair.v` | `httputil.ReverseProxy` 写给上游的请求 `go_fwd`（读源码写出）与 `go_fwd_is_qser`、`go_front_ok`；Go 在前 `pair_go_rfc`/`ngx`/`hap`/`tomcat`/`env`/`go`，在后 `pair_ngx_go`、`pair_hap_go`、`pair_pg_go`、`pair_env_go`；升级 `pair_go_ws_rfc`、`pair_go_ws_go`、`pair_ngx_ws_go`；走私见证 `go_raw_te_smuggles`；见 `docs/pair-go.md` |
| `theories/GoResp.v` | Go 的响应方向：读上游响应的模型 `GResp`、读者类 `go_rd` 与 `go_rfaithful`，Go 服务器写响应 `go_rw`、`go_writes_ok`；响应配对 `rpair_go_ngx`/`hap`/`tomcat`/`env`/`go`、`rpair_ngx_go`、`rpair_hap_go`、`rpair_pg_go`；偏差见证 `go_r1` |
| `theories/ApacheProfile.v` | Apache httpd 2.4.72 的 H1 profile `apache_profile`（依据与实测见 `docs/apache-profile.md`） |
| `theories/ApacheReq.v` | httpd 作接收方（profile 模型 `apache_profile` 加 A1–A6，不是代码级证明）：读法 `ApReq`，中间件写法上偏差不触发 `ap_write`，httpd 后端类 `apache_be` 与 `apache_faithful`，体读法的限制 `ap_body_cl_dup`、`ap_body_te_semi`、`ap_te_cl_closes`，六条偏差的见证 `ap_a1_witness` … `ap_a6_witness`；见 `docs/pair-apache.md` |
| `theories/ApachePair.v` | mod_proxy_http 写给上游的请求 `ap_fwd` 与 `ap_fwd_is_qser`；httpd 在前 `pair_ap_rfc`/`ngx`/`hap`/`tomcat`/`env`/`ap`，在后 `pair_ngx_ap`、`pair_hap_ap`、`pair_pg_ap`、`pair_env_ap`；WebSocket `pair_ngx_ws_ap`、`pair_ap_ws_rfc`、`pair_ap_ws_ap`；CVE-2023-25690 式 CRLF target 的走私见证 `ap_crlf_target_smuggles` 与 2.4.72 的检查 `ap_canon_refuses`；见 `docs/pair-apache.md` |
| `theories/ApacheResp.v` | 响应方向：httpd 的写法 `ap_rw`（`ap_writes_tc`：是 Tomcat 写法的特例）、httpd 读法类 `ap_rd` 与 `rfaithful_ap`；`rpair_ap_ngx`/`hap`/`tomcat`/`ap`、`rpair_ngx_ap`、`rpair_hap_ap`、`rpair_pg_ap`；见 `docs/pair-apache.md` |
| `theories/NgxH2Pair.v` | HTTP/2、HTTP/3 客户端经 nginx 到后端：nginx 的降级就是 `NgxH2.ngx_h2_section`（`NgxH3.ngx3_section`）的结果再经 `Pair.ngx_fwd`（`ngx_v2_fwd`）；H2/H3 新增的偏差（字段值两端空白）放进写出类 `qw_ok_ws`，往返定理 `qser_roundtrip_ws`，nginx、HAProxy、RFC、Tomcat 在其上 faithful；`ngx_h2_front_ws`、`ngx_h3_front_ws`；配对 `pair_h2_ngx_ngx`/`hap`/`rfc`/`tomcat`（及 `h3`）、`pair_v2_ngx_env`/`node`/`pg`，中途失败 `pair_v2_ngx_abort_ngx`/`rfc`，响应方向 `rpair_v2_ngx_*`；通用翻译器接实现后端 `trans_pair_h2`、`trans_pair_h2_chunked`；见 `docs/pair-h2-nginx.md` |
| `theories/NgxH2Witness.v` | H2 输入的计算见证：`proxy_set_header Content-Length 0`（`h2_set_cl_smuggles`）、`$uri` 进 `proxy_pass`（`h2_uri_var_smuggles`），不检查渲染的翻译器的两条见证经 nginx 没有输入（`ngx_refuses_unchecked_witnesses`），两端空白在覆盖内（`edge_ws_covered`） |
| `theories/HapH2.v`、`theories/EnvoyH2.v` | HAProxy 3.5.0、Envoy 1.40.2（nghttp2 1.66.0 / QUICHE）的 HTTP/2、HTTP/3 接收方：读取器返回 H1 一侧要写的方法、target、字段与 Content-Length（HAProxy 任意加固配置，Envoy 任意 `headers_with_underscores_action`）；与 RFC 9113/9114 模型对照的偏差见证（值两端空白、Host 与 `:authority`、target 改写、坏名字丢弃等）；见 `docs/pair-h2-hap-envoy.md` |
| `theories/HapEnvH2Pair.v` | HTTP/2、HTTP/3 客户端经 HAProxy 或 Envoy 到后端：降级就是 `Pair.hap_fwd_req`、`EnvoyPair.env_fwd`（`env_fwd_dev`）；写出在 `qw_ok_ws` 里（`hap_v2_front_ws`、`env_v2_front_ws`，前提 target 是路径、恰一个合法 Host）；配对 `pair_h2_hap_*`/`pair_h3_hap_*`、`pair_h2_env_*`/`pair_h3_env_*`（nginx、HAProxy、RFC、Tomcat 后端），中途失败 `pair_v2_hap_abort_rfc`、`pair_v2_env_abort_rfc`；见 `docs/pair-h2-hap-envoy.md` |
| `theories/Waf.v` | WAF 作为检查器：ModSecurity v3（libmodsecurity 3.0.18 + ModSecurity-nginx 1.0.5）与 Coraza 3.8.1 检查宿主解析好的请求；内容上限与超限动作 `waf_cfg`/`waf_body`（两者在边界差一个字节，`coraza_rejects_at_limit`）；`waf_no_bypass`：任意前端类、忠实后端、内容完整检查时，后端执行的请求按位置就是规则检查并放行的请求；ModSecurity 在 nginx 里的实例 `msn_no_bypass_*`（nginx、HAProxy、RFC、CL.0、httpd 后端，H2/H3 客户端），ModSecurity v2 在 httpd 里的实例 `msa_no_bypass_*`，Coraza 在 Go `net/http` 里的实例 `coraza_no_bypass_*`，进程内 `inproc_no_bypass`；bypass 见证 `partial_bypass`（ProcessPartial，无需解析分歧）、`msn_set_cl_bypass`、`msn_cl0_bypass`、`msn_uri_var_bypass`、`msn_ws_101_bypass`；见 `docs/waf.md` |
| `vst/proofs/verif_strnum.v` | 用 VST 2.17 证明 curl 的 C 函数 `str_num_base`（`vst/c/curl.c`，原样拷出）计算的就是模型里的 `CurlCore.str_num_base`；Content-Length 和 chunk-size 都经它读数。构建：`nix develop .#vst`、`vst/setup.sh`、`make -C vst`，CI 不跑 |
| `vst/proofs/verif_strparse.v` | 同一文件里的调用方：`curlx_str_number`、`curlx_str_hex`、`curlx_str_passblanks`、`curlx_str_numblanks`、`curlx_str_single`、`curlx_str_newline`，各自满足以模型写出的规格 |
| `vst/proofs/verif_clength.v` | `http_header_c` 里读 Content-Length 值的循环（原样拷出，C7 的处理在这里）返回成功当且仅当模型的 `CurlCore.cl_loop` 给出结果，且 `k->size`、关闭位与模型一致 |
| `vst/proofs/verif_verify_header.v` | 用 VST 证明 curl 的 `Curl_verify_header`（函数体原样拷出）在任何 `headerline` 下返回 0 当且仅当模型的 `CurlCore.verify_header` 为真，否则返回 8 |
| `vst/proofs/verif_chunk.v` | chunk 解码器 `httpchunk_readwrite`（原样拷出）从任意状态、任意输入走到 `CurlCore.chunk_run` 的状态，交给下游的数据和 trailer 行与模型相同，含 17 位 chunk-size 上限和 4096 字节 trailer 上限；`chunk_steps.v` 是逐字节的对齐引理 |
| `theories/Response.v` | 响应方向：status-line、`Resp p eof m`（按请求方法与状态码定长度，含读到连接关闭）、响应 profile `RProfile`（status-line 宽松空白等）、`RAllowed`、可执行层 `spec_resp` 及其可靠性、完备性、单调性、边界唯一性；`Exchange`（1xx 临时响应后接最终响应） |
| `theories/RWait.v` | 响应方向的等待分支（V6）：`Content-Length: zz`、死状态行 `HTTP/1.1 2x`、死 chunk 行都不许等（`rwait_*_not_allowed`） |
| `theories/RRole.v` | 响应接收者角色（用户代理、代理）的见证：`rstrict` 对两种角色都不合规（`ua_must_unfold`、`proxy_must_strip`） |
| `theories/RStream.v` | 一条连接上的响应流：按未完成请求的顺序逐个读交换，遇到关闭、隧道、无效或不完整即停，多余数据不当作响应；跨 profile 前缀一致（`rstream_comparable`） |
| `theories/H1Ser.v` | 发送方：请求序列化 `ser`、可序列化条件 `ser_ok`、往返定理 `ser_roundtrip`；中间方转发 `fwd`（去逐跳字段、按 Content-Length 重新分帧、加 Via、版本改为 1.1）与 `no_smuggling_through_proxy` |
| `theories/RSer.v` | 响应方向的发送方：响应序列化 `rser`、可序列化条件 `rser_ok`（状态码三位、无 TE、1xx/204/CONNECT 2xx 不带 Content-Length、HEAD/304 不带内容、其余以 Content-Length 分帧）、往返定理 `rser_roundtrip`；中间方转发响应 `rfwd` 与 `no_response_splitting_through_proxy` |
| `theories/FwdSer.v` | 代理写回的通用响应写出器：chunked 重编码、读到关闭定界、保留上游 Content-Length 与版本 |
| `theories/Proxy.v` | 代理转发前的改写：absolute-form 时用目标的 authority 重写 Host（`host_rewrite`、`proxy_host_agrees`），TRACE/OPTIONS 的 Max-Forwards 为 0 时自己回答、否则减一且从不生成（`mf_step`、`mf_chain_ends`） |
| `theories/Server.v` | 服务器回什么：`server_ok`（若干 1xx 后一个最终响应；不给 HTTP/1.0 客户端发 1xx；101 只在请求带 Upgrade 时发且只切换到客户端提供的协议；426 带 Upgrade；带 Upgrade 就在 Connection 里列出 upgrade；Expect: 100-continue 加 Upgrade 时先 100 再 101；205 不带内容），`server_exchange_roundtrip`：任何客户端 profile 都把这些响应原样读回 |
| `theories/Client.v` | 客户端发什么：`client_ok`（Host 等于目标的 authority；TE 不含 chunked 且在 Connection 里列出 TE；TRACE 不带内容；100-continue 只用于有内容的请求），`pipeline_roundtrip`：只有最后一个请求可以结束持久连接的流水线，被任何服务器 profile 按顺序原样读回；`fwd_end_to_end`：转发不改目标、内容和端到端字段的值与顺序 |
| `theories/LastHop.v` | 最后一跳：absolute-form 转成 origin-form（`origin_target`，OPTIONS 且路径为空时用 "*"，`options_star`）；给 HTTP/1.0 客户端的响应加 Connection: close（`rfwd_client`、`no_persistence_with_http10`）；转发 101 时保留 Upgrade 并加 Connection: upgrade（`rfwd_up_keeps_upgrade`） |
| `theories/Conditional.v` | 验证器与条件请求：三种 HTTP-date 格式（rfc850 两位年份按 50 年规则，`rfc850_year_window`）、实体标签列表（引号内可含逗号和反斜杠）与强/弱比较、按 RFC 9110 §13.2.2 顺序求值的 `eval_pre`（304/412/是否执行 Range），各条“必须忽略”规则都证成了“去掉该字段结果不变”的定理 |
| `theories/Range.v` | Range 请求：解析 ranges-specifier（单位不区分大小写，数字不设上限），`range_decision` 给出 200/206/416，`partial_ranges_in_bounds`、`unsatisfiable_iff`、`partial_order`（按请求顺序返回）、`partial_body_exact`（每段恰是表示的对应字节），Content-Range 的生成与解析及其往返定理 |
| `theories/Cache.v` | HTTP 缓存（RFC 9111）：Cache-Control 解析（未知指令忽略 `unknown_directive_ignored`）、新鲜度寿命（s-maxage > max-age > Expires > 启发式）、`current_age`、`may_store`（no-store、private、Authorization、206 需 Range 支持）、`reuse` 给出 服务/验证/转发/504（no-cache、must-revalidate、Vary、max-stale、无时钟、不安全方法直写）、Age 字段生成、304 字段更新、不安全方法的失效 |
| `theories/CacheMore.v` | 缓存（续）：多份存储响应按 Date 选最新（`select_most_recent`）、验证请求带上 ETag/Last-Modified、缓存内只求值 If-None-Match/If-Modified-Since（缺 Last-Modified 用 Date）、转发 If-None-Match 时不加部分响应的标签、304 只更新验证器匹配的存储响应、HEAD 更新或失效、不完整响应只回答完全覆盖的范围（`from_piece_exact`）、指令的发送语法、代理透传 Cache-Control |
| `theories/CacheKey.v` | 缓存键与源站读法：`KeySound`（同键的两个请求转发给源站的目标与 Host 相同），nginx 默认 `proxy_cache_key` 的 `ngx_default_key_sound`、HAProxy `sha1_hosturi` 的 `hap_key_sound`；见证：nginx 默认键不含客户端 Host（`ngx_key_dev_target_uri`）、配 `proxy_set_header Host $host` 时同键异 Host（`ngx_key_host_poison`）、用 `$uri` 做键（`ngx_uri_key_poison`），HAProxy 的 absolute-form 与 origin-form 同键（`hap_key_abs_collide`）、http 与 https 同键（`hap_key_dev_scheme`） |
| `theories/NgxCacheUse.v` | nginx 1.31.10 何时用存下的响应：键、Vary 变体（`ngx_http_file_cache_vary`）、`valid_sec`、`proxy_cache_revalidate` 的验证请求；`ngx_use_sound`：nginx 提供的，`Cache.reuse` 也提供；偏差：Vary 里逗号后的制表符藏住后一个名字（`ngx_vary_dev_tab`）、`Vary: a, *` 照存照用、空字段与缺字段相配、请求的 no-cache 与 only-if-cached、超过 128 字节的 ETag 验证时不发送（`ngx_reval_dev_long_etag`） |
| `theories/HapCacheUse.v` | HAProxy 3.5.0 何时用存下的响应：请求侧不查缓存的条件、键、过期、`process-vary on` 的二级键（Accept-Encoding 位图、Referer、Origin）；`hap_use_sound`、`hap_store_pv_sound`；偏差：按可接受编码而非字段值匹配 Accept-Encoding（`hap_vary_dev_ae`）、only-if-cached 未命中时转发 |
| `theories/Origin.v` | 生成侧规则：IMF-fixdate 生成且能被解析器原样读回（`imf_render_roundtrip`）、Date 的生成与补全、Last-Modified 不晚于 Date、弱 ETag 标记与 ETag 往返、客户端 If-Range 规则、304 只带规定字段、206 单段带 Content-Range 而 multipart/byteranges 每段带 Content-Range 且头部不带、无效 Content-Range 不重组、请求中的 Content-Range |
| `theories/AuditFixes.v` | 第三次需求审计（`validation/results/requirements-audit-3.md`）补上的两条：缓存不存 CONNECT 的 2xx 和 101，所以缓存里的内容不来自隧道（`tunnel_not_stored`）；416 带 `Content-Range: bytes */len` 且能原样读回（`range_416_content_range`） |
| `theories/Sender.v` | 其余发送方与中间方规则：同名字段合并成一行（Set-Cookie 除外）且保留全部值、Connection 列出全部连接专用字段且只列这些、隧道关闭时先转发已关闭一侧的数据、源服务器对 100-continue 立即回应、URI 规范化幂等、客户端请求的范围升序且合并（不能读 multipart 时只请求一个范围） |
| `theories/SenderRules.v` | 发送方的连接规则（`client_nonpersistent_close`、`serve_nothing_after_close`）、request-target 形式、列表与 quoted-pair 的生成、Host 放第一个 |
| `theories/Client206.v` | 客户端处理 206：目标 URI 没有 authority 时 Host 为空、按每段自己的 Content-Range 读出范围、强验证器相同且相接的两段合并后仍是同一表示的片段（`combine_true`）、合并结果覆盖全部时按带长度的 200 处理、合并时用新响应的字段（Content-Range 除外） |
| `theories/Kettle.v` | James Kettle 的 desync 工作在本规范里的见证：CL.0/0.CL 载荷上 RFC 侧读法唯一（`cl0_needs_a_deviation`、`zero_cl_second_request`），被当作内容的字节本身是一条请求，nginx 的读法相同；映射与缺口见 `docs/kettle-mapping.md` |
| `theories/ReqFwd.v` | 请求方向的通用发送器 `qser`（Content-Length 或 chunked 分帧）、往返定理 `qser_roundtrip`，后端侧的 `faithful`（后端要么拒绝、要么恰好读出那一条请求并停在边界）与连接级的 `be_stream_prefix` |
| `theories/Pair.v` | nginx `ngx_http_proxy_create_request` 与 HAProxy `h1_make_reqline`/`h1_make_headers`/`h1_make_eoh` 的请求方向转发模型，各自证明写出的字节就是一个 `qser`；四条配对定理（两种顺序、同实现自组合、任意 RFC 后端），以及两条边条件失效的见证；缺口清单见 `docs/pair-nginx-haproxy.md` |
| `theories/RPair.v` | 响应方向的配对：后端写出的响应 `rwrite`（`oser` 加所回答的方法，`rw_ok`）、前端读者 `rfaithful`、一条连接 `rd_stream`；`rd_stream_prefix`：前端读到的是后端写出序列的前缀；`exchange_pair_of`：接上请求方向的配对定理，前端读到的第 i 个响应就是后端对第 i 个转发请求的回答；任何 RFC 响应 profile 都忠实（`rfaithful_spec`）；见 `docs/pair-response.md` |
| `theories/Refine.v` | 配对定理的统一框架：观察 `obs`（按位置的方法、target、内容，不含字段）、系统性质 `NoSmuggle`、写出类的具体化 `gamma`、组合定理 `compose`（`F ⊆ W` 且后端在 `gamma W` 里 ⇒ 不走私），`be_stream_prefix*` 都是它的实例；精化律 `nosmuggle_front_refine`（前端模型须过近似）、`gamma_accept_subset`（后端接受集合可过近似、读法须精确）、`gamma_antitone`、`nosmuggle_refine_both`；欠近似前端不可靠的见证 `under_approx_front_unsound`；见 `docs/assurance.md` |
| `theories/ProfileSets.v` | profile 的四个集合：请求接收方不变量 `RfcReqProfile`（`ws_colon = false`），`allowed_accept_req_iff`、`rfc_req_top`，`raw_not_rfc_req`（P_RFC_req ⊊ P_raw 的见证），`real_req_rfc`（各实现 profile 都在 P_RFC_req 里）、`real_accept_allowed`；固定 profile、对全部输入成立的 `hap_one_profile_all_inputs`、`node_one_profile_all_inputs`；见 `docs/assurance.md` |
| `theories/NonVacuous.v` | 配对定理不是空真：前端类有具体实例（`ngx_front_w0`、`hap_front_w0`、`ap_front_w0`），可执行后端在 nginx、HAProxy、httpd 后读出全部转发请求（`live_*`，`ngx_hap_chain_nonvacuous`），`go_be`、`envoy_be`、`apache_be` 含会接受的后端（`*_be_accepts`）；见 `docs/assurance.md` 第 0.4 节 |
| `theories/RPairImpl.v` | nginx、HAProxy、Pingora、Node（llhttp 客户端）的响应读者忠实性（`rfaithful_ngx`、`rfaithful_hap`、`rfaithful_pg`、`rfaithful_node`）；nginx、HAProxy 写回客户端的响应是 `rw_ok`（`NgxW.ngx_writes_ok`、`HapW.hap_fwd_rw`） |
| `theories/RespWriters.v` | Node.js 26.15.0 `ServerResponse` 与 Tomcat 11.0.30 `prepareResponse` 的响应写出器模型（`node_writes_ok`、`tc_writes_ok`）；见证：Node 应用写错 Content-Length 时 RFC 客户端、nginx、HAProxy、Node 把注入的字节读成下一个请求的回答（`node_cl_poison`），Pingora 不复用有残留字节的连接（`node_cl_pg_stops`），Tomcat 截断超长写入（`tc_cl_truncates`） |
| `theories/RPairs.v` | 双向配对定理：nginx/HAProxy 四种组合、Pingora → nginx/HAProxy/Node、nginx/HAProxy → Node、Node → nginx、nginx → Tomcat（`rpair_*`） |
| `theories/ReqFwdDev.v` | 带偏差的请求发送器：字段值可带 CTL、target 可为任意不含分隔符的 `/…`；nginx 与 HAProxy 作为后端仍原样读回（`ngx_dev_write`、`hap_dev_write`，target 当作不透明的词），配对定理推广为 `pair_dev_*`，`Pair` 里两条「未覆盖」见证改为有定理 |
| `theories/BodyDev.v` | 内容分帧的偏差词汇 `BodyDev`（CL.0：按方法、路径或无条件不读 Content-Length 内容）与带偏差的 `XReq`；CL.0 后端下配对定理成立的条件（`pair_ngx_xspec`）及其必要性（`cl0_backend_smuggles`：nginx 在前时后端读出未转发的 `GET /evil`），0.CL 两跳分歧 `zero_cl_hops_disagree` |
| `theories/ConnState.v` | 连接状态：按位置取 profile/后端的 `cstream`、`be_cstream`（任意 profile 排程不分歧 `cstream_comparable`；按位置变化的 CL.0 偏差 `position_decides_cl0`）；停顿与超时 `tstream`（RFC 接收方只读前缀 `tstream_rfc_prefix`，超时后复用连接的偏差 `pause_desync`）；first-request routing `route_first_ok`、`first_request_routing` |
| `theories/Expect.v` | HTTP/1.1 早响应与 Expect：后端早答后关闭（`pair_ngx_eclose`）或读完内容都不分歧，早答后接着读是 CL.0（`early_skip_smuggles`）；前端停发内容后关闭连接则安全（`abort_then_close`），复用连接则把下一条请求读成内容（`abort_then_reuse_desyncs`） |
| `theories/ExpectResp.v` | Expect: 100-continue 的响应方向：前端把每条转发的请求与它的最终响应配对（`resp_pair`、`early_final_pairs`），把 100 当最终响应的前端被毒化（`naive_100_poisons`） |
| `theories/ExpectTiming.v` | 任意时序下的 Expect: 100-continue：每条请求给出客户端动作与服务器动作，`expect_timing_safe`；早答后复用连接的失步 `expect_abort_reuse_desyncs`、`expect_skip_smuggles`（Kettle 2025 的 Expect 类） |
| `theories/TwoHop.v` | 两跳的字段节与连接上的第一条请求（Kettle 类 2、9）：后端看不到前端没写的字段 `two_hop_no_hv`，nginx 只看字母数字和 `-` 的名字（`hap_ngx_vh` 见证 V-H），`pair_hosts`：后端读到的第 i 条 Host 就是前端写的；只校验第一条请求的绕过 `first_request_validation_bypass` 与逐条校验的 `validation_each_safe`、`routing_first_safe` |
| `theories/TwoHopHap.v` | 两跳的字段节，后端换成 HAProxy 的请求模型 `HapReq.hap_req`（`haproxy-c/h1` 证明所针对的模型）：任何写出在 `qw_ok_ctl` 里的前端（nginx、HAProxy、浏览器、Pingora、target 合规的 Envoy）之后，HAProxy 读到的字段表就是写出的字段表经 `index_all`（`ffaithful_hap`），不会自己补 Host；`two_hop_hap_no_hv`：没有 H-V；`two_hop_hap_values`：除 Content-Length、Connection、Upgrade 与带 `_` 的名字外，HAProxy 按顺序看到写出的值（含 Host、Transfer-Encoding）；唯一的 V-H 是 `_` 过滤（`hap_vh`） |
| `theories/Tunnel.v` | 隧道（Upgrade/101）：前端恰在看到 101 时切换则后端读到转发请求的前缀且隧道字节一致（`tunnel_agree`）；前端只看 Upgrade 请求头就切换、后端拒绝时，后端把隧道字节读成请求（`ws_smuggle`） |
| `theories/Reads.v` | 以「读」为单位的接收方：缓冲读取与拼接后的 `stream` 完全相同、与切分无关（`rd_stream_concat`、`rd_split_invariant`）；丢弃同一次读剩余字节的偏差使结果依赖切分（`rd_drop_split_matters`） |
| `theories/H2Wire.v`、`theories/H2Msg.v` | HTTP/2 线格式（帧、字段块、一条流的报文）与报文层（字段列表何时是合法请求）；边界由长度前缀决定，决策点只决定接受与否；HEADERS 带 PRIORITY 标志时先去 padding 再去 5 个优先级字节（`strip_headers`、`demo_prio_*`）；http(s) 请求的空 `:path` 在与 profile 无关的一层就被拒绝（`accepted_http_path_nonempty`） |
| `theories/H2Frame.v`、`H2State.v`、`H2Flow.v`、`H2Settings.v` | HTTP/2 帧层全集与错误分级、流状态机与 RST_STREAM/GOAWAY、流控窗口、SETTINGS 与 PING（H2-S1–S4）；CONTINUATION 不引起状态转移（`continuation_no_transition`），stream 0 上的 SETTINGS/PING/WINDOW_UPDATE/GOAWAY 是连接级帧（`stream0_connection_frames`）；流控分接收与发送两个方向，DATA 只动接收窗口、WINDOW_UPDATE 只动发送窗口（`data_moves_only_receive`、`window_update_moves_only_send`），新流取当前的初始窗口（`new_stream_uses_current_initial`） |
| `theories/H2Resp.v`、`H2Push.v` | HTTP/2 响应方向（带请求方法：HEAD 与 CONNECT 2xx 的无内容规则）、中间响应（1xx 不能结束流、不支持 101、「终响应头」与「完整响应」分开）、CONNECT、cookie 拼接（H2-S5）与服务器推送的接收规则（H2-S6） |
| `theories/H2Send.v`、`H2Enc.v` | HTTP/2 发送方：帧级规则与连接前导（H2-S7a）、报文级规则与 HPACK 编码器（H2-S7b） |
| `theories/H2Errata.v` | RFC 9113 对 idle 流上 DATA 的两条 MUST 只在 §5.4 下一致，按 §5.4 读而不是近似 |
| `theories/Hpack.v`、`theories/HpackTables.v` | HPACK（RFC 7541）解码及其正确性（编码器在 `H2Enc.v`）；连接级压缩状态 `pipeline_st`（任意起始状态下 profile 无关 `pipeline_st_profile_free`）；动态表大小更新出现在字段之后是解码错误（`update_after_field_is_error`），Huffman 填充总是校验（不再是决策点，HPACK 剩两个决策点）；表与测试向量由 `scripts/gen-hpack.py` 从 RFC 生成 |
| `theories/H2Trans.v`、`theories/H2Stream.v` | 降级翻译层：H2 请求重新序列化给 H1 后端并交给 `stream` 读（算例）；渐进转发与候选见证 2 |
| `theories/H3Wire.v`、`H3Frame.v`、`H3Stream2.v` | HTTP/3 线格式与两处跨版本不对称、帧层全集（H3-S1）、流层（H3-S2）；两个入口对截断的读法一致：流正常结束时最后一帧不完整，`H3Wire.h3_front` 给 `NTrunc`（H3_FRAME_ERROR），与 `H3Frame.h3_scan` 相同，除非已完整的帧已经构成无效的帧序列，那时先到的 H3_FRAME_UNEXPECTED 保留（`h3_front_truncation_agrees`、`h3_front_trunc_iff_scan`），流结束后不再等待（`h3_front_ended_decides`）；帧层错误在流继续增长或结束后保持不变（`h3_front_err_app`，修订前后面跟半个帧时会退回「仍在等待」，`h3_front_remembers_sequence_error`） |
| `theories/H3Msg.v`、`H3Settings.v`、`H3Cancel.v`、`H3Push.v`、`H3Send.v` | HTTP/3 报文语义（H3-S3）、SETTINGS（H3-S4）、取消与错误码（H3-S5）、服务器推送（H3-S6）、发送方与 QPACK 编码器（H3-S8）；请求流的完整结果 `h3_outcome` 区分等待、帧层连接错误、H3_REQUEST_INCOMPLETE、字段节解码失败、畸形报文与接受，`h3_read` 是它在接受上的投影（`h3_read_is_projection`）；流结束后必有结论（`h3_outcome_progress`，对不会阻塞的解码器），同一流上的第二个请求是错误而不只是不被接受（`h3_second_request_is_error`）；解码器可以回答「阻塞」时用 `h3_outcome_q`，多一个结果 `OBlocked`（等编码器流，区别于等请求流字节的 `OWait`），流结束后要么已决定、要么因本流某个字段节阻塞而等编码器流（`h3_q_ended_outcomes`、`h3_q_blocked_why`），已决定的结果不随编码器流推进而改变（`h3_q_final_stable`），没有字段节阻塞时必已决定（`h3_q_unblocked_decides`）；后两条的前提 `dec_later` 对具体 QPACK 连接的证明在 `QpackH3.v` |
| `theories/Observe.v` | 跨协议统一的观察结果理论：一个读者（输入是一条流到目前为止的字节或事件、是否已结束，环境是它依赖的其他流）的结果分三态：已决定、等本流输入、等其他流；四条性质 `WellBehaved`：已决定的结果随输入增长、环境推进都不变（`Stable`），不在等其他流的结果不随环境推进改变（`OtherStable`），流结束后不再等本流输入（`EndProgress`），观察相同则状态相同；由此得到决定不会撤回（`decided_persists`）、同一条流的两个前缀上的决定相同（`decided_unique`）、结束时的结果就是任何更早的决定（`end_is_earlier_decision`）、结束后等其他流的状态一旦结束就已决定（`end_other_then_decided`）；四个实例：HTTP/1.1 请求、HTTP/2 响应流、gRPC 调用、HTTP/3 请求流经 QPACK 解码器连接（`all_layers_well_behaved`），HTTP/3 的等待其他流在插入到位后消解（`h3q_other_resolves`） |
| `theories/CompSpec.v` | 请求走私通用组合理论的规范层（阶段一，见 [`docs/composition.md`](docs/composition.md)）：跳上的逻辑请求 `lreq`（身份、来源、边界、内容、权威、字段节）、合法改写 `rewrites`、七个保持性质 `Cardinality`/`Boundary`/`Order`/`Content`/`Authority`/`Field`/`Identity` 及 `Semantic`、`Full`；蕴含（`identity_order` 等）与不蕴含的见证：边界一致不推出语义一致（`boundary_not_semantic`）、语义一致不推出边界一致（`semantic_not_boundary`）、顺序弱于身份（`order_not_identity`）、计数弱于顺序（`cardinality_not_order`）；跨协议请求身份 `rid` 与 `IdPreserving`，只看字节的字段节绑定不保持身份（`content_binding_not_injective`）；接受与提交、结局 `fate`、在提交点陈述（`committed_ignores_provisional`）、量化范围 `scope` |
| `theories/CompAgree.v` | 组合理论阶段二，Agreement：两个读者（可跨协议，经输入翻译）的一致性 `Agree`；`WellBehaved` 推不出一致（`well_behaved_not_agree`）；结束输入上的一致推出任意时刻的一致（`agree_from_end`）；报文读者（`CompStream.v`）是 Observe 读者，`WellBehaved` 当且仅当前缀稳定（`mr_well_behaved`、`stable_of_well_behaved`） |
| `theories/CompStream.v` | 组合理论：报文读者 `mreader`、连接上的请求序列 `mstream`、边界一致提升为序列前缀可比 `mstream_comparable`（不依赖 Observe，`Stream.stream_fuel_comparable` 现在是它的实例） |
| `theories/CompRefine.v` | 组合理论阶段二，Refinement：对任意载体的忠实接收方 `faithful_mr` 与通用配对定理 `hop_safe`；前缀序传递 `prefix_by_trans`；后端精化 `mstream_refine`、`hop_refine_back`，前端精化 `hop_refine_front`；反方向的反例 `over_accept_unsound`、`under_approx_sender_unsound` |
| `theories/CompCompose.v` | 组合理论阶段二，Composition：`Safe(A,B) ∧ Relay ∧ Safe(B,C) ∧ Compatible → Safe(A,C)`（`safe_trans`，跨协议）、任意多跳 `chain_safe`；前提必要性 `relay_rewrite_breaks`、`tolerance_breaks`、`reorder_breaks`；读者在输入翻译下组合封闭 `precompose_well_behaved`、`agree_precompose` |
| `theories/CompTrace.v` | 组合理论阶段二，Trace Safety：前端写出/中止、交付、后端读取任意交错的系统；任意时刻 `B_t ⪯ F_t`（`trace_prefix`）与边界不变量（`trace_boundary`），稳定性取自 Observe（`trace_safe_wb`）；中止后复用连接的走私见证 `abort_reuse_breaks` |
| `theories/CompInst.v` | 组合理论阶段三：已有 HTTP 定理作为实例。`ReqFwd.be_stream_prefix`、`ReqFwdDev.be_stream_prefix_on`、`Expect.be_stream_prefix_close`、`TwoHop.fbe_stream_prefix`、`Stream.stream_fuel_comparable` 的连接级归纳已改为通用定理（`pair_step_is_hop_safe`），阶段三时 178 条配对定理中 144 条经由这一步；新结论：任意时刻任意交错下的不走私 `h1_trace_safe`（任意 RFC profile）、`ngx_trace_safe`，后端读者保留解析器的等待、拒绝与关闭标志，增量读取等于整段解析的前缀（`h1_trace_batch` 对 `Stream.stream_fuel`、`ngx_trace_batch`），两跳链路 `h1_chain`、`h1_chain_ngx_hap`（中继保序是前提）；统计见 `docs/composition.md` 第 3 节 |
| `theories/CompIdent.v` | 请求身份唯一性：`UniqueIds` 是独立性质（`identity_allows_duplicates`：`[r,r]` 满足 Identity、Order、Semantic、Full），由跨协议的身份生成器证明（HTTP/1.1 连接内序号、HTTP/2/3 开流时递增流号、QPACK 流内序号、gRPC 流内编号），开流与提交分开：可达状态已分配与已提交身份都唯一（`allocated_unique`、`generated_ids_unique`、`commit_once`），流号不可复用（`stream_reuse_refused`），已开的流可乱序提交（`commit_any_order`、`out_of_order_commit_reachable`），内容相同的请求身份不同（`same_content_distinct_ids`），身份决定来源（`origin_functional`），Identity 保持唯一性（`identity_preserves_unique`） |
| `theories/CompObs.v` | 观察等价与允许改写分离：`ObsEq K`（维度 K 上投影相等）是等价关系并随维度弱化（`obs_equivalence`、`obs_weaken`、`obsby_trans`）；允许改写有方向，不自反、不对称、不传递（`rewrite_not_refl`、`rewrite_directed`、`rewrite_not_trans`）；不允许改写时 `Full`、`Semantic` 即 `ObsBy`（`full_none_obs`、`semantic_none_obs`） |
| `theories/CompSched.v` | 其余配对定理的通用形式：带状态与隧道的读者 `sched_safe`（WebSocket/升级隧道 `Tunnel.tunnel_agree`、提前关闭 `NgxTomcat.tunnel_agree_close`、按位置换 profile `ConnState.be_cstream_prefix_on`、响应方向 `RPair.rd_stream_prefix`），中止写出后关闭 `abort_safe`（`EnvoyPair.abort_then_close_on`、`Expect.abort_then_close`），读切分循环 `rloop_safe`（`NgxNgx.ngx_rd_prefix`）；接入后 179 条配对定理中 175 条传递依赖通用定理，例外是 Node.js 读循环（结果依赖读的切分），见 `docs/composition.md` 第 4 节 |
| `theories/CompMux.v` | 多路复用连接上按流号的 Identity：逐流一致 `MuxAgree` 对任意帧交错成立（`mux_safe`），按位置的一致对正确接收方也不成立（`mux_positional_fails`），沿链路组合（`mux_trans`）；降级到 HTTP/1.1 时按位置命名保持身份当且仅当无流出现两次（`one_per_stream_id`），每流至多一个请求时成立（`rq_one_per_stream`，HTTP/3 实例 `h3_downgrade_id`），一流两个请求时不成立（`two_per_stream_breaks`） |
| `theories/InstH1.v` | 协议实例化 I01：HTTP/1.1 跳的完整逻辑请求（身份、来源、边界、方法/target/版本/内容、Host、头部与 trailer 字段），对任意 RFC profile 是 `Full` 前缀（`h1_full`、`h1_full_parts`、`h1_read_end`；前后端来源记录独立时：`h1_full_indep`、`h1_identity_origin`），任意交错下是 `Semantic` 前缀（`h1_trace_semantic`）；见 `docs/composition.md` 第 9 节 |
| `theories/InstIdent.v` | 协议实例化 I02：`H2State.conn_recv` 的运行与 HTTP/3 请求流（RFC 9000 §3.2 隐式开流）都是 `CompIdent.Gen` 的运行（`h2_reach_gen`、`h3_reach_gen`）；开流、传输层结束（远端半关闭、Size Known/Data Recvd）与请求提交（字段块完整、未重置、解码已决定）分开，store-and-forward 与 early-forwarding 两档（`h2_committed_opened_ended`、`h2_continuation_delays_commit`、`h3_committed_complete`）；HTTP/3 提交绑定到当时的 QPACK 状态并要求请求被接受（`h3x_commit_accepted`、`h3_header_decided_not_accepted`）；`commit_any_order_gen` |
| `theories/InstQpack.v` | 协议实例化 I03：QPACK 表相关的前缀解析 `qsec_of_raw`，带执行历史的解码器运行 `HRun`，到达/解码/当前三张表（`dq_conn_sound_arrival`、`three_tables_differ`） |
| `theories/InstGrpc.v` | 协议实例化 I04：gRPC 的 HTTP 请求、调用、消息三种身份（`grpc_ids_distinct`、`grpc_msgs_gen`、`grpc_msgs_rechunk`、潜在消息域 `grpc_proxy_msg_id_space` 与观测域 `grpc_proxy_obs_msg_ids`、字节偏移边界 `grpc_msg_ends_body`） |
| `theories/Legacy.v` | 迁移 E02：旧配对定理的结论形状 `LegacyShape` 等价于 `ObsBy K_old`（`legacy_shape_obsby`），`Full` 推出旧结论（`full_legacy`、`h1_full_legacy`），四条 RFC 配对升到 `Full`（`rfc_pair_full`），反方向反例（`legacy_not_full_*`），旧读者不看关闭标志（`legacy_reads_past_close`、`legacy_to_view`） |
| `theories/ProfileRefine.v` | 迁移 E03：带观察映射的语义精化 `RefinesBy`、安全保持 `safety_preservation`；五类 Profile 的实例：RFC 选择 `rfc_choice_agree`、更严格 `stricter_refines`/`profile_update_keeps`、兼容扩展不是精化 `extension_not_refinement`、实现偏差与未知行为（`docs/profile-refinement.md`） |
| `theories/CrossId.v` | 迁移 E04：跨层身份；`h2_downgrade_id`、`h3x_downgrade_id` 在协议运行上重证降级映射单射与定义域完整（取代 `CompMux.h3_downgrade_id`），`h3x_h1_identity` 把 H3X 提交、QPACK 接受、降级写出顺序（前提 `DowngradeOrder`）与 H1 `Full` 接起来；`goodmap_compose` |
| `theories/H3Live.v` | 评审 R06：带字节与字段节对应的 HTTP/3 提交见证 `h3x_live_corresp`（具体 QPACK 前缀解析器 `qprefix_parse`，`ArrivalCorrespondence` 对到达表成立）；收尾 S01、S03：在 RFC 9204 静态表上的提交见证 `h3x_live_rfc` 与解码错误见证 `h3x_error_rfc` |
| `theories/TraceRefine.v` | U5：轨迹精化。`RefinesClose`（接受时同剩余、请求按 `S` 相关、抽象关闭则具体也关闭）推出改标意义下 `Traces(具体) ⊆ Traces(抽象)`（`trace_refines`）与轨迹安全保持（`trace_safety_preservation`）；只比较忘掉关闭标志的读者不够（`close_matters`）；`profile_le p q` 时带关闭标志的 `p` 精化不关闭的 `q`（`profile_trace_refines`、`h1_profile_trace_safe`）；两个都带关闭标志的 profile 之间 `profile_trace_refines_close`、`h1_profile_trace_safe_close` |
| `theories/SecTight.v` | W01、W03、W04：`Inv` 的准确含义与可达见证 `reach_two_unread`；nginx 实际关闭读者上的第 1 跳 `Full`（`ngx_full_close`）与 `chain_security_close`；三方独立来源记录下端到端 `Semantic` 的充要条件（`ngx_chain_semantic_indep`、`ngx_chain_identity_origin`），每跳一致充分不必要（`ngx_chain_origin_hops`、`ngx_chain_hop_origin_not_needed`） |
| `theories/ChainTrace.v` | W02：两跳与 nginx 合成一个执行系统（联合步 `JStep`），每个可达联合状态满足联合不变式与端到端 `R_chain` 前缀（`chain_trace_safe`）及端到端 `Semantic`（`chain_trace_semantic`） |
| `theories/ChainBatch.v` | W05：联合轨迹与批处理链的对应。nginx 的写出恰为其提交前缀经 `fwd_of` 的像（`chain_fwd`），两个接收方的提交都是批处理链 `chain_batch` 在当前线上字节上的前缀（`chain_trace_batch`，每跳复用 `trace_batch`） |
| `theories/ChainRun.v` | W06：可执行联合步 `jstep_fn` 与其可靠性 `jrun_sound`；非空见证 `chain_run_witness`（三个写出，nginx 改写并转发两个后关闭，后端正常提交两个）与 `chain_run_safe` |
| `theories/HapTrace.v` | W07：HAProxy 模型的前缀稳定性 `hap_req_app`、`hap_full_stable`（由模型自身的精化定理得出），单跳轨迹安全 `hap_trace_safe`，前端 → nginx → HAProxy 联合执行的实例 `ngx_hap_chain_trace`、`ngx_hap_chain_semantic`、`ngx_hap_chain_batch` |
| `theories/HapPolicy.v` | HAProxy 作中间件：显式转发策略关系 `HapPolicy`（不得改动：方法、target、内容、Host、`hap_req_hidden` 以外的字段；声明的改写：版本改为 HTTP/1.1、重新生成分帧（chunked 带原 trailer，或 Content-Length 等于内容长度）、删去 `hap_removed` 中的逐跳字段），`hap_fwd_policy`；带连接生命周期的中继 `hap_relay_close` 与 `hap_relay_close_policy`、`hap_relay_close_count`、`hap_reads_close_mr`、`hap_relay_close_after_close`；批处理链 前端 → HAProxy → 后端 的 `hap_mid_chain_gen`、`hap_mid_chain_semantic`（在 `W_h1` 上：HAProxy 不改写 Host，不需要声明 authority 改写），RFC 后端 `hap_rfc_mid_semantic` 与 HAProxy 后端 `hap_hap_mid_semantic`；见证 `hap_policy_witness`（Host、Keep-Alive 原样转发，Proxy-Connection 删去） |
| `theories/MidChain.v` | `ChainTrace` 联合系统对中间件参数化：读者 `mr1`、写出 `fwd`、检查 `ok`、策略 `Pol`；`MStep`、`MReach`、`mreach_parts`、`mid_trace_safe`（两跳各自 `Inv`，中间件写出是其提交的 `Pol` 像，后端提交是前端写出的 `R_mid` 前缀）、`mid_trace_semantic`，可执行联合步 `mjstep_fn` 与 `mjrun_sound` |
| `theories/HapChain.v` | HAProxy 接入联合轨迹：`hap_mid_trace`，前端 → HAProxy → RFC 后端 `hap_rfc_mid_trace`、`hap_rfc_mid_trace_semantic`，HAProxy → HAProxy `hap_hap_mid_trace_semantic`；非空见证 `hap_chain_run_witness`（三个写出，HAProxy 读入两个、Host 不变地转发，读到 `Connection: close` 后停读，后端提交两个）与 `hap_chain_run_safe` |
| `theories/SecLattice.v` | W08：五条安全性质之间的蕴含与独立。Origin 蕴含 Order（`origin_order`），Request 与 Origin 恰为 `Semantic`（`request_origin_semantic`），Boundary、Request、Origin 在单对列表上相互独立（`indep_request`、`indep_origin`、`indep_boundary`），列表语义不足以保证生命周期（`indep_conn`）；`four_suffice` 不含 Connection，五条的最小充分集见 `SecObs.v` |
| `theories/SecObs.v` | X01：链的统一观察对象 `cobs`（第 1 跳、第 2 跳、生命周期分开）上的五个谓词；最小充分集 {Boundary, Request, Origin, Connection}（`five_from_four`），四条各自不可去掉（`obs_indep_*`）；链模型的观察满足全部五条（`chain_obs_secure`，`ConnO` 对任意位置的关闭成立）；联合执行中关闭后提交与写出不再变化（`trace_closed_frozen`） |
| `theories/ChainOrigin.v` | X03：联合轨迹中的三方独立来源记录。端到端 `Semantic` 当且仅当后端与前端记录一致（`chain_trace_semantic_iff`），每跳一致充分不必要（`chain_trace_origin_hops`、`chain_trace_hop_origin_not_needed`），可达状态上的不一致见证（`chain_trace_origin_mismatch`） |
| `theories/ChainRelay.v` | X02：联合轨迹与 V 系列批处理中继的对应。nginx 的写出是 `ngx_relay_close` 的前缀（`chain_trace_relay`），后端提交是其上批处理流的前缀（`chain_trace_relay_back`、`chain_trace_hop2`），RFC 后端的端到端关系由 `ngx_e2e_chain` 原样得出（`ngx_rfc_chain_trace_e2e`） |
| `theories/H2Chain.v` | X04–X07、Y01–Y03：HTTP/2 客户端 → nginx → HTTP/1.1 后端作为一个执行系统。放宽写出类上的 RFC 忠实性 `spec_full_exact_ws`，nginx 实际字节上的版本 `spec_full_exact_ws_sp`；每条流的输入由本次运行的帧给出（`in_frame`、`in_run`，HPACK 按连接状态解码），`hreach_inputs`、`h2_commit_input_bound`、`h2_commit_fields_exact`、`h2_commit_body_exact`；nginx 的实际 H2 翻译 `h2tr`；跨协议关系 `R_h2`；`h2_chain_corresp`（及 `qw_bytes_sp` 实例 `h2_chain_corresp_sp`）：每个后端提交有且仅有一个前端流，且不同提交对应不同流；target 条件只要求本次运行的写出（`rt_ok`） |
| `theories/H2Run.v` | X08、Y01：HTTP/2 联合系统的可执行步与一次具体运行 `chain_h2_witness`（帧载荷带 HPACK 编码的字段块与 DATA；两个并发流，完成顺序与打开顺序相反，后端按 3、1 提交）；`chain_h2_witness_bound`：后端请求的内容与方法、target 来自本次运行的帧 |
| `theories/H3Chain.v` | X09、Y02：HTTP/3 的对应结论，复用 `H3XF`、`ngx_h3_fwd` 与 QPACK 状态：`h3_chain_safe`、`h3_chain_corresp`、`h3_chain_corresp_sp`；`h3_hrt_global_false`：原来的全称 target 前提在 `reject := fun _ => false` 这类配置下不可满足，现改为 `rt_ok` |
| `theories/H3Run.v` | Y04：HTTP/3 联合系统的可执行步 `j3run_sound` 与一次具体运行 `chain_h3_witness`（两条流，流 4 先于流 0 提交，内容来自本次运行的 DATA 帧），`chain_h3_witness_corresp` 实例化全部前提 |
| `theories/SFChain.v` | Y05：store-and-forward 的跨协议定理 `h2_chain_store_forward`、`h3_chain_store_forward`：提交时请求已完整到达并被接受，后端提交的就是那时到达的内容；Z06：`h2_commit_final`、`h3_commit_final`，提交时记录的内容在之后每个状态不变 |
| `theories/CrossOrigin.v` | Y06：跨协议的独立来源记录，经 nginx 的提交列表比较（`OriginAgree`）：`h2_origin_corresp`、`h3_origin_corresp`、`h2_origin_iff`；按位置比较在具体运行上失败（`h2_origin_positional_fails`、`h3_origin_positional_fails`） |
| `theories/XSpec.v` | Y07：三种前端共用的安全陈述 `XSecure` 与实例 `h1_xsecure`、`h2_xsecure`、`h3_xsecure` |
| `theories/H2Accept.v` | Z01：HTTP/2 的 nginx 接受（`H2ImplementationAccepted`）与 RFC 消息层接受（`H2RFCMessageAccepted`）分开定义，差异由兼容条件 `H2Compat` 列出：`h2_impl_rfc`、`h2_commit_accepted`；nginx 提交而 RFC 拒绝的可达运行 `h2_dev_commit` |
| `theories/H3Bound.v` | Z02、Z05：HTTP/3 字段节由本次运行的 HEADERS 字节读出（`QSectionBound`、`J3ReachB`）：`qpack_section_input_bound`、`h3_commit_fields_bound`；RFC 9204 静态表、RFC 初始表上的运行 `h3_chain_witness_bound` |
| `theories/ChainSecure.v` | Z03：组合规格 `ChainSecure`（XSecure、来源、边界、生命周期、提交被接受）在同一执行上的 H1/H2/H3 实例：`h1_chain_secure`、`h2_chain_secure`、`h3_chain_secure`；R02：`h3_chain_secure_bound`（`J3ReachB` 运行同时给出 `ChainSecure3` 与字段节绑定 `FieldsBound3`）；R03：H1 生命周期含后端关闭后状态冻结 |
| `theories/Sat.v` | Z07：最终定理前提的非平凡满足者：`h1_final_sat`、`h2_final_sat`、`h2_final_strict_sat`、`h3_final_sat`、`chain_secure_sat`；R03：`h2_origin_fires_sat`，两个不同来源、经提交列表一致的记录上来源条件实际生效 |
| `theories/H2Glue.v` | R01：联合输入模型 `in_run` 对帧拼装 `H2Wire.glue` 的独立单元语义 `u_run` 的精化：`in_run_glue`（全部接受时 HPACK 状态与各流首部节、内容、尾部节相同）、`in_run_ok_blk`、`in_run_ok_hst`（任意接受标志下 HPACK 状态相同）、`hreach_glue`；`glue_split_witness`：字段块拆在被拒 HEADERS 与 CONTINUATION 上，Z06 的读法失败 |
| `theories/StreamTrace.v` | F1：提前转发的单跳轨迹 `TStep`（待发字节是某个合法写出的前缀，`TDone` 完成，`TAbort` 中止并关闭）；`stream_safe`、`stream_no_pending_commit`：后端请求是已完成写出的前缀，待发字节不产生请求 |
| `theories/H2Early.v` | F3、F4：nginx 关闭请求缓冲时的 HTTP/2 → HTTP/1.1 联合系统 `EStep`；`ereach_treach`：第二跳是提前转发轨迹；`early_corresp`：后端每个请求属于一个已完成、已结束的流，满足 `R_h2`，不同请求对应不同的流 |
| `theories/H2EarlyRun.v` | F6：可执行步 `erun_sound`；`early_run_witness`：流未结束时线上已有未完成请求的字节，结束后后端得到 "hi"；`early_reset_witness`：请求体中途重置，之后任何后端事件都不产生请求 |
| `theories/H3Early.v` | F5：HTTP/3 的提前转发。`h3_done_app`、`view_app`、`front_view`：流的完整帧只增长，首部块不变、DATA 只增长；联合系统 `QStep`；`qreach_treach`、`early3_corresp`：后端每个请求属于一个已完成、已结束的流，经开始时的 QPACK 状态满足 `H3Req` 与 `R_h2` |
| `theories/H3EarlyRun.v` | F5：可执行步 `qrun_sound`；`early3_run_witness`、`early3_reset_witness`（同 HTTP/2 的两个运行） |
| `theories/Security.v` | 五条安全性质在 前端 → nginx → 后端 链上的陈述 `BoundaryI`、`RequestI`、`OriginI`、`OrderI`、`ConnI` 与证明：通用的 `chain_security`，实例 `ngx_rfc_security`、`ngx_hap_security`，轨迹部分 `ngx_rfc_connection_traces`；性质、前提、反例与外部假设的对照见 `docs/security-properties.md` |
| `theories/ClosePolicy.v` | V07：实现关闭策略的条件精化。附加关闭策略的读者 `with_close`；`close_policy_refines`：精化当且仅当抽象策略关闭蕴含具体策略关闭（条件精确），`close_policy_safe` 传递轨迹安全；nginx 实例 `ngx_close_refines`、`ngx_close_trace_safe`（任意 `early`）、`ngx_close_policy_matters` |
| `theories/HapFull.v` | V06 / U3（HAProxy）：HAProxy 后端的完整观察。`hap_req_agree_full` 加上版本与字段；`hap_full`、`hap_full_sp`：`qw_ok` 写出下（含 nginx 的「name: value」字节）HAProxy 读到 `Full` 前缀，字段名限于 `keep_hap`（`N_hap`）；`hap_drops_us` |
| `theories/ScopeCompose.v` | V06：不同实现观察范围的组合。任意后端的链 `ngx_chain_gen`，端到端范围是各跳范围的交（`ngx_chain_semantic`）；nginx → HAProxy 实例 `ngx_hap_e2e`，nginx 的转发范围含于 HAProxy 的（`ngx_scope_in_hap`），两者范围不同（`scope_strict`） |
| `theories/NgxPolicy.v` | V04：nginx 的字段级转发策略 `NgxPolicy`：未授权维度（方法、target、内容、`ngx_req_hidden` 之外的字段）保持，允许的修改（HTTP/1.1、Host、分帧、逐跳字段、trailer）按声明进行（`ngx_fwd_policy`）；中继的写出按位置是转发读入的策略像、数目相同（`ngx_relay_close_policy`），读入在关闭后停止（`ngx_reads_close_mr`、`ngx_relay_close_after_close`） |
| `theories/NgxE2E.v` | V05：前端 → nginx → RFC 后端的多跳组合 `R_e2e = req_sim ∘ NgxPolicy ∘ R_ngx`（`ngx_e2e_chain`）；共同观察范围 `N_e2e` 上在改写 `W_e2e hostv` 下的端到端 `Semantic`（`ngx_e2e_semantic`），连同两跳各自的 `Full`（`ngx_e2e`）；见证 `ngx_policy_rewrites` |
| `theories/RelayClose.v` | V01：带关闭标志的 nginx 中继 `ngx_relay_close`（提前关闭策略 `early` 为参数），写出是 `ngx_relay` 的前缀（`ngx_relay_close_prefix`），视图是 nginx 关闭读者所读的前缀（`ngx_relay_close_mr`），链定理 `ngx_hap_chain_relay_close`、`ngx_rfc_chain_relay_close`，见证 `ngx_relay_close_stops` |
| `theories/TraceFull.v` | V02：与 `req_sim` 相容的观察去掉存在量词（`profile_trace_safe_compat`）；完整请求语义上的 profile 轨迹安全 `h1_full_trace_safe_close`、`h1_profile_trace_semantic` |
| `theories/SpFull.v` | V03（U4）：nginx 真实写出的「name: value」字节上的 `Full`（`h1_full_sp`）与带关闭标志的轨迹版本 `h1_full_sp_trace_safe_close` |
| `theories/NgxFull.v` | U3（nginx）：nginx 后端的完整观察。`ngx_req_agree_full` 在 `ngx_req_agree` 上加版本与字段的一致；`ngx_full`：`qw_ok` 写出下 nginx 读到 `Full` 前缀（字段限于 nginx 保留的名字）；`ngx_drops_fields`：含下划线的字段名与 trailer 被丢弃 |
| `theories/Middle.v` | U2：中间件的读入 → 写出。通用读写系统在任意交错下每个时刻满足 `Relay`（`relay_reach`）；nginx 的读入转发循环 `ngx_relay` 满足 `Relay`、写出都在 `ngx_front` 中（`ngx_relay_relay`、`ngx_relay_front`、`ngx_relay_steps`）；无 `Relay` 前提的链 `ngx_hap_chain_relay`、`ngx_rfc_chain_relay`；分块函数丢内容的反例 `ngx_relay_part_needed` |
| `theories/CloseExec.v` | U5 加强：可执行语义的关闭标志是所接受请求的函数 `close_of`（`spec_close_canon`），带关闭标志的完备性 `spec_complete_close`，两个 profile 都接受时关闭标志相同 `spec_close_agree`，`profile_le` 下关闭标志相等的精化 `stricter_refines_close` |
| `theories/QpackStatic.v` | 生成文件（`scripts/gen-qpack-static.py`）：RFC 9204 附录 A 的 QPACK 静态表，99 项，nghttp3 与 ls-qpack 两份转写逐项一致才输出 |
| `theories/LegacyBridge.v` | 评审 R05：由 `scripts/check-legacy.sh --update` 生成，147 条旧形状配对定理各一个内核检查的 `ObsBy K_old` 桥接实例 |
| `theories/DownOrder.v` | U1：降级写出顺序 = 流提交顺序；带写出的运行 `H3XF`、`H2ReachF`（提交即转发），提交日志与写出逐项对应（`h3xf_log`），`h3xf_downgrade_order`、`h2f_downgrade_order` 证明 `DowngradeOrder`，`h3xf_h1_identity`、`h2f_h1_identity` 去掉该前提；nginx 的 H3 翻译写出都在 `ngx_h3_front` 里（`ngx_h3_downgrade`）；`downgrade_order_not_free`；独立调度 `QSched`：FIFO 保序（`qsched_fifo_order`），任取不保序（`qsched_pool_breaks`） |
| `theories/E2E.v` | 迁移 E05：抽象组件模型上的端到端定理 `e2e_system`（逐跳安全、中继与传递、身份唯一、临时事件 ⇒ 端到端前缀与身份对应），前提必要性 `e2e_relay_needed`、`e2e_trans_needed`，H1 两跳实例 `h1_chain_full`；`IdCorr` 由两端唯一性直接推出（`idcorr_of_unique`），加强版本 `e2e_safe_mapped`、`e2e_system_life`、`h1_chain_mapped` 用逐跳身份映射与任意位置的临时事件，`e2e_swap` 说明它严格更强；可信基分类见 `docs/trusted-base.md` |
| `theories/QpackH3.v` | HTTP/3 与具体 QPACK 连接的组合（第五轮复审 5.1、5.2）：动态表只向前走（`tbl_later`：插入、设置容量、确认），条目在绝对索引上内容不变（`do_insert_later`、`do_set_capacity_later`）；对同一字段节在更晚的表上**重新解码**，结果不变或变成 QdErr，只在引用的条目被逐出时才变（`qdec_sec_later`、`qdec_sec_later_or_err`、`qdec_sec_changes_only_by_eviction`），且这种变化在可达的表上确实发生，所以按重新解码理解时 `dec_later` 不成立（`redecode_breaks_dec_later`）；解码器连接 `qconn`（表、`Qpack.qsch_step` 调度、到达时记录的字段节、交付时解码一次并保存的结果），其调度就是 `qsch_run`（`qc_run_sched`），保存的结果是交付时的具体解码、不是阻塞，与现在重新解码的关系同上（`qc_stored_vs_redecode`）；H3 看到的解码器 `dq_conn` 按（流号, 序号）认出字段节、不看字节（`dq_conn_by_name`；只看字节的解码器在可达状态上必然对某个流给错答案，`bytes_binding_conflates`），在任意两个状态之间满足 `dec_later`；字节与登记字段节的内容对应 `SectionCorrespondence` 成立时，取到的结果就是该字段节的解码（`dq_conn_sound`、`h3_header_sound`）（`qc_dec_later`），所以请求流的结论一旦决定就不再改变（`h3_qpack_final_stable`）；条件进度：每个可达状态里，一个流等待的第一个字段节都被它自己的 RIC 卡住（`qsch_run_head`），所以等待字段节的 RIC 都已达到时该流队列为空（`qsch_stream_clear`），之后的事件不带该流新字段节、Insert Count 达到它等待的全部 RIC 时该流队列为空（`qsch_run_clear`），这样的事件总存在（有限次插入，`qsch_inserts_clear`）；提升到 H3：流已结束、字段节都已到达连接、插入到位后，`h3_outcome_q` 既不是 OWait 也不是 OBlocked（`h3_qpack_decides`） |
| `theories/Qpack.v` | QPACK（RFC 9204，H3-S7），复用 HPACK 的整数、条目大小与淘汰顺序；Required Insert Count 的阻塞（对 Insert Count）与合法性（对实际引用）分开判定；动态引用只在 `[已驱逐, RIC)` 窗口内有效，支持 post-base 引用（`field_ref_verdict`、`encoder_ref_verdict`、`post_base_reference_ok`、`evicted_entry_rejected`）；驱逐不能删掉最后一条未确认的条目（`kept_new_fits`）；连接上的阻塞流由模型从历史算出：等待中的字段节表、按流计数（同一流只算一次）、Insert Count 增长后按流内顺序放行（`block_section`、`unblock`、`same_stream_counts_once`、`one_stream_too_many`、`unblock_released`）；新到字段节是立即解码还是排队也由模型决定（`qsch_step`），对任意事件序列，已交付与等待中的字段节按流恰好是到达顺序、合起来是到达序列的排列，已交付的都已达到 RIC，阻塞流数不超过承诺（`qsch_run_stream_order`、`qsch_run_permutation`、`qsch_run_delivered_reached`、`qsch_run_within_promise`）；Required Insert Count 的解码逐行按 §4.5.1.1 的伪代码（`insert_count_rfc_example`）；静态表是参数 |
| `theories/Grpc.v` | gRPC over HTTP/2 的消息层：5 字节长度前缀的消息序列（流式读取与 DATA 切分无关 `feed_concat`，消息长度上限只拒绝 `gdecode_limit_irrelevant`）、请求头约束与 metadata（`grpc_read_req`）、响应与 Trailers-Only（`grpc_read_resp`：`grpc-status` 优先于 HTTP 状态，两条路径都查 Content-Type 与压缩一致性；文法另有 `grpc_resp_conforms`）；`grpc_client` 是两层读法的组合：先由 `h2_resp_stream` 按 HTTP/2 客户端读整条响应流（每个头部节经 `H2Resp.resp_headers` 与字段检查，完整响应经 `H2Resp.accept_resp`），再由 `grpc_of_h2` 读 gRPC 状态（`grpc_client_factors`）；读出状态就说明响应被 HTTP/2 层接受或是带映射码的复位（`grpc_status_is_h2_valid`），trailer 里的伪头字段、响应里的请求伪头字段、Content-Length 不符都判畸形（`client_rejects_pseudo_in_trailers`、`client_rejects_request_pseudo`、`ex_cl_mismatch_rejected`）；跳过 1xx、101 判畸形（`interim_skipped`、`client_rejects_101`），结束前的 RST_STREAM 经 `rst_to_grpc` 映射成状态，STREAM_CLOSED 没有状态（`stream_closed_has_no_status`、`client_is_read_resp`）；流尚未结束是另一个结果 `GPending`，与「已结束且无状态」的 `GNoStatus` 分开，除 `GPending` 外的结果都是终局（`grpc_pending_iff`、`grpc_no_status_iff`、`grpc_final_is_final`），`grpc_message_text` 对 `grpc-message` 做百分号解码；整条栈只决定接受与否 `grpc_server_profile_free`（新连接）、`grpc_server_st_profile_free`（任意 HPACK 状态）；见 `docs/grpc.md` |
| `theories/NgxGrpc.v` | nginx 1.31.10 `grpc_pass` 的转发模型（请求与响应两个方向）；`ngx_grpc_agree`：RFC 接收方读成 gRPC 调用、nginx 也接受的请求，后端读出同一路径、content-type 与消息，metadata 恰好少了 `ngx_passes` 不放行的；`ngx_grpc_resp_agree`；见证 `ngx_drops_underscore_meta`、`ngx_drops_expect_meta`、`ngx_te_substring`、`ngx_cl0_drops_status`，都在编译出的 nginx 上复现过（`validation/nginx-grpc`） |
| `theories/EarlyResponse.v` | 请求未收完时先回应（RFC 9113 §8.1.1、RFC 9114 §4.1.2）：`early_final_response_is_allowed` |
| `theories/PushCache.v` | 推送的响应何时可以存进缓存（RFC 9113 §8.4、RFC 9114 §4.6） |
| `theories/Translate.v` | 中间方在 HTTP/1.1 与 HTTP/2、HTTP/3 之间转换请求时必须构造什么，逐条证明 |
| `theories/Locality.v` | 降级反例能用哪些决策点：`TAgree`、`rfc_slice`，`slice_needs_body_framing` |
| `theories/Downgrade.v` | H2、H3 与翻译层（T）的决策点目录，降级查询的形状（`TransAgree`、`RouteAgree`） |
| `theories/DowngradeAgree.v` | 降级的正面定理：`BfClFromData` 下任何 H1 后端恰好读出翻译后的请求（`from_data_reads_one`），H2、H3 连接级的 `trans_agree_h2`、`trans_agree_h3`，候选见证 3 被否定（`witness3_refuted`），响应方向的翻译 `up_translate` |
| `theories/DowngradeChunked.v` | 降级翻译成 chunked（`BfChunked`）的一般定理：渲染合格时任何 H1 后端恰好读出翻译的请求（`chunked_reads_one`），检查渲染的翻译器对两种分帧都成立（`tagree_clean`），连接级 `trans_agree_h2_chunked`、`trans_agree_h3_chunked`，两种分帧混用（`mixed_stream_clean`） |
| `theories/DowngradeUnchecked.v` | 不检查渲染的翻译器（`BfClFromData`）：后端不把方法读成 CONNECT 时不会改切边界（`unchecked_boundary`）；后端严格解析请求行或前端按字节类检查伪头部时方法不变（`unchecked_no_resplit`）；两条走私见证：`:method` 含 HTAB 加宽松请求行（RFC 内部，`ex_method_ws_smuggles`），带 `:path` 的 CONNECT（RFC 9113 §8.5 畸形，`ex_connect_path_smuggles`） |
| `theories/H2Connect.v` | RFC 9113 §8.5 CONNECT 与 RFC 8441 / RFC 9220 扩展 CONNECT：前端请求分类器 `classify`（普通请求、CONNECT、扩展 CONNECT，`:protocol` 需要 SETTINGS_ENABLE_CONNECT_PROTOCOL），带 `:path` 的 CONNECT 被拒绝（`connect_path_rejected`）；CONNECT 降级后任何后端恰好读出 CONNECT、隧道从紧接着的字节开始（`connect_reads_one`）；扩展 CONNECT 降级成 RFC 6455 握手并接到 `Tunnel.tunnel_agree`（`ext_tunnel_agree`），只在后端回 101 时报告隧道（`ext_status_tunnel_iff`、`ext_passthrough_200_smuggles`）；设置值的规则（`ecp_enabled_stays`） |
| `theories/H2ClosedSignal.v` | RFC 9113 §5.1 closed 状态的第二个 MAY：以「对端已收到关闭」为输入，只会把接受改成连接错误、不改流状态（`recv_sig_only_rejects`）；`recv_step_closed_by` 另以「流是否由本端的 RST_STREAM 关闭」为输入：不是时 closed 流上的 DATA 是 STREAM_CLOSED（`data_on_peer_closed_stream_is_an_error`），是时保持 §5.1 的最小处理读法 |
| `theories/H3Abort.v` | RFC 9114 §4.1.1、§7.2.3：取消请求时中止哪些方向、CANCEL_PUSH 时怎样中止推送，作为 HTTP/3 层向 QUIC 发出的请求 |
| `theories/Schema.v` | profile schema 与语义的连接：限制层（`Limit`、`limit_keeps_agreement`，nginx、HAProxy、Tomcat、Envoy、Node、Pingora、curl 的取值）、请求行偏差词汇（`LeadDev`、`ReqLineDev`）及其见证（`reqline_dev_semantics`）、可观测性标注 |
| `theories/XReqLine.v` | 请求行偏差的语义：`XLead`、`XReqLine`、`XHead`、`XReq`；不选偏差时等于 `Req`（`xreq_rfc_iff`），每个条目一条见证 |
| `theories/Main.v` | 主定理 |
| `extraction/` | 抽取到 OCaml |
| `tests/run.ml` | 回归语料（抽取出的解析器） |
| `docs/assurance.md` | 可信等级：可信基四层、定义保证与证明的区别、审计清单、前提可满足、规范修订后的适用范围（第 0 节），框架与精化方向，各实现的证据，L1–L4 等级与多维证据矩阵，提升等级的路线 |
| `docs/traceability.md` | RFC 条款追溯表与已知近似 |
| `docs/rfc-requirements.md` | RFC 9112/9110/9111 逐条条款基线与状态（由 `scripts/rfc-reqs/build.sh` 生成） |
| `docs/rfc-coverage.md` | H1/H2/H3 七份 RFC（9110、9111、9112、9113、7541、9114、9204）按章节汇总的形式化覆盖度与总体判断 |
| `docs/h2-h3-design.md`、`docs/h2-requirements.md`、`docs/h3-requirements.md` | HTTP/2、HTTP/3 部分的设计与 RFC 9113/7541、9114/9204 逐条条款基线 |
| `docs/profile-design.md` | 实现 profile 的设计稿（决策点目录、偏差、分帧一致查询） |
| `docs/tomcat-profile.md` | Apache Tomcat 11.0.30 的 H1 profile：读源码 + 实测得出，**没有证明**；偏差、限制与 schema 表达不了的地方 |
| `docs/nginx-bridge.md` | nginx 的函数模型与 fv-nginx VST 证明的连接：四条桥接定理、借此找到并改掉的两处模型错误（请求行主机漏了端口、chunk-size 读到一半的大小检查）、核对过的可疑点和还没接上的部分 |
| `docs/node-profile.md` | Node.js 26.15.0 `http` 模块（llhttp 9.5.0）的 H1 服务器 profile：函数模型与精化证明、分帧一致定理及其唯一例外、十八条偏差（标明证明/读源码/实测）、限制、schema 缺口与配置 |
| `docs/curl-profile.md` | curl 8.24.0 的 H1 客户端 profile（响应解析与请求序列化）：函数模型、偏差定理、状态行与 chunked 的一致性定理、实测；十三条偏差及其分类（哪些真正改变边界）、与 nginx/HAProxy 服务器侧偏差的对照、schema 缺口 |
| `docs/pingora-profile.md` | Pingora 0.9.1 的 H1 profile（反向代理）：函数模型 + 证明，请求方向的分帧一致定理，请求、chunked、上游响应三个方向的偏差（逐条标注读源码/实测），实测程序在 `diff/pingora/` |
| `docs/pair-nginx-haproxy.md` | nginx + HAProxy 组合的无走私试点：已证的配对定理、七条前提、以及还缺什么 |
| `docs/pair-nginx-nginx.md` | nginx 串联 nginx：按配置、读切分、提前回应、隧道细化后的结论，以及四条证不出处的见证 |
| `docs/envoy-profile.md` | Envoy 1.40.2 的 H1 profile（代理，请求接收 + 响应转发两方向）：读源码 + 实测得出，**没有证明**；七条偏差、限制表、与 RFC 层 `no_response_splitting` 的对应、schema 缺口 |
| `docs/pair-envoy.md` | Envoy 在组合里：Envoy 的读法与写法模型、Envoy 在前/在后的无走私定理、升级与隧道、提前回应与 Expect、按 Host 路由，以及两个配置下的走私见证 |
| `docs/go-profile.md` | Go 1.27.5 net/http 的 H1 profile（服务器读请求、Transport 读响应、服务器写响应）：读源码得出，**没有证明也没有实测**；九条请求偏差、限制、响应方向的读写模型 |
| `docs/pair-go.md` | Go（ReverseProxy、Caddy、Traefik）在组合里：写法模型、请求与响应两个方向的配对定理、Director 写小写分帧键的走私见证 |
| `docs/apache-profile.md` | Apache httpd 2.4.72 的 H1 profile：读源码 + 对编译出的 httpd 实测（服务器与 mod_proxy_http 两种角色），**没有证明**；六条偏差 A1–A6、限制表、schema 缺口 |
| `docs/pair-apache.md` | httpd 在组合里：读法与 mod_proxy_http 写法模型、httpd 在前/在后的无走私定理（请求与响应两个方向）、WebSocket、CRLF target 见证与 2.4.72 的检查 |
| `docs/modeling-gaps.md` | 建模缺口总清单：H1/H2/H3、转发与代理改写、连接状态、缓存、各实现 profile 与实现证明还缺什么，每条给出影响的定理或攻击和仓库出处，按优先级排序 |
| `docs/kettle-mapping.md` | 把 PortSwigger（James Kettle）2019–2025 的 desync 工作逐类映射到决策点、偏差与定理：哪些已被覆盖、哪些要扩展模型 |
| `docs/validation.md` | 规约验证报告：规约是否如实表达 RFC（ABNF 等价判定、RFC 示例、按文法生成、独立评审、Proven-Commons 对照、需求表审计、第四轮的 H2/H3/gRPC/QPACK 独立用例对照）及待处理缺陷 |
| `validation/xcheck/` | 独立来源用例的驱动（`XcheckDump.v` 抽取模型函数，`xcheck.ml` 逐帧串起各层，驱动不属于规约）与用例脚本；结果在 `validation/results/xcheck-*.txt` |
| `validation/` | 上述验证的工具与原始结果（不属于规约，不进证明） |

## 主定理（`theories/` 下均不含 Admitted，且不依赖任何公理）

下面都是关于模型的定理；它们推到真实程序时的等级见上文与 `docs/assurance.md`。

```coq
(* ws_colon p = false：字段名与冒号之间有空白时拒绝而不是去掉空白
   （RFC 9112 §5.1 的 MUST）；关掉这个决策点的 profile 不在 Allowed 内 *)
Theorem spec_sound : forall p x, ws_colon p = false -> Allowed x (spec p x).
Theorem spec_complete : forall p x r rest close,
  Req p x r rest close ->
  exists r' close', spec p x = OAccept r' rest close' /\ req_sim r r'.
Theorem spec_prefix_accept : forall p x y r rest close,
  spec p x = OAccept r rest close -> spec p (x ++ y) = OAccept r (rest ++ y) close.
Theorem spec_prefix_reject : forall p x y s,
  spec p x = OReject s -> spec p (x ++ y) = OReject s.

(* 接受分支上，Allowed 恰好是所有 profile 的并 *)
Theorem allowed_accept_iff : forall x r rest close,
  Allowed x (OAccept r rest close) <->
  exists p, RfcProfile p /\ ws_colon p = false /\ Req p x r rest close.

(* 同一输入上，任何两个 profile 接受时切出的边界相同；请求只在字段值的
   SP 串长度上可能不同（obs-fold 换成几个 SP 由接收方选，RFC 9112 §5.2）。
   结论不含 c1 = c2：两个 profile 对「这条请求之后是否关连接」可以不同，
   连接生命周期一致不由这条定理给出（见 Stream.v 的前缀定理） *)
Theorem req_unique : forall p q x r1 rest1 c1 r2 rest2 c2,
  Req p x r1 rest1 c1 -> Req q x r2 rest2 c2 -> req_sim r1 r2 /\ rest1 = rest2.

(* 拒绝的状态码只能是 RFC 为该情形给出的那些；403 之类不在其中 *)
Theorem reject_403_not_allowed : ~ Allowed [LF] (OReject 403).
(* 拒绝分支上 Allowed 仍严格更宽：上限类状态码 413、414、431 在任何输入上都被允许
   （实现自定上限，有意过度近似，Profile 里没有上限字段），但没有 profile 会产生；
   所以与 profile 并集相等的结论只对接受分支成立 *)
Theorem allowed_reject_not_complete :
  Allowed [LF] (OReject 431) /\ ~ exists p, RfcProfile p /\ spec p [LF] = OReject 431.
```

```coq
(* 一条连接上，任何两个 profile 切出的请求序列互为前缀 *)
Theorem stream_comparable : forall p q x,
  comparable (fst (stream p x)) (fst (stream q x)).
Theorem agree_all : forall p q, Agree p q.

(* 响应方向：可执行层留在 RFC 关系内，且任何两个 profile 对同一响应的切分相同 *)
(* ro 是读者角色（用户代理或代理），rfloor ro 是 RFC 要求该角色至少接受的下界；
   p 必须不比它更严 *)
Theorem spec_resp_sound : forall ro p eof m x,
  rprofile_le (rfloor ro) p -> RAllowed ro eof m x (spec_resp p eof m x).
(* 经 RFC 代理转发后，任何后端都恰好读出一个请求，方法、目标、内容与前端一致 *)
Theorem no_smuggling_through_proxy : forall p q x r rest c ps y,
  Req p x r rest c -> ser_ok (fwd ps r) = true ->
  exists f' c', spec q (ser (fwd ps r) ++ y) = OAccept f' y c' /\
    req_method f' = req_method r /\ req_target f' = req_target r /\ req_body f' = req_body r.
Theorem resp_unique : forall p q eof m x r1 rest1 c1 r2 rest2 c2,
  Resp p eof m x r1 rest1 c1 -> Resp q eof m x r2 rest2 c2 -> rsp_sim r1 r2 /\ rest1 = rest2.
```

```coq
(* 组合（前端 nginx、后端 HAProxy，以及反过来）：前端在一条后端连接上
   转发的请求序列 ws，后端切出的请求序列是它的前缀，逐位置方法、目标、
   内容一致——后端不可能看到一条前端没有转发过的请求 *)
Theorem pair_ngx_hap : forall fuel ws, Forall ngx_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Theorem pair_hap_ngx : forall lim fuel ws, Forall hap_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
(* 两端写出的字节都是通用发送器的输出；严格接收方原样读回并停在同一字节 *)
Theorem ngx_fwd_is_qser : forall hostv buffering part m t fs chunked body,
  ngx_fwd_ok hostv m t fs = true ->
  (chunked && negb buffering = true -> concat (part body) = body) ->
  qw_ok (ngx_fwd hostv buffering part m t fs chunked body) /\ ...
Theorem qser_roundtrip : forall hx m t fs fr body y, hx_ok hx ->
  qser_ok m t fs = true -> qfr_ok fs fr body ->
  Req strict (qser hx m t fs fr body ++ y) (mkRequest m t (1,1) fs body (qtr fr)) y
      (negb (persistent 1 fs)).
```

```coq
(* 不选偏差时，带偏差的 chunked 就是 RFC 的 chunked *)
Theorem xchunked_rfc_iff : forall p x d x',
  XChunked rfc_dev p x d x' <-> exists tr, Chunked p x d tr x'.
(* nginx chunk 解析器的函数模型恰好是带 nginx 偏差的 XChunked *)
Theorem ngx_refines : forall lim p x b r, bare_cr_chunk p = false ->
  ngx_chunked lim x = NDone b r <-> XChunked (nginx_dev lim) p x b r.
(* 两条偏差都被用到：nginx 接受、任何 RFC profile 都不接受 *)
Theorem ext_skip_needed : forall lim,
  ngx_chunked lim w_ext = NDone [] [] /\ forall p d tr x', ~ Chunked p w_ext d tr x'.
Theorem trailer_skip_needed : forall lim,
  ngx_chunked lim w_tr = NDone [] [] /\ forall p d tr x', ~ Chunked p w_tr d tr x'.
(* nginx 与 trailer 要求 CRLF、不替换裸 CR 的 RFC 接收方都接受时，边界相同 *)
Theorem nginx_rfc_agree : forall lim p x b r d tr x',
  ngx_chunked lim x = NDone b r -> Chunked p x d tr x' -> bare_lf p PTrailer = false ->
  bare_cr_chunk p = false -> bare_cr_trailer p = false ->
  b = d /\ r = x'.

(* 字段节：nginx 的函数模型恰好是带 nginx 偏差的 XFields *)
Theorem ngx_headers_refines : forall p x fs r, bare_lf p PFields = true ->
  ctl_ok p PFields = true -> nul_sp p PFields = false ->
  ngx_headers x = HDone fs r <-> XFields nginx_hdev p PFields x fs r.
(* 两边都读完字段节时停在同一个字节，字段只差被忽略的名字和 HTAB *)
Theorem nginx_fields_agree : forall p x fs x' fsn r,
  unfold_obs_fold p PFields = false -> consume_ws_lines p = false ->
  bare_cr p PFields = false -> nul_sp p PFields = false -> ws_colon p = false ->
  Fields p PFields None true x fs x' -> ngx_headers x = HDone fsn r ->
  r = x' /\ map (fun f => (fst f, trim (snd f))) fsn = nview fs.

(* 请求行：nginx 的函数模型恰好接受偏差文法 NgxRL 描述的行 *)
Theorem ngx_reqline_refines : forall x rl x',
  ngx_reqline x = LDone rl x' <-> NgxRL x rl x'.

(* HAProxy 3.5.0：字段节、chunked 的函数模型恰好是 hap_profile 下的 RFC 关系
   （加上逐字段索引、chunk 上限与 trailer 过滤这些只会拒绝的限制） *)
Theorem hap_headers_refines : forall tlr s x s' fs r first,
  hap_headers tlr s x = HDone s' fs r <->
  exists fs0, Fields hap_profile (hpos tlr) None first x fs0 r /\ index_all tlr s fs0 = Some (s', fs).
Theorem hap_chunked_refines : forall x b tr r, hap_chunked x = CDone b tr r <-> HapChunked x b tr r.
(* HAProxy 与任何 profile 都接受同一请求时，方法、target、body 和边界都相同 *)
Theorem hap_req_agree : forall q x m u v fs b tr r c rq r' c',
  hap_req x = RAccept m u v fs b tr r c -> Req q x rq r' c' ->
  req_method rq = m /\ req_target rq = u /\ req_body rq = b /\ r' = r.

(* Node.js 26.15.0 / llhttp 9.5.0：字段节恰好是 node_profile 下的 RFC 关系；
   与任何 profile 都接受时读法相同，唯一例外是升级提前退出（D18） *)
Theorem ll_headers_refines : forall tlr s x s' fs r first,
  ll_headers s x = HDone s' fs r <->
  Fields node_profile (lpos tlr) None first x fs r /\ lindex_all s fs = Some s'.
Theorem node_req_agree : forall q x m u v fs s b tr r e rq r' c',
  ll_req x = LAccept m u v fs s b tr r e -> Req q x rq r' c' ->
  req_method rq = m /\ req_target rq = u /\ v = Some (s_HTTP, fst (req_version rq), snd (req_version rq)) /\
  req_fields rq = fs /\
  (e <> MUpgrade \/ m = s_CONNECT -> req_body rq = b /\ req_trailers rq = tr /\ r' = r).

(* Pingora 0.9.1（默认配置，CONNECT 关闭）与任何 profile 都接受同一请求时，
   方法、字段、body 和边界都相同；没有发生 URI 转义时 target 也相同 *)
Theorem pg_default_agree : forall q x m u v fs b r c escd rq r' c',
  pg_req pg_default x = PAccept m u v fs b r c escd -> Req q x rq r' c' ->
  req_method rq = m /\ req_fields rq = fs /\ req_body rq = b /\ r' = r /\
  (escd = false -> req_target rq = u).
```

```coq
(* 组合（Refine.v）：前端只写 F 里的请求、F ⊆ W、后端对写出类 W 忠实，
   则后端按位置读出的（方法, target, 内容）序列是前端转发序列的前缀。
   n 个前端、m 个后端只需 n + m 个证明 *)
Theorem compose (F W : qwrite -> Prop) be :
  (forall w, F w -> W w) -> gamma W be -> NoSmuggle F be.

(* 一个实例：nginx 在前，任何落在 Envoy 后端类里的后端在后 *)
Theorem pair_ngx_env be fuel ws :
  envoy_be be -> Forall NgxTomcat.ngx_front_vis ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).

(* WAF（Waf.v）：内容完整检查、后端忠实时，后端执行的请求按位置
   就是规则检查并放行的请求 *)
Theorem waf_no_bypass (F P : qwrite -> Prop) be c rules fuel iws :
  (forall w, F w -> P w) -> faithful_on P be -> full c ->
  Forall (waf_front F c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
```

```coq
(* HTTP/3 请求流（H3Msg.v）：流结束后读法必有结论，不会停在等待；
   同一流上的第二个请求（第二个头部节解码后带伪头字段）是错误。
   这里的解码器 dec 只有「解出」「失败」两种回答；能回答「阻塞」的
   QPACK 解码器见 h3_outcome_q 与 h3_q_ended_outcomes *)
Theorem h3_outcome_progress reject dec p x :
  h3_outcome reject dec p true x <> OWait.
Theorem h3_second_request_is_error reject dec p x fs h :
  h3_frames reject x = HOk fs ->
  nth_error (headers_payloads fs) 1 = Some h ->
  (forall tr, dec h = Some tr -> existsb (fun f => is_pseudo (fst f)) tr = true) ->
  h3_outcome reject dec p true x = OFrameErr H3_FRAME_UNEXPECTED
  \/ h3_outcome reject dec p true x = ODecodeErr
  \/ h3_outcome reject dec p true x = OMalformed.

(* gRPC 客户端（Grpc.v）：读出状态，说明这条流是所选 H2 profile p 下
   H2Resp.accept_resp 接受的完整响应，或是带映射码的 RST_STREAM。
   这不直接等于「符合 RFC 9113」：后者还取决于 p 是否符合 RFC、以及
   accept_resp 是否忠实于 RFC（规范层，见 docs/assurance.md） *)
Theorem grpc_status_is_h2_valid p lim evs g :
  grpc_client p lim evs = GStatus g ->
  (exists hs data tr r, h2_resp_stream p evs = HrOk hs data tr
     /\ H2Resp.accept_resp p post_m hs data (trl tr) = Some r
     /\ grpc_read_resp lim hs data tr = Some g)
  \/ (exists e n, h2_resp_stream p evs = HrReset e /\ rst_to_grpc e = Some n
      /\ g = mkGResp n [] []).
```

```coq
(* QPACK 连接级调度（Qpack.v）：任意事件序列上，每个流已交付的字段节
   接着它仍在等待的字段节，恰好是这个流的到达顺序 *)
Theorem qsch_run_stream_order promised ins evs st k :
  qsch_run promised (qsc0 ins) evs = Some st ->
  of_stream k (arrivals evs) = of_stream k (qs_done st) ++ of_stream k (qs_pend st).

(* H3 请求流结束后：要么已决定，要么在等 QPACK 编码器流 *)
Theorem h3_q_ended_outcomes reject dq p x :
  h3_outcome_q reject dq p true x = OBlocked
  \/ (h3_outcome_q reject dq p true x <> OWait /\ h3_outcome_q reject dq p true x <> OBlocked).

(* H3 与具体 QPACK 连接（QpackH3.v）：dec_later 不再是假设。连接在任意
   事件之后，H3 看到的解码器保留之前每个不是「阻塞」的回答，所以已决定
   的请求流结论不变；字段节都已到达、插入到位后，结束的流必已决定 *)
Theorem qc_dec_later qpf sget promised sid c evs c' :
  qc_run qpf sget promised c evs = Some c' ->
  dec_later (dq_conn sid c) (dq_conn sid c').
Theorem h3_qpack_final_stable reject mp qpf sget promised sid c evs c' ended x :
  qc_run qpf sget promised c evs = Some c' ->
  h3_outcome_q reject (dq_conn sid c) mp ended x <> OBlocked ->
  h3_outcome_q reject (dq_conn sid c') mp ended x = h3_outcome_q reject (dq_conn sid c) mp ended x.

(* 重新解码则不同：同一字节在更晚的表上要么同样结果，要么 QdErr *)
Theorem qdec_sec_later_or_err qpf sget t t' s :
  tbl_later t t' -> qdec_sec qpf sget t s <> QdBlocked ->
  qdec_sec qpf sget t' s = qdec_sec qpf sget t s \/ qdec_sec qpf sget t' s = QdErr.

(* 统一的观察结果理论（Observe.v）：四层都是「行为良好的读者」——
   已决定的结果终局稳定、不等其他流的结果不随环境变、流结束后不等本流 *)
Theorem all_layers_well_behaved p mp lim reject qmp qpf sget promised sid :
  WellBehaved (h1_reader p) /\ WellBehaved (h2r_reader mp) /\ WellBehaved (grpc_reader mp lim)
  /\ WellBehaved (h3q_reader reject qmp qpf sget promised sid).

(* 通用组合理论的规范层（CompSpec.v）：边界一致不推出语义一致，
   语义一致也不推出边界一致；只看字节的字段节绑定不保持身份 *)
Theorem boundary_not_semantic :
  ~ (forall r s : list L, Boundary _ _ _ _ _ _ r s -> Semantic _ _ _ _ _ _ W all r s).
Theorem semantic_not_boundary :
  exists r s : list L, Semantic _ _ _ _ _ _ W all r s /\ ~ Boundary _ _ _ _ _ _ r s.
Theorem content_binding_not_injective {T} (bind : list nat -> T) :
  exists s1 s2, s1 <> s2 /\ bind (sec_bytes s1) = bind (sec_bytes s2)
    /\ well_named (fun s => s = s1 \/ s = s2)
    /\ ~ IdPreserving (fun s => s = s1 \/ s = s2) (fun s => bind (sec_bytes s)).

(* 阶段二：一致性在 Compatible 条件下传递（跨协议，四种请求类型） *)
Theorem safe_trans {X Y Z U} (R1 : Y -> X -> Prop) (phi : Y -> Z) (R2 : U -> Z -> Prop) (R3 : U -> X -> Prop)
    (sentA : list X) (recvB : list Y) (sentB : list Z) (recvC : list U) :
  Safe R1 recvB sentA -> Relay phi recvB sentB -> Safe R2 recvC sentB ->
  Compatible R1 phi R2 R3 -> Safe R3 recvC sentA.

(* 稳定不推出一致 *)
Theorem well_behaved_not_agree :
  exists stop1 stop2, WellBehaved (cut_reader stop1) /\ WellBehaved (cut_reader stop2) /\
    ~ Agree (cut_reader stop1) (cut_reader stop2) (fun e => e) (fun x => x) (fun a b => a = b).

(* 轨迹不变量：任意交错下的每个时刻，后端已提交的是前端已提交的前缀；
   后端的稳定性取自 Observe 的 WellBehaved *)
Theorem trace_safe_wb {A W Q Q'} (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) P
    (mr : mreader Q' A) s :
  mr_suffix mr -> Observe.WellBehaved (mr_reader mr) -> faithful_tr wbytes view R P mr ->
  Reach A W Q' wbytes P mr s -> prefix_by R (s_got A W Q' s) (map view (s_fwd A W Q' s)).

(* 身份不是内容：同一连接上携带完全相同内容的两个请求，生成器给出不同身份 *)
Theorem same_content_distinct_ids (o : nat) (ct : nat) :
  exists a b, Gen nat nat nat nat nat [] [a; b] /\
    lr_org a = lr_org b /\ lr_end a = lr_end b /\ lr_content a = lr_content b /\
    lr_auth a = lr_auth b /\ lr_fields a = lr_fields b /\ lr_id a <> lr_id b.

(* 多路复用连接降级到 HTTP/1.1：HTTP/3 每个流至多一个请求，
   所以按转发位置命名的请求单射地对应流号，身份保持 *)
Theorem h3_downgrade_id reject ended sids fr :
  NoDup sids ->
  let r := mux_recv _ (H3Wire.h3_requests reject ended) sids fr in
  IdPreserving (fun i => i < length r) (fun i => nth i (map fst r) 0).

(* 条件进度（第五轮复审 5.2）：之后的事件不带流 k 的新字段节、Insert
   Count 达到流 k 等待的每个 RIC，则流 k 不再有等待的字段节 *)
Theorem qsch_run_clear promised ins evs1 st1 evs2 st2 k :
  qsch_run promised (qsc0 ins) evs1 = Some st1 ->
  qsch_run promised st1 evs2 = Some st2 ->
  of_stream k (arrivals evs2) = [] ->
  (forall x, In x (of_stream k (qs_pend st1)) -> qp_ric x <= qs_ins st2) ->
  of_stream k (qs_pend st2) = [].
```

这些定理的前提里，「前端写出的请求属于 F」「真实后端落在 `envoy_be`、`gamma W` 里」正是 `docs/assurance.md` 列为未验证假设的部分。

`req_unique` 的含义：在已形式化的片段里，RFC 没有留下分帧歧义。两个 RFC 内 profile 的分歧一定是「一方接受、一方拒绝」，不会是同一段字节被切成不同的请求。要构造走私，必须用到 RFC 之外的偏差。`stream_comparable` 把这条提升到整条连接：一方的请求序列总是另一方的前缀，提前停止的那一方是安全的。

`Allowed x o` 的含义：

- `OAccept`：存在某种 RFC 允许的宽松选择，使输入切出这条请求。
- `OReject`：输入的任何延长都不是严格合法的请求，状态码是 400；请求行的主版本号不是 1 时可回 505，Transfer-Encoding 列了 chunked 以外的编码序列时可回 501。另外几支：头部有 Transfer-Encoding、没有 Content-Length 时允许 411（RFC 9112 §6.3）；请求行无效时允许 301（§3.2）；host 为空时 400；方法不是 GET/HEAD 时 501；Expect 含 100-continue 以外的成员时 417；还没有完整请求时 408；与输入无关的上限 413/414/431（见已知近似第 8 条）。
- `ONeedMore`：输入中还没有完整的严格合法请求；头部收齐后头部必须有效；当前未结束的行（请求行、到第一个冒号的字段名、chunk-size 行）还有补全能符合该行的文法（`Viable.viable`），chunk 数据之后不是 CR 以外的字节（`HeadDead`、`BodyDead`）；已到达的请求行和完整字段行没有显示主版本不是 1、target 无效、第二个或无效 Host、Connection 含 CTL（`HeadEarlyBad`）。

## 构建

```sh
nix develop            # Rocq 9.3、stdlib、stdpp、dune、OCaml（版本由 flake.lock 固定）
dune build             # 编译全部证明与抽取
dune test --force      # 跑回归语料
scripts/check-assumptions.sh   # 检查没有 Admitted / 公理
scripts/check-assurance.sh     # 对 docs/assurance.md 列出的定理逐条 Print Assumptions
python3 scripts/check-readme-theorems.py   # README 里引用的定理陈述与源码一致
```

`haproxy-c/`（含 `h1/`）和 `vst/` 的 C 代码证明不在根目录的 dune 构建与 CI 里，构建方法见各自的 README（`vst/` 用 `nix develop .#vst`、`vst/setup.sh`、`make -C vst`）。

## 独立用例对照

H2、H3、gRPC、QPACK 的语义用别人写的用例检查：用例只是字节串和期望结论，全部交给抽取出的模型，不连接服务器，也不运行任何实现。全部偏差修完后重跑的结果：

| 来源 | 用例 | 符合预期 | 说明 |
| --- | --- | --- | --- |
| h2spec（`http2`、`hpack`、`generic`）及 2 条补充 | 149 | 146 | `5.3.1/1`、`5.3.1/2` 是 RFC 9113 已删掉的 RFC 7540 条款；`6.9.2/2` 是驱动的限制（驱动的服务器不发 DATA） |
| gRPC 官方 `PROTOCOL-HTTP2.md`、状态码映射、互通测试描述，及 RFC 9113 §8 经 H2 继承的 5 条、生命周期 2 条 | 79 | 79 | 比较粒度：44 条整条输出相等，34 条只比状态码或「读出调用」，1 条两份官方文档允许不同结果 |
| RFC 9204 附录 B 及变体（QPACK），及连接级阻塞流 6 条 | 24 | 24 | 每条是不同场景；h2spec 与 H3 的每条在两个 profile 下各跑一次 |
| RFC 9114 §4.2–§4.3（H3 请求合法性） | 20 | 20 | |
| RFC 9114 请求流经 RFC 9204 解码器连接（`H3Msg.h3_outcome_q` 与 `QpackH3.qc_step` 的组合，含 OBlocked） | 17 | 17 | 第五轮复审（5.3）新增，另有 1 条 H3 帧层回归用例；用例按 RFC 写出每个时刻的三态结果，包括阻塞后放行、条目被逐出后已决定的结果不变、相同字节在逐出后到达另一流时解码失败 |

首轮找到的偏差（帧到流状态的衔接、两个方向的流控窗口、HPACK 的两条 MUST、gRPC 的 1xx 与 RST_STREAM、QPACK 的 post-base 引用与驱逐）都已改进规约，见上面结构表里 `H2Wire.v`、`H2Frame.v` 等几行；没有一条涉及 H2/H3 到 H1 的降级分帧。运行方法、驱动与模型的边界见 [`validation/xcheck/README.md`](validation/xcheck/README.md)，逐条分诊见 `docs/validation.md` 的「第四轮」。

## 差分验证（M2）

这一节是早先（M2 阶段）的差分实测工具，留作已有结论的出处。**项目已决定不再在真实软件或真实环境中做复现**，新的工作不再扩充这部分。

```sh
diff/start-targets.sh   # 本地启动 fvh、nginx、Node、Go、hyper、gunicorn 回显服务器
diff/run.py             # 80 个载荷，结果写到 diff/results/report.md
```

结论与分诊见 [docs/differential.md](docs/differential.md)。Tomcat 的 profile 用 `diff/tomcat.py` 对真实 Tomcat 实测，见 [docs/tomcat-profile.md](docs/tomcat-profile.md)。curl 的客户端 profile 用 `diff/curl.py` 把响应同时交给真实 curl 和 `fvh_resp curl`（抽取的 `rstream curl_rprofile`）比较，见 [docs/curl-profile.md](docs/curl-profile.md)。Envoy 的 profile 用 `diff/envoy.py`（请求方向）和 `diff/envoy_resp.py`（响应方向）对以反向代理运行的真实 Envoy 实测，见 [docs/envoy-profile.md](docs/envoy-profile.md)。HAProxy 的 `http-hardening` 默认值 `auto` 对私网来源选 trusted 集合，用 `diff/hap_hardening.py` 在编译出的 haproxy 3.5.0 上对 auto/untrusted/trusted 三个 bind 实测。Node.js 的偏差见证用 `validation/node/witnesses.py` 在真实的 Node.js 26.15.0 上复现，只作确认，见 [docs/node-profile.md](docs/node-profile.md)。把规范接进 HTTP Garden 的镜像目录在 [garden/image/](garden/image/README.md)。
