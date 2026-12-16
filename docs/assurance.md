# 证据链与 Assurance Matrix

Rocq 定理全部通过，并不等于真实程序满足这些性质。本文把每一条安全结论拆成三部分来看：

1. **已证事实**：Rocq 定理，都不依赖公理（`scripts/check-assurance.sh` 对下文列出的 222 条定理逐条跑 `Print Assumptions`，全部是 `Closed under the global context`）；
2. **模型与真实代码之间的关系**：方向是什么（精确、过近似、欠近似），证据是什么（C 层证明、对函数模型的全称精化、有限实测、只读源码）；
3. **未验证假设**：定理的前提里，没有任何机器证明或实测支撑的那部分。

真实系统得到的保证，只有在这三部分都成立时才成立。本文就是把第 2、3 部分逐条写明。框架定义见 `theories/Refine.v`，profile 集合见 `theories/ProfileSets.v`。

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
| nginx | ∀p∈类 ∀x | nginx 不用单个 profile：`ngx_req_agree` 对 `ngx_agree_profile` 里的每一个 p 都成立，比 ∃p ∀x 更强 |
| `pingora_profile` | ∃p ∀x∈T | 只有若干 `Example`；Pingora 的配对定理用的是函数模型（`pg_req_agree`），不经过这个 profile |
| `envoy_profile`、`tomcat_profile`、`apache_profile` | ∃p ∀x∈T | 读源码，加上对生成器和语料的差分实测（T 是有限集合） |
| `go_profile` | ∃p（无 T） | 只读源码，没有实测 |

所以 P_verified = {`hap_profile`, `node_profile`}（都只在字段节上），再加上 nginx 那一类 profile。

## 3. 逐实现：模型与代码的关系

「方向」指模型的行为集合 M 和真实程序的行为集合 I 之间的关系。按第 1 节，前端需要 I ⊆ M（写出类），后端需要「接受集合 I ⊆ M，且接受时读法相同」。

| 实现 | 作为后端（读请求） | 作为前端（写请求） | 模型 ↔ 代码 | 实测 |
| --- | --- | --- | --- | --- |
| nginx 1.31.10 | 函数模型 `ngx_req`；对 `XReq` 精确（`ngx_reqline_refines`、`ngx_headers_refines`、`ngx_refines`）；整条请求的接受集合是过近似（不含 URI 规范化、缓冲区上限），按 `gamma_accept_subset` 是可靠方向 | `Pair.ngx_fwd`，读 `ngx_http_proxy_create_request` 的源码写出 | 请求行、头部行、chunked、`validate_host`、`process_request_header` 五组桥接定理连到 fv-nginx 的 VST 证明（`docs/nginx-bridge.md`），在单缓冲区上精确。`process_connection`、unique header、1xx、跨缓冲区续读、**写出器**：只核对过源码 | H2/H3 见证已复现 |
| HAProxy 3.5.0（untrusted） | 函数模型 `hap_req`；字段节对 `hap_profile` 精确 | `Pair.hap_fwd_req`，读源码 | VST：字符表、`hex2i`、chunk-ext、chunk-size 行、Content-Length 值；`h1_headers_to_hdr_list` 的 Clight 证明进行中（`haproxy-c/h1/`）；去 goto 的改写靠差分测试；**写出器**只读源码 | 见证已在编译出的 haproxy 上复现 |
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

**每条配对定理的前端一侧（写出器）都没有代码层证明。** 第 1 节说明前端模型必须过近似，而写出器模型是读源码得来的，这条方向目前只是人工判断。这是整条证据链里最均匀的一处薄弱点。

## 4. Assurance Matrix（按安全结论）

等级：**L4** 模型与 C 代码之间有机器证明；**L3** 对手写函数模型有全称精化，偏差见证在真实程序上复现过；**L2** profile 模型加有限实测；**L1** 只读源码。一条结论的等级取它所依赖各部分里最低的那个。

| 安全结论 | 已证事实（全部 closed） | 依赖的模型证据 | 未验证假设 | 等级 |
| --- | --- | --- | --- | --- |
| RFC 本身在已形式化片段内没有分帧歧义 | `Ambiguity.req_unique`、`no_rfc_framing_ambiguity`、`Stream.stream_comparable` | 规约忠实于 RFC：ABNF 与机械抽取的文法等价、72 个 RFC 示例、3 万多条生成报文、HTTP Garden 对照（`docs/validation.md`） | 规约覆盖面只到已形式化的片段；需求审计里有 21 条部分体现、9 条没有体现 | 规约层 |
| 可执行解析器就是规约 | `spec_sound`、`spec_complete` | — | OCaml 抽取和运行时属于可信基 | 规约层 |
| nginx → nginx / HAProxy / RFC 后端不走私 | `pair_ngx_ngx_x`、`pair_ngx_hap`、`pair_ngx_rfc` 等，经 `compose` | 后端 nginx：L4（解析器）；后端 HAProxy：L3，部分 L4 | 前端写出器 `ngx_fwd` 过近似了真实 `proxy_create_request`；配置是默认配置加文档列出的那几项；后端 nginx 的 unique header 与连接处理和代码一致 | L1（受写出器限制） |
| X → Envoy / Tomcat / httpd 后端不走私 | `pair_ngx_env`、`pair_ngx_tomcat`、`pair_ngx_ap` 等 | 后端是 profile 模型 | 真实 Envoy/Tomcat/httpd ∈ `envoy_be`/`tomcat_be`/`apache_be`：接受集合 ⊆ 模型关系，且读法相同；证据只有有限实测 | L1–L2 |
| X → Go 后端不走私 | `pair_ngx_go`、`pair_hap_go`、`pair_env_go` 等 | 后端是 profile 模型 | 真实 Go ∈ `go_be`，没有任何实测 | L1 |
| X → Node.js 后端不走私 | `pair_ngx_node`、`pair_hap_node`、`pair_pg_node` | 后端 llhttp：L3 | llhttp 手写模型 = 生成出的 C；Node 读循环的切分以 `node_feed` 为准 | L1（前端）/ L3（后端） |
| H2/H3 → H1 降级后不走私 | `pair_v2_*`、`trans_pair_h2*` | nginx H2/H3 接收方实测过；HAProxy、Envoy 只读源码 | 降级写出器（`ngx_v2_fwd`、`hap_fwd_req`、`env_fwd`）过近似真实代码；HPACK/QPACK 解码正确 | L1 |
| 响应方向不拆分 | `rpair_*` | 读者：curl L3–L4，Node L3，Pingora L3，其余 L1–L2 | 后端写响应的模型 `rwrite` 过近似真实上游；读者接受时读法与模型相同 | L1–L3 |
| 浏览器 client-side desync 安全条件 | `pair_browser_*`、`browser_get_only_safe` | — | Chromium/Firefox 的复用策略与源码一致；`fetch_allowed` 与 Fetch 标准和实现一致 | L1 |
| WAF 不被绕过 | `waf_no_bypass`、`msn_*`、`msa_*`、`coraza_no_bypass_*` | 宿主解析器的等级同上 | WAF 检查的就是宿主解析出的请求；规则对内容的解析与后端一致（multipart、JSON 不在模型里） | L1 |
| 缓存键可靠 | `CacheKey.ngx_default_key_sound`、`hap_key_sound` | 只读源码 | 缓存键模型与代码一致 | L1 |
| 走私 / bypass 见证（反方向结论） | `*_smuggles`、`*_bypass`、`*_witness` | 见证在模型上可计算 | 见证在真实系统上成立需要实测；nginx、HAProxy、Node、curl 的已复现，Go、浏览器、WAF 的没有复现，**按项目决定不再做真实环境复现** | 见证在模型层成立 |

所有结论共有的假设：
- 版本与配置固定，就是各 profile 文档写明的那些；
- 输入一次读完（只有 nginx 的 `ngx_rd_prefix` 和 Node 的 `node_feed` 证明了任意读切分）；
- `be_stream` 的燃料是步数上界，不是活性；
- VST/Clight 证明都是部分正确性，针对 x86-64 LP64，可信基是 CompCert 的 Clight 语义、clightgen，以及各 README 列出的 prelude 替换。

## 5. 提升等级的路线

按对矩阵的影响排序：

1. **写出器的代码层证据**：每条配对定理都卡在 L1，原因就在这里。nginx 的 `ngx_http_proxy_create_request` 可以走 fv-nginx 的 VST 通道，接法和解析器的桥接一样。
2. **HAProxy 主解析器的 Clight 证明**（进行中）：完成后，HAProxy 作后端的结论升到 L4。
3. **profile 模型的全称精化**：Envoy、Tomcat、httpd、Go 没有通往 Rocq 的通道。可行的办法是先为解析器写函数模型，再像 HAProxy、Node 那样证明它恰好等于 profile 加偏差。这样把「∀x∈T」提升到对模型的「∀x」，模型与代码之间仍然是 L1。
4. **观察粒度扩展到字段**：把 `backend` 的返回值扩展到字段列表，就能把 Host 等路由相关字段也纳入「不走私」的观察。
